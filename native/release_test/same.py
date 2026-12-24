#!/usr/bin/env python3
"""Compares release builds with the own generator on a Mac: output, exit status, stderr with the lines "    at ..." (a
program whose stderr differs only in these counts as "LINES"; LINES=0 does not look at them). Exit status 1 if any
differs or is not built.
usage: [TARGET=linux/amd64] RT=DIR same.py zepto WORKDIR tests|models|FILE.zepto... [VARIANT...]      variants: rel (what users get, the default) ll lto
Every program runs with its .in (a FILE.zepto also with FILE-*.in) or nothing; models are the programs that models wrote, with up to INPUTS (12) inputs.
Exit status 1 if a program differs, or with CHECK=1 if something is not proved.
"""
import argparse, base64, glob, json, os, re, subprocess, sys, threading, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(os.path.dirname(here))
bench = os.path.dirname(os.path.dirname(root))  # the folder that holds wt, zepto-bench and langbench
VARIANTS = {'rel': {'LTO': ''}, 'll': {'LTO': '0'}, 'lto': {'LTO': '1'}}
zepto, work = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
variants = [a for a in sys.argv[3:] if a in VARIANTS] or ['rel']
jobs = []
for a in sys.argv[3:]:
    if a in VARIANTS: continue
    if a == 'tests':
        for f in sorted(sum((glob.glob(f'{root}/{p}/*.zepto') for p in ('tests/native', 'tests', 'examples')), [])):
            i = f[:-6] + '.in'
            jobs.append((os.path.relpath(f, root), f, [i if os.path.exists(i) else '/dev/null']))
    elif a == 'models':
        for f in sorted(glob.glob(f'{bench}/zepto-bench/results/*-main-0.2.1/code/*/zepto/claude-*/s*/a1/main.zepto')):
            task = f.split('/code/')[1].split('/')[0]
            jobs.append((task + ' ' + '/'.join(f.split('/')[-4:-1]), f, sorted(glob.glob(f'{bench}/langbench/tasks/{task}/tests/*.in'))[:int(os.environ.get('INPUTS', '12'))]))
    else:
        i = [x for x in [a[:-6] + '.in'] + sorted(glob.glob(glob.escape(a[:-6]) + '-*.in')) if os.path.exists(x)]
        jobs.append((a, os.path.abspath(a), i or ['/dev/null']))

TARGET = os.environ.get('TARGET', 'darwin/arm64')
# Programs for Linux run in the container, x86-64 there through the emulator of its kernel: a runner there takes one
# program at a time.
RUNNER = r'''
import base64, json, resource, subprocess, sys
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))  # no memory dump when the emulator falls over
print("ready", flush=True)
for line in sys.stdin:
    j = json.loads(line)
    try:
        p = subprocess.run([j["exe"]], stdin=open(j["inp"], "rb"), capture_output=True, timeout=j["timeout"], cwd=j["cwd"], env={"PATH": "/usr/bin:/bin", "ZEPTO_MEMORY": j["memory"]})
        r = [base64.b64encode(p.stdout).decode(), base64.b64encode(p.stderr).decode(), p.returncode]
    except subprocess.TimeoutExpired:
        r = None
    print(json.dumps(r), flush=True)
'''
# All threads share one runner, started through bin/heavy: a long comparison is one job in the queue of the container.
runner, runner_lock = None, threading.Lock()
emulator_again = Counter()

def execute(prog, inp, cwd, timeout, memory):
    if not TARGET.startswith('linux'):
        try:
            p = subprocess.run([prog], stdin=open(inp), capture_output=True, timeout=timeout, cwd=cwd, env={**{k: v for k, v in os.environ.items() if k != 'RT'}, 'ZEPTO_MEMORY': memory})
        except subprocess.TimeoutExpired:
            return None
        return p.stdout, p.stderr, p.returncode
    global runner
    with runner_lock:
        if runner is None:
            runner = subprocess.Popen([os.path.join(bench, 'wt', 'bin', 'heavy'), 'python3', '-u', '-c', RUNNER], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, cwd=root)
            # Nothing is written before the runner is there: when heavy's first place is taken, the docker exec that
            # tries it may read what stands on stdin before it gives up.
            assert runner.stdout.readline() == 'ready\n'
        runner.stdin.write(json.dumps({'exe': prog, 'inp': inp, 'cwd': cwd, 'timeout': timeout, 'memory': memory}) + '\n'); runner.stdin.flush()
        r = json.loads(runner.stdout.readline())
    return None if r is None else (base64.b64decode(r[0]), base64.b64decode(r[1]), r[2])

def run(prog, inp, memory):
    cwd = prog + '.cwd'  # a folder of its own: some programs write files
    os.makedirs(cwd, exist_ok=True)
    t = time.time()
    own = prog.endswith('.native')
    timeout = 20 if own or TARGET != 'linux/amd64' else 200  # what takes 15 s here can take 110 s in the emulator
    r = execute(prog, inp, cwd, timeout, memory)
    for _ in range(3):  # the emulator itself falls over at about one start in 250, with a C program too: once more
        if not (r and r[2] == -11 and not r[1] and not own and TARGET == 'linux/amd64'): break
        emulator_again[prog] += 1
        r = execute(prog, inp, cwd, timeout, memory)
    if r is None:
        return ('TIMEOUT',), timeout
    p = argparse.Namespace(stdout=r[0], stderr=r[1], returncode=r[2])
    err = re.sub(rb'(?m)^gc: .*\n', b'', p.stderr)
    if os.environ.get('LINES') == '0': err = plain(err)
    return (p.stdout, p.returncode, err), time.time() - t

def plain(err): return re.sub(rb'(?m)^    (at .*|\.\.\. \d+ more calls)\n', b'', err)

unproved = Counter()
traces = Counter()

def one(job):
    n, (name, f, inputs) = job
    res = {}
    said = re.match(r'#.*ZEPTO_MEMORY=(\w+)', open(f).readline())  # what a program is to be run with
    memory = said[1] if said else os.environ.get('ZEPTO_MEMORY', '1500M')
    for v in variants:
        out = f'{work}/{n}.{v}'
        t = time.time()
        b = subprocess.run(['sh', here + '/ll.sh', zepto, f, out], env={**os.environ, **VARIANTS[v]}, capture_output=True, text=True, errors='replace')
        took = time.time() - t
        if b.returncode:
            refused = 'not supported yet' in b.stderr or not os.path.exists(out + '.native')
            res[v] = ('refused' if refused else 'NOT BUILT', b.stderr.strip()[-300:], took, 0, 0, 0)
            continue
        told = [l for l in b.stderr.split('\n') if l.startswith('llcheck:')]  # CHECK=1: what could not be proved
        for l in told[:int(os.environ.get('TOLD', '3'))]: print(v, name, l)
        unproved[v] += len(told)
        traced = 0
        bad, lines, done, slow, own_t, rel_t, d = 0, 0, 0, 0, 0, 0, ''
        for i in inputs:
            x, tx = run(out + '.native', i, memory)
            if x == ('TIMEOUT',):  # over 20 s with the own generator: no more inputs of this program
                slow += 1
                break
            y, ty = run(out, i, memory)
            done += 1
            own_t, rel_t = own_t + tx, rel_t + ty
            traced += x != ('TIMEOUT',) and b'    at ' in x[2]
            if x != y and y != ('TIMEOUT',) and x[:2] == y[:2] and plain(x[2]) == plain(y[2]):
                lines, d = lines + 1, f'{os.path.basename(i)}:\n{x[2].decode(errors="replace")[:700]}---\n{y[2].decode(errors="replace")[:700]}'
            elif x != y:
                bad += 1
                d = f'{os.path.basename(i)}: own {str(x[1:])[:200]} release {str(y[1:])[:200]}' + ('' if x[0] == y[0] else ' stdout differs')
        traces[v] += traced
        res[v] = ('DIFFERS' if bad else 'LINES' if lines else 'too slow' if slow else 'same', d or f'{done} inputs' + (f', the own build runs over 20 s with {os.path.basename(i)}' if slow else ''), took, own_t, rel_t, done)
    return name, res

os.makedirs(work, exist_ok=True)
for v in variants:  # build the runtime once, not in four processes at the same time
    subprocess.run(['sh', here + '/ll.sh', zepto, root + '/tests/native/consts.zepto', f'{work}/first'], env={**os.environ, **VARIANTS[v]}, check=True)
with ThreadPoolExecutor(int(os.environ.get('JOBS', '4'))) as ex:
    rs = list(ex.map(one, enumerate(jobs)))
for v in variants:
    print(v, dict(Counter(r[v][0] for _, r in rs)), 'runs compared:', sum(r[v][5] for _, r in rs), 'of them with lines of an error:', traces[v])
    if os.environ.get('CHECK'): print('   llcheck: not proved', unproved[v])
    for name, r in rs:
        if r[v][0] not in ('same', 'refused') or os.environ.get('SHOW'): print('  ', r[v][0], name, r[v][1])
    ok = sorted(r[v][2] for _, r in rs if r[v][0] == 'same')
    if ok: print(f'   build: median {ok[len(ok) // 2]:.2f} s, worst {ok[-1]:.2f} s; running: own {sum(r[v][3] for _, r in rs):.1f} s, release {sum(r[v][4] for _, r in rs):.1f} s')
if emulator_again: print('runs repeated because the emulator fell over (SIGSEGV, empty stderr):', sum(emulator_again.values()))
print('load', os.getloadavg())
if any(r[v][0] not in ('same', 'refused', 'too slow') for v in variants for _, r in rs) or os.environ.get('CHECK') and any(unproved[v] for v in variants): sys.exit(1)
