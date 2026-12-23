#!/usr/bin/env python3
"""Programs of the own generator for x86-64 against those of the own generator for ARM64, and against the release build for
x86-64 with REL=1: output, exit status and error text (with the lines "    at ...") byte for byte. On a Mac; programs for Linux run in the
container (x86-64 there through the emulator of its kernel).
usage: [TARGETS=darwin,linux] [REL=1 RT=DIR [LL=another ll.sh]] [JOBS=6] same.py path/to/zepto WORKDIR tests|models[:K/N]|postbench|random:N:SEED|FILE.zepto...
Every program runs with its .in (a FILE.zepto also with FILE-*.in) or nothing; models with up to INPUTS (6) inputs.
On the Mac a program that takes more than GB (3) gigabytes is stopped by wt/bin/memcap and counts as `too slow`, as after SLOW (20) seconds. A long run
at low priority: `memcap -g 6 taskpolicy -c background env GB=0 SLOW=120 same.py ...`, for a memcap per program starts too slowly there.
Exit status 1 on any difference, when a program was too slow to be compared, and when nothing was."""
import base64, glob, json, os, re, subprocess, sys, threading, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(os.path.dirname(os.path.dirname(here)))
top = os.path.dirname(os.path.dirname(root))  # the folder that holds wt, zepto-bench and langbench
zepto, work = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
zc = os.path.dirname(os.path.dirname(os.path.realpath(zepto))) + '/lib/zepto/zc'  # it builds for darwin/amd64 too
targets = os.environ.get('TARGETS', 'darwin,linux').split(',')
rel = os.environ.get('REL')
LL = os.environ.get('LL', root + '/native/release_test/ll.sh')
JOBS = int(os.environ.get('JOBS', '6'))
SLOW = float(os.environ.get('SLOW', '20'))
GB = os.environ.get('GB', '3')
cap = [top + '/wt/bin/memcap', '-g', GB] if GB != '0' else []  # stops a program on the Mac that takes more memory
os.makedirs(work, exist_ok=True)
jobs = []
for a in sys.argv[3:]:
    if a == 'tests':
        for f in sorted(sum((glob.glob(f'{root}/{p}/*.zepto') for p in ('tests/native', 'tests', 'examples', 'native/release_test', 'compiler/native/tests/_cases')), [])):
            i = [x for x in [f[:-6] + '.in'] + sorted(glob.glob(glob.escape(f[:-6]) + '-*.in')) if os.path.exists(x)]
            if not f.endswith('test_events.zepto'): jobs.append((os.path.relpath(f, root), f, i or ['/dev/null']))  # test_events waits for events
    elif a.startswith('models'):  # models:K/N is every Nth, from K
        k, n = map(int, a[7:].split('/')) if ':' in a else (0, 1)
        for f in sorted(glob.glob(f'{top}/zepto-bench/results/*/code/*/zepto/*/s*/a1/main.zepto'))[k::n]:
            task = f.split('/code/')[1].split('/')[0]
            jobs.append((task + ' ' + '/'.join(f.split('/')[-4:-1]), f, sorted(glob.glob(f'{top}/langbench/tasks/{task}/tests/*.in'))[:int(os.environ.get('INPUTS', '6'))] or ['/dev/null']))
    elif a == 'postbench':
        for f in sorted(glob.glob(f'{top}/wt/postbench/zepto/*.zepto')): jobs.append((os.path.basename(f), f, ['/dev/null']))
    elif a.startswith('random:'):
        _, n, seed = a.split(':')
        d = f'{work}/random-{seed}'
        subprocess.run([sys.executable, here + '/random_programs.py', d, n, seed], check=True)
        for f in sorted(glob.glob(d + '/*.zepto')): jobs.append((os.path.basename(f), f, ['/dev/null']))
    else:
        i = [x for x in [a[:-6] + '.in'] + sorted(glob.glob(glob.escape(a[:-6]) + '-*.in')) if os.path.exists(x)]
        jobs.append((a, os.path.abspath(a), i or ['/dev/null']))

# In the container one process runs the programs, JOBS at a time.
RUNNER = r'''
import base64, json, resource, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))  # no memory dump when the emulator falls over
lock = threading.Lock()
def go(j):
    try:
        p = subprocess.run([j["exe"]], stdin=open(j["inp"], "rb"), capture_output=True, timeout=j["timeout"], cwd=j["cwd"], env={"PATH": "/usr/bin:/bin", "ZEPTO_MEMORY": "1500M"})
        r = [base64.b64encode(p.stdout).decode(), base64.b64encode(p.stderr).decode(), p.returncode]
    except subprocess.TimeoutExpired:
        r = None
    with lock: print(json.dumps([j["id"], r]), flush=True)
print("ready", flush=True)
with ThreadPoolExecutor(%d) as ex:
    for line in sys.stdin: ex.submit(go, json.loads(line))
''' % min(JOBS, 4)
runner, waiting, lock = None, {}, threading.Lock()

def reader():
    for line in runner.stdout:
        k, r = json.loads(line)
        with lock: e = waiting[k]
        e[1] = r; e[0].set()
    for e in list(waiting.values()): e[0].set()

def execute(prog, inp, cwd, timeout, linux):
    if not linux:
        p = subprocess.Popen(cap + [prog], stdin=open(inp), stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=cwd, env={'PATH': '/usr/bin:/bin', 'ZEPTO_MEMORY': '1500M'})
        try: o, e = p.communicate(timeout=timeout)
        except subprocess.TimeoutExpired: p.terminate(); p.communicate(); return None  # memcap hands this signal on
        return None if p.returncode == 137 and b'memcap: stopped' in e else (o, e, p.returncode)
    e = [threading.Event(), 'lost']
    with lock:
        k = len(waiting); waiting[k] = e
        runner.stdin.write(json.dumps({'id': k, 'exe': prog, 'inp': inp, 'cwd': cwd, 'timeout': timeout}) + '\n'); runner.stdin.flush()
    e[0].wait()
    assert e[1] != 'lost', 'the runner in the container ended'
    return None if e[1] is None else (base64.b64decode(e[1][0]), base64.b64decode(e[1][1]), e[1][2])

again = Counter()
def run(prog, inp, linux, emulated):
    cwd = prog + '.cwd'
    os.makedirs(cwd, exist_ok=True)
    r = execute(prog, inp, cwd, SLOW * (4 if emulated else 1), linux)
    for _ in range(3):  # the emulator itself falls over at about one start in 250, with a C program too: once more
        if not (r and r[2] == -11 and not r[0] and not r[1] and linux and emulated): break
        again[prog] += 1
        r = execute(prog, inp, cwd, SLOW * 4, linux)
    if r is None: return None
    return r[0], r[2], re.sub(rb'(?m)^gc: .*\n', b'', r[1])

def one(job):
    n, (name, f, inputs) = job
    out = []
    for system in targets:
        linux = system == 'linux'
        base = f'{work}/{n}.{system}'
        built = {}
        for arch in ('arm64', 'amd64'):
            built[arch] = subprocess.run([zc, 'build', f, '-o', f'{base}.{arch}', '--target', f'{system}/{arch}'], cwd=root, capture_output=True, text=True, errors='replace')
        a, x = built['arm64'], built['amd64']
        if a.returncode or x.returncode:
            same = (a.returncode, a.stderr) == (x.returncode, x.stderr)
            out.append((system, 'refused' if same else 'BUILD DIFFERS', '' if same else x.stderr[-300:], 0))
            continue
        exes = {'own': f'{base}.amd64'}
        if rel:
            r = subprocess.run(['sh', LL, zepto, f, f'{base}.rel'], env={**os.environ, 'TARGET': system + '/amd64', 'ZEPTO_RT': root + '/native/rt/rt_arm64.elf'}, capture_output=True, text=True, errors='replace')
            if r.returncode: out.append((system, 'RELEASE NOT BUILT', r.stderr[-300:], 0))
            else: exes['release'] = f'{base}.rel'
        state, d, runs = 'same', '', 0
        for i in inputs:
            want = run(f'{base}.arm64', i, linux, False)
            if want is None: state, d = ('too slow' if state == 'same' else state), d or os.path.basename(i); break
            for v, exe in exes.items():
                got = run(exe, i, linux, True)
                runs += 1
                if got is None: state, d = ('too slow' if state == 'same' else state), d or f'{v} {os.path.basename(i)}'
                elif got != want:
                    state = 'DIFFERS'
                    k = [k for k in range(3) if got[k] != want[k]][0]
                    d = f'{v} {os.path.basename(i)} {["stdout", "status", "stderr"][k]}: arm64 {str(want[k])[-300:]}\n      x86-64 {str(got[k])[-300:]}'
        out.append((system, state, d, runs))
        if state == 'same' and not os.environ.get('KEEP'):
            for p in glob.glob(glob.escape(base) + '.*'): subprocess.run(['rm', '-rf', p])
    return name, out

if 'linux' in targets:
    runner = subprocess.Popen([top + '/wt/bin/heavy', 'python3', '-u', '-c', RUNNER], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, cwd=root)
    assert runner.stdout.readline() == 'ready\n'
    threading.Thread(target=reader, daemon=True).start()
if rel:  # the runtime once, not in several processes at the same time
    for s in targets:
        subprocess.run(['sh', LL, zepto, root + '/tests/native/consts.zepto', f'{work}/first-{s}'], env={**os.environ, 'TARGET': s + '/amd64', 'ZEPTO_RT': root + '/native/rt/rt_arm64.elf'}, check=True)
t = time.time()
with ThreadPoolExecutor(JOBS) as ex: results = list(ex.map(one, enumerate(jobs)))
bad = 0
for s in targets:
    rows = [(name, r) for name, rs in results for r in rs if r[0] == s]
    print(f'{s}/amd64:', dict(Counter(r[1] for _, r in rows)), 'runs compared:', sum(r[3] for _, r in rows))
    for name, r in rows:
        if r[1] not in ('same', 'refused'): print('  ', r[1], name, r[2])
        bad += r[1] not in ('same', 'refused', 'too slow')
if again: print('runs repeated because the emulator fell over:', sum(again.values()))
slow = sum(r[1] == 'too slow' for _, rs in results for r in rs)
runs = sum(r[3] for _, rs in results for r in rs)
if sum(again.values()) > max(3, runs * .03): bad += 1; print('the emulator fails in 0.5% of the runs: this is too often for it')
print(f'SAME86 FAILED: {bad}' if bad else f'SAME86 INCOMPLETE: {slow} programs not compared' if slow else 'SAME86 INCOMPLETE: nothing compared' if not runs else 'SAME86 OK', f'{time.time() - t:.0f} s, load {os.getloadavg()[0]:.1f}')
if runner: runner.stdin.close(); runner.wait()
sys.exit(bad != 0 or slow != 0 or not runs)
