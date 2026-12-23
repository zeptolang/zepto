#!/usr/bin/env python3
"""The hint inv (compiler/llvm/llgen.zepto): the limit of the stack stays the same while a function runs. This builds the service
limits.zepto three times, with the own generator, as a release and in the check mode, where every function looks after
every call whether the limit is still the one that it began with. Routes that wait, recurse deeply or without an end run
at the same time; the three must give the same answers, the same lines on stderr (but for how deep an endless
recursion came) and the same end.
usage: RT=DIR limits.py ZC WORKDIR        (Mac; ZC and RT as for native/release_test/ll.sh)      exit 1 if anything differs"""
import os, re, signal, socket, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(os.path.dirname(os.path.dirname(here)))
zc, work = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
os.makedirs(work, exist_ok=True)

def build(name, env):
    p = subprocess.run(['sh', f'{root}/native/release_test/ll.sh', zc, f'{here}/limits.zepto', f'{work}/{name}'],
                       env={**{k: v for k, v in os.environ.items() if k != 'CHECK'}, **env}, capture_output=True, text=True)
    if p.returncode or 'llcheck:' in p.stderr:
        sys.exit(f'{name}: not built, or not proved\n{p.stderr[-2000:]}')

def ask(port, path):
    s = socket.create_connection(('127.0.0.1', port), timeout=30)
    s.sendall(b'GET %s HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n' % path.encode())
    out = b''
    while True:
        b = s.recv(65536)
        if not b: break
        out += b
    s.close()
    return path, re.sub(rb'(?i)date: [^\r]*', b'date', out).decode()

def run(exe):
    s = socket.socket(); s.bind(('127.0.0.1', 0)); port = s.getsockname()[1]; s.close()
    data = f'{exe}.data-{port}'  # a new one for every run
    p = subprocess.Popen([exe, str(port), data], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    for _ in range(200):
        try: socket.create_connection(('127.0.0.1', port), timeout=1).close(); break
        except OSError: time.sleep(0.05)
    paths = [f'/wait/{n}?ms={ms}' for n, ms in ((0, 40), (3, 90), (700, 60), (2500, 30), (5000, 80))] + ['/late?ms=50', '/late?ms=20', '/endless']
    paths += ['/down/5000', '/down/0', '/endless', '/wide', '/wide-fail', '/wait/1000?ms=10']
    try:
        with ThreadPoolExecutor(len(paths)) as ex:
            answers = [a for _ in range(3) for a in ex.map(lambda x: ask(port, x), paths)]
    except OSError as e:
        answers = [f'no answer: {e}']
    p.send_signal(signal.SIGTERM)
    try: out, err = p.communicate(timeout=20)
    except subprocess.TimeoutExpired: p.kill(); out, err = p.communicate()
    return answers, out, sorted(re.sub(r'\.\.\. \d+ more calls', '... N more calls', l) for l in err.split('\n')), p.returncode

build('rel', {'LTO': ''})
build('check', {'CHECK': '1', 'LTO': '0'})
own = run(f'{work}/rel.native')
bad = 0
if any('out of memory' in l or 'may hold' in l for l in own[2]):
    bad += 1
    print('/wide or /wide-fail: a list that is only begun holds too much memory')
for name in ('rel', 'check'):
    got = run(f'{work}/{name}')
    for what, a, b in zip(('answers', 'stdout', 'stderr', 'status'), own, got):
        if a == b: continue
        bad += 1
        print(f'{name}: other {what}')
        for x, y in zip(a, b) if isinstance(a, list) else [(a, b)]:
            if x != y: print('   own:', repr(x)[:300], '\n   now:', repr(y)[:300]); break
print(len(own[0]), 'answers', 'LIMITS FAILED' if bad else 'LIMITS OK')
sys.exit(bad > 0)
