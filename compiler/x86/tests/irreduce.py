#!/usr/bin/env python3
"""Makes a module that differs between ARM64 and x86-64 smaller: instructions become constants while the difference stays.
usage: irreduce.py ZC MODULE.ir WORKDIR      (darwin; prints the instructions that are left)"""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
zc, src, work = map(os.path.abspath, sys.argv[1:4]); os.makedirs(work, exist_ok=True)
root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
lines = open(src).read().split('\n')
def differs(ls, tag):
    res = []
    for arch in ('arm64', 'amd64'):
        p = f'{work}/{tag}.{arch}'
        open(p + '.ir', 'w').write('\n'.join('target darwin/' + arch if l.startswith('target ') else l for l in ls))
        if subprocess.run([zc, 'link', p + '.ir', '-o', p], cwd=root, capture_output=True).returncode: return False
        try: r, again = (subprocess.run([p], capture_output=True, timeout=20) for _ in range(2))
        except subprocess.TimeoutExpired: return False
        if r.stdout != again.stdout: return False  # an address in the output
        res.append((r.stdout, r.returncode, r.stderr))
    return res[0] != res[1]
cls = None; can = []; name = ''
simple = {}
for k, l in enumerate(lines):
    w = l.split(' ')
    if w[0] == 'func': name = w[1]
    if w[0] == 'regs': cls = w[1]
    if len(w) >= 14 and name not in ('f_init',) and w[0] not in ('br', 'fbr', 'jmp', 'ret', 'frame', 'sym'):
        if w[11] in ('rt_try_enter', 'rt_try_leave', 'rt_out_int', 'rt_out_float', 'rt_out_str'): continue
        if name == 'f_main' and w[0] == 'addr': continue
        d = int(w[1])
        new = None if d < 0 else f'{"const" if cls[d] == "i" else "fconst"} {d} -1 -1 -1 0 eq 0 0 0 0 - -1 -1'
        if new == l: continue
        simple[k] = new; can.append(k)
def apply(gone): return [simple[k] if k in gone else l for k, l in enumerate(lines) if not (k in gone and simple[k] is None)]
assert differs(lines, 'x'), 'no difference to begin with'
gone = set(); size = max(1, len(can) // 2)
while True:
    left = [k for k in can if k not in gone]; parts = [left[i:i + size] for i in range(0, len(left), size)]; hit = False
    with ThreadPoolExecutor(8) as ex: res = list(ex.map(lambda t: differs(apply(gone | set(t[1])), f'p{t[0] % 1000}'), enumerate(parts)))
    for p, r in zip(parts, res):
        if r and (not hit or differs(apply(gone | set(p)), 'q')): gone |= set(p); hit = True
    if not hit:
        if size == 1: break
        size = max(1, size // 2)
out = apply(gone); open(work + '/reduced.ir', 'w').write('\n'.join(out))
print(len(can), 'instructions,', len(can) - len(gone), 'left')
for k in can:
    if k not in gone: print(k, lines[k])
