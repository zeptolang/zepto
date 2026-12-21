#!/usr/bin/env python3
"""The LLVM IR of zc against the frozen Go translator (branch release-full, native/llgen.go), byte for byte.
usage: [MODES=darwin,linux,check,nolines] [JOBS=6] diff.py ZC ORACLE WORKDIR tests|models|postbench|services|PATH...
ZC is build/zc, ORACLE a zepto built from release-full (ZEPTO_LL=OUT writes its .ll). Each program is built by both in
every mode: darwin and linux (ZEPTO_TARGET), check (ZEPTO_LL_CHECK=1, darwin), nolines (ZEPTO_LL_LINES=0, darwin),
hints (every hint switched, linux; not in the default MODES).
A program that both refuse counts as refused; one that only one of them builds, or a different text, as DIFFERS.
In the check mode llcheck.go writes a test for each fact of a Go map in Go's random order: a difference there is told
apart ("check order") when the texts differ only in loads of registers, the same loads in each function, and the
lines "llcheck: ..." on stderr are compared too (as sorted lines).
Exit 1 on any difference, 3 when a set was asked for but is empty."""
import glob, os, re, subprocess, sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(os.path.dirname(here))
bench = os.path.dirname(os.path.dirname(root))
zc, oracle, work = (os.path.abspath(a) for a in sys.argv[1:4])
modes = os.environ.get('MODES', 'darwin,linux,check,nolines').split(',')
ENV = {'darwin': {'ZEPTO_TARGET': 'darwin/arm64'}, 'linux': {'ZEPTO_TARGET': 'linux/arm64'},
       'check': {'ZEPTO_TARGET': 'darwin/arm64', 'ZEPTO_LL_CHECK': '1'}, 'nolines': {'ZEPTO_TARGET': 'darwin/arm64', 'ZEPTO_LL_LINES': '0'},
       'hints': {'ZEPTO_TARGET': 'linux/arm64', 'ZEPTO_LL_HINTS': 'tbaa,range,alloc,attrs,inv,inbounds,deref,-const,-cold'}}

def programs(what):
    if what == 'tests':
        return sorted(sum((glob.glob(f'{root}/{p}/*.zepto') for p in ('tests/native', 'tests', 'examples')), [])) + \
            sorted(d for d in glob.glob(f'{root}/tests/testing/*') + [f'{root}/examples/polls'] if os.path.isdir(d))
    if what == 'models':
        out = []
        for d in sorted(glob.glob(f'{bench}/zepto-bench/results/*/code/*/zepto/*/s*/a1')):
            fs = glob.glob(d + '/*.zepto')
            out += [d] if len(fs) > 1 else fs
        return out
    if what == 'postbench':
        return sorted(glob.glob(f'{bench}/wt/postbench/zepto/*.zepto')) + sorted(glob.glob(f'{root}/native/release_test/*.zepto'))
    if what == 'services':
        return sorted(d for d in glob.glob(f'{bench}/wt/bench/bench/services/*') if os.path.isdir(d))
    return [os.path.abspath(what)]

jobs = []
asked = [a for a in sys.argv[4:]]
for a in asked:
    ps = programs(a)
    if not ps:
        print('no programs for', a)
        sys.exit(3)
    jobs += ps
os.makedirs(work, exist_ok=True)

LOAD = re.compile(rb'  %t\d+ = load (volatile )?(i64|double), ptr %v\d+, align 8')

def order_only(x, y):
    # the same lines but for loads of registers, and in each function the same loads (Go's random order of the tests)
    a, b = x.split(b'\n'), y.split(b'\n')
    if len(a) != len(b): return False
    fa, fb = [], []
    for p, q in zip(a, b):
        if p.startswith(b'define '): fa.append([]); fb.append([])
        if p != q:
            if not (LOAD.fullmatch(p) and LOAD.fullmatch(q)) or not fa: return False
            fa[-1].append(p.split(b' = ')[1]); fb[-1].append(q.split(b' = ')[1])
    return all(sorted(u) == sorted(v) for u, v in zip(fa, fb))

def one(arg):
    n, prog = arg
    res = {}
    for mode in modes:
        env = {**{k: v for k, v in os.environ.items() if not k.startswith('ZEPTO_LL') and k != 'ZEPTO_TARGET'}, **ENV[mode]}
        a, b = f'{work}/{n}.{mode}.go.ll', f'{work}/{n}.{mode}.zc.ll'
        for f in (a, b):
            if os.path.exists(f): os.remove(f)
        g = subprocess.run([oracle, 'build', '--native', prog, '-o', f'{work}/{n}.{mode}.native'], env={**env, 'ZEPTO_LL': a}, capture_output=True, text=True, errors='replace')
        z = subprocess.run([zc, 'build', '--release', '--rt', f'{root}/native/rt/rt_arm64.elf', prog, '-o', b], env=env, capture_output=True, text=True, errors='replace')
        gl, zl = os.path.exists(a) and g.returncode == 0, os.path.exists(b) and z.returncode == 0
        if not gl and not zl:
            res[mode] = ('refused', '')
        elif gl != zl:
            res[mode] = ('DIFFERS', f'go {g.returncode} {g.stderr.strip()[-150:]!r} zc {z.returncode} {z.stderr.strip()[-150:]!r}')
        else:
            x, y = open(a, 'rb').read(), open(b, 'rb').read()
            told = lambda s: sorted(l for l in s.split('\n') if l.startswith('llcheck:'))
            if x == y and told(g.stderr) == told(z.stderr):
                res[mode] = ('same', '')
            elif mode == 'check' and order_only(x, y) and told(g.stderr) == told(z.stderr):
                res[mode] = ('check order', '')
            else:
                res[mode] = ('DIFFERS', f'{len(x)} vs {len(y)} bytes; diff {a} {b}')
            if res[mode][0] == 'same':
                for f in (a, b): os.remove(f)
        native = f'{work}/{n}.{mode}.native'
        if os.path.exists(native): os.remove(native)
    return prog, res

with ThreadPoolExecutor(int(os.environ.get('JOBS', '6'))) as ex:
    rs = list(ex.map(one, enumerate(jobs)))
bad = 0
for mode in modes:
    c = Counter(r[mode][0] for _, r in rs)
    print(mode, dict(c))
    for p, r in rs:
        if r[mode][0] == 'DIFFERS':
            bad += 1
            print('  DIFFERS', os.path.relpath(p, bench), r[mode][1])
        elif r[mode][0] == 'check order':
            print('  check order', os.path.relpath(p, bench))
print(f'{len(jobs)} programs, {len(modes)} modes', 'SELFLL DIFF OK' if bad == 0 else f'{bad} DIFFERS')
print('load', os.getloadavg())
sys.exit(1 if bad else 0)
