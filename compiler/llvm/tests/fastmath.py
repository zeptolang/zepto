#!/usr/bin/env python3
"""No release build may compute floats differently from the own build (owner's decision of 21 Dec: no automatic fusing,
ever; a multiply-add only where the program asks for one). This checks the LLVM IR that zc writes:
  - no fast-math flag on any instruction (fast, contract, reassoc, nnan, ninf, nsz, arcp, afn), no !fpmath;
  - no @llvm.fmuladd (which LLVM may fuse) and no fast-math attributes of functions ("unsafe-fp-math" and the like);
  - a call of @llvm.fma.f64 only for the explicit multiply-adds of the IR (ops fmadd, fmsub, fnmsub, fnmadd), one each;
  - ll.sh and rt.sh compile with -ffp-contract=off (the C runtime, and the .ll as a guard).
usage: fastmath.py ZC WORKDIR tests|models|postbench|services|PATH...      exit 1 on any finding, 3 if a set is empty
Modes: darwin with the default hints, linux with every hint switched, the check mode."""
import glob, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(os.path.dirname(os.path.dirname(here)))
bench = os.path.dirname(os.path.dirname(root))
zc, work = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
MODES = {'darwin': {'ZEPTO_TARGET': 'darwin/arm64'},
         'hints': {'ZEPTO_TARGET': 'linux/arm64', 'ZEPTO_LL_HINTS': 'tbaa,range,alloc,attrs,inv,inbounds,deref'},
         'check': {'ZEPTO_TARGET': 'darwin/arm64', 'ZEPTO_LL_CHECK': '1'}}
FLAG = re.compile(rb'\b(fadd|fsub|fmul|fdiv|frem|fneg|fcmp|call|select|phi|uitofp|sitofp|fptrunc|fpext)\s+((fast|contract|reassoc|nnan|ninf|nsz|arcp|afn)\b)')
BAD = [re.compile(p) for p in (rb'@llvm\.fmuladd', rb'"(unsafe-fp-math|no-nans-fp-math|no-infs-fp-math|no-signed-zeros-fp-math|approx-func-fp-math)"="true"', rb'!fpmath')]
FMA_OPS = re.compile(rb'^(fmadd|fmsub|fnmsub|fnmadd) ', re.M)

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

found = []
for name in ('ll.sh', 'rt.sh'):  # the C runtime and the .ll are compiled without contraction
    text = open(f'{root}/native/release_test/{name}').read()
    lines = [l for l in text.split('\n') if re.search(r'\bclang\b.*-O2', l) or l.startswith('F="')]
    for l in lines:
        if '-ffp-contract=off' not in l and '-flto -Wl' not in l and '-emit-llvm -x c -' not in l:  # not the probe of the cpu
            found.append(f'{name}: compiles without -ffp-contract=off: {l.strip()[:120]}')

jobs = []
for a in sys.argv[3:]:
    ps = programs(a)
    if not ps:
        print('no programs for', a)
        sys.exit(3)
    jobs += ps
os.makedirs(work, exist_ok=True)

def one(arg):
    n, prog = arg
    out = []
    for mode, env in MODES.items():
        e = {**{k: v for k, v in os.environ.items() if not k.startswith('ZEPTO_LL') and k != 'ZEPTO_TARGET'}, **env}
        ll, ir = f'{work}/{n}.{mode}.ll', f'{work}/{n}.ir'
        r = subprocess.run([zc, 'build', '--release', '--rt', f'{root}/native/rt/rt_arm64.elf', prog, '-o', ll], env=e, capture_output=True)
        if r.returncode or not os.path.exists(ll):
            return prog, None
        text = open(ll, 'rb').read()
        for m in FLAG.finditer(text):
            out.append(f'{mode}: flag {m.group(2).decode()} on {m.group(1).decode()}')
        for p in BAD:
            if p.search(text): out.append(f'{mode}: {p.pattern.decode()}')
        if mode == 'darwin':
            subprocess.run([zc, 'emit-ir', '--rt', f'{root}/native/rt/rt_arm64.elf', prog, '-o', ir], env=e, capture_output=True)
            want = len(FMA_OPS.findall(open(ir, 'rb').read())) if os.path.exists(ir) else 0
            have = text.count(b'call double @llvm.fma.f64(')
            if have != want: out.append(f'{mode}: {have} calls of llvm.fma for {want} multiply-adds of the IR')
        os.remove(ll)
    return prog, out

with ThreadPoolExecutor(int(os.environ.get('JOBS', '6'))) as ex:
    rs = list(ex.map(one, enumerate(jobs)))
built = [r for r in rs if r[1] is not None]
for p, out in built:
    for o in out:
        found.append(f'{os.path.relpath(p, bench)}: {o}')
for f in found[:40]:
    print(f)
print(f'{len(jobs)} programs, {len(built)} built in {len(MODES)} modes, {len(found)} findings', 'FASTMATH OK' if not found else 'FASTMATH FAILED')
sys.exit(1 if found else 0)
