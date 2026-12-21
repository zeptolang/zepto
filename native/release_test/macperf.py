#!/usr/bin/env python3
"""The kernels of tests/perf/p.zepto on a Mac, best of 5 (CPU time): RT=DIR macperf.py zepto WORKDIR [more] [hints] [lto]
With more: the kernels of more.zepto, which have no hand-written C beside them.
With hints: straight to LLVM with no hint at all, with one at a time, and with all of them (ZEPTO_LL_HINTS)."""
import os, re, resource, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(os.path.dirname(here))
zepto, work = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
os.makedirs(work, exist_ok=True)
HINTS = ['const', 'cold', 'tbaa', 'range', 'alloc', 'attrs', 'inv', 'inbounds', 'deref']
more = 'more' in sys.argv[3:]
source = here + '/more.zepto' if more else root + '/tests/perf/p.zepto'
kernels = ('grid', 'nbody', 'fib', 'words', 'queue', 'find') if more else ('sieve', 'lcs', 'matmul', 'map')
def build(name, **env):
    subprocess.run(['sh', here + '/ll.sh', zepto, source, f'{work}/{name}'], env={**os.environ, **env}, check=True)
    return f'{work}/{name}'
if 'hints' in sys.argv[3:]:
    lto = {'LTO': '1'} if 'lto' in sys.argv[3:] else {'LTO': '0'}
    progs = [('none', build('none', ZEPTO_LL_HINTS='-const,-cold', **lto))]
    progs += [(h, build('with-' + h, ZEPTO_LL_HINTS=','.join({'-const', '-cold'} - {'-' + h} | {h}), **lto)) for h in HINTS]
    progs += [('all', build('all', ZEPTO_LL_HINTS=','.join(HINTS), **lto))]
else:
    subprocess.run(['clang', '-O2', '-w', '-o', work + '/hand', root + '/tests/perf/p.c'], check=True)
    ll = build('ll', LTO='0'); progs = [('own', ll + '.native'), ('C', build('c', VIA='c', LTO='0')), ('LLVM', ll), ('LLVM+LTO', build('lto', LTO='1')), ('hand C', work + '/hand')][:4 if more else 5]
def cpu(cmd):  # seconds, output, billions of instructions and of cycles: these two suffer less from the load of the machine
    a = resource.getrusage(resource.RUSAGE_CHILDREN); r = subprocess.run(['/usr/bin/time', '-l'] + cmd, capture_output=True, text=True); b = resource.getrusage(resource.RUSAGE_CHILDREN)
    n = lambda what: int(re.search(r'(\d+)\s+' + what, r.stderr).group(1)) / 1e9
    return b.ru_utime + b.ru_stime - a.ru_utime - a.ru_stime, r.stdout.strip(), n('instructions retired'), n('cycles elapsed')
print('load before', *['%.1f' % x for x in os.getloadavg()])
print('%-8s' % '', *['%9s' % n for n, _ in progs])
for k in kernels:
    best, outs, ins, cyc = [9.0] * len(progs), set(), [99.0] * len(progs), [99.0] * len(progs)
    for _ in range(5):  # in turns, so that a burst of load hits all of them
        for n, (_, p) in enumerate(progs):
            t, o, i, c = cpu([p, k]); best[n], ins[n], cyc[n] = min(best[n], t), min(ins[n], i), min(cyc[n], c); outs.add(float(o))
    print('%-8s' % k, *['%9.3f' % x for x in best], '' if len(outs) == 1 else f'OUTPUTS DIFFER {outs}')
    print('  instr.', *['%9.2f' % x for x in ins]); print('  cycles', *['%9.2f' % x for x in cyc])
print('load after', *['%.1f' % x for x in os.getloadavg()])
