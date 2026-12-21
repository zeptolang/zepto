"""The speed of four small programs in Zepto, C and, where Go is installed, Go: the best of seven runs in seconds.
    python3 tests/perf/run.py path/to/zepto [--release]      needs cc; run it on a quiet computer"""
import os, shutil, subprocess, sys, tempfile, time

if len(sys.argv) < 2: sys.exit(__doc__)
zepto = os.path.abspath(sys.argv[1]); os.chdir(os.path.dirname(os.path.abspath(__file__)))
with tempfile.TemporaryDirectory() as t:
    subprocess.run([zepto, 'build', 'p.zepto', '-o', t + '/Zepto', *sys.argv[2:]], check=True)
    subprocess.run(['cc', '-O2', '-o', t + '/C', 'p.c'], check=True); names = ['Zepto', 'C']
    if shutil.which('go'): subprocess.run(['go', 'build', '-o', t + '/Go', 'p.go'], check=True); names.append('Go')
    print(f"{'':8}" + ''.join(f'{n:>8}' for n in names))
    for k in ('sieve', 'lcs', 'matmul', 'map'):
        best, said = [], set()
        for n in names:
            times = []
            for _ in range(7):
                s = time.perf_counter(); out = subprocess.run([f'{t}/{n}', k], capture_output=True, text=True, check=True).stdout; times.append(time.perf_counter() - s)
            best.append(min(times)); said.add(f'{float(out.split()[0]):.6g}')
        print(f'{k:8}' + ''.join(f'{x:8.2f}' for x in best), '' if len(said) == 1 else f'DIFFERENT ANSWERS {said}')
