"""What aliasrand.py and enumrand.py share: builds random programs with a compiler and a runtime, runs them, compares with what the model says."""
import os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))


def main(program, mark, what):
    """program(seed) gives the text and the output; mark finds in the text for LLVM what the test is about, so that a run that tests nothing is seen."""
    if len(sys.argv) < 3: sys.exit(sys.modules['__main__'].__doc__)
    zc, rt = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
    nums = [int(a) for a in sys.argv[3:] if a != 'all']
    seed, count, both = nums[0] if nums else 1, nums[1] if len(nums) > 1 else 100, 'all' in sys.argv

    def run(s):
        text, want = program(s)
        p = f'{tmp}/{s}'
        open(p + '.zepto', 'w').write(text)
        args = ['--target', 'darwin/arm64', '--rt', rt + '/rt_arm64.elf', '--tls', rt + '/tls_arm64.elf']
        q = subprocess.run([zc, 'build', p + '.zepto', '-o', p + '.out'] + args, capture_output=True, text=True)
        if q.returncode: return s, 'not built: ' + (q.stderr + q.stdout)[:300] + '\n' + text, 0
        ll = subprocess.run([zc, 'build', '--release', p + '.zepto', '-o', p + '.ll'] + args[:4], capture_output=True, text=True)
        n = len(re.findall(mark, open(p + '.ll').read())) if ll.returncode == 0 else 0
        got = {'ordinary': subprocess.run([p + '.out'], capture_output=True, text=True, timeout=20)}
        if both:
            q = subprocess.run(['sh', f'{tmp}/lib/llvm.sh', 'build', p + '.zepto', p + '.rel', 'darwin/arm64'], capture_output=True, text=True)
            if q.returncode: return s, 'release: ' + (q.stderr + q.stdout)[:300], n
            got['release'] = subprocess.run([p + '.rel'], capture_output=True, text=True, timeout=20)
        for k, g in got.items():
            if g.stdout != want or g.returncode: return s, f'{k}: other output (exit {g.returncode}) {g.stderr[:200]}\n--- got\n{g.stdout[:1500]}\n--- want\n{want[:1500]}\n--- program\n{text}', n
        for e in ('.zepto', '.out', '.ll', '.rel'):
            if os.path.exists(p + e): os.remove(p + e)
        return s, '', n

    with tempfile.TemporaryDirectory() as tmp:
        if both:
            os.mkdir(tmp + '/lib')
            for f in ('rt_arm64.elf', 'tls_arm64.elf', 'rt_inline.ll'): os.symlink(f'{rt}/{f}', f'{tmp}/lib/{f}')
            os.symlink(zc, tmp + '/lib/zc'); os.symlink(f'{here}/../../release/llvm.sh', tmp + '/lib/llvm.sh')
        bad = places = some = 0
        with ThreadPoolExecutor(int(os.environ.get('JOBS', '3'))) as ex:
            for s, why, n in ex.map(run, range(seed, seed + count)):
                places += n; some += n > 0
                if why:
                    bad += 1
                    if bad < 4: print(f'seed {s}: {why}')
    print(f'{count} programs from seed {seed}, {some} with {what} ({places} places), {bad} wrong')
    sys.exit(bad > 0)
