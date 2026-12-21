"""Every operator with every pair of types that `zepto check` accepts (about 630 of 16,000 forms): what the program prints
and how it ends must be what the frozen reference says (reference.py). In the dev container, about a minute:

    ZEPTO_REF=path/to/zepto-026 python3 tests/native/ops.py path/to/zepto       the last line is OPS OK or OPS FAILED

One difference is known and right: 0.2.6 finds an Html unequal to itself."""
import concurrent.futures as cf, os, re, resource, shutil, subprocess, sys
import reference

if len(sys.argv) != 2: sys.exit(__doc__)
resource.setrlimit(resource.RLIMIT_CORE, (0, 0)) # a form that crashes leaves no dump of its memory
zepto, out = os.path.abspath(sys.argv[1]), reference.temp()
KNOWN = {'h == h', 'h != h'}
V = {'i': '3', 'j': '-2', 'big': 'big(5)', 'f': '2.5', 'b': 'true', 's': '"ab"', 'h': 'html"<b>{1}</b>"', 'xs': '[1, 2]', 'ys': '["a", "b"]', 'fs': '[0.5, 1.5]',
     'm': '{"a": 1, "b": 2}', 'st': '{1, 2}', 'ss': '{"a", "c"}', 't': '(1, "x")', 'u': '(2, "a")', 'o': 'opt(1)', 'n': 'opt(0)', 'os': 'opts("q")', 'e': 'Red', 'c': 'Box(2)', 'p': 'P(1, 2.5)'}
PRE = '''enum E { Red, Box(int) }
struct P { a: int, b: float }
fn opt(x: int) -> int? { if x == 0 { return none }
    return x }
fn opts(x: str) -> str? { if x == "" { return none }
    return x }
'''
OPS = ['+', '-', '*', '/', '//', '%', '**', '<<', '>>', '&', '|', '^', '==', '!=', '<', '<=', '>', '>=', 'and', 'or', 'in', 'not in', '??']
exprs = [f'{a} {op} {b}' for op in OPS for a in V for b in V]
stm = [f'{a} {op}= {b}' for op in OPS[:12] for a in V for b in V]
un = [f'{u}{a}' for u in ('-', '~', 'not ') for a in V] + [f'{f}({a})' for f in ('len', 'str', 'int', 'float', 'bool', 'big', 'abs', 'sum', 'min', 'max', 'sorted', 'reversed', 'list', 'set', 'hash', 'repr', 'any', 'all', 'round', 'json', 'ord', 'enumerate', 'dict', 'tuple', 'divmod', 'pow') for a in V]
def names(x): return [k for k in V if k in x.replace('(', ' ').replace(')', ' ').replace('-', ' ').replace('~', ' ').split()]
def body(x, isstm):
    ns = names(x); l = ''.join(f'    let {k} = {V[k]}\n' for k in ns)
    if isstm: a = x.split()[0]; return l + f'    {x}\n    print({a})\n'
    return l + f'    print({x})\n'
items = [(x, False) for x in exprs + un] + [(x, True) for x in stm]
def check(it):
    k, (x, st) = it; f = f'{out}/c{k}.zepto'; open(f, 'w').write(PRE + 'fn main() {\n' + body(x, st) + '}\n')
    r = subprocess.run([zepto, 'check', f], capture_output=True, text=True)
    if r.returncode != 0: os.remove(f); return None
    b = subprocess.run([zepto, 'build', f, '-o', f'{out}/p{k}'], capture_output=True, text=True)
    if b.returncode != 0: res = 'BUILD: ' + b.stderr.strip()[-160:]
    else:
        q = subprocess.run([f'{out}/p{k}'], capture_output=True, text=True, timeout=20); res = q.stdout + (q.stderr.replace(f'c{k}.zepto', '') if q.returncode == 1 else '') + f'[{q.returncode}]'; os.remove(f'{out}/p{k}')
    os.remove(f); return x, st, res
with cf.ThreadPoolExecutor(8) as ex: got = [g for g in ex.map(check, enumerate(items)) if g]
print(len(items), 'forms,', len(got), 'accepted', flush=True)
# the reference: one program, a function for each, one after the other in processes by index
src = PRE + ''.join(f'fn q{k}() {{\n{body(x, st)}}}\n' for k, (x, st, _) in enumerate(got)) + 'fn main() {\n    let k = int(args()[0])\n' + ''.join(f'    if k == {k} {{ q{k}() }}\n' for k in range(len(got))) + '}\n'
open(f'{out}/all.zepto', 'w').write(src)
r = reference.build(f'{out}/all.zepto', f'{out}/all')
if r.returncode: sys.exit('the reference does not build: ' + r.stderr.decode()[:1500])
def run(k):
    q = subprocess.run([f'{out}/all', str(k)], capture_output=True, text=True, timeout=20); return q.stdout + (q.stderr if q.returncode == 1 else '') + f'[{q.returncode}]'
norm = lambda s: re.sub(r'\S*:\d+(:\d+)?', 'AT', s)
bad = 0
with cf.ThreadPoolExecutor(8) as ex:
    for (x, st, res), want in zip(got, ex.map(run, range(len(got)))):
        if x not in KNOWN and (norm(res).split('\n')[0] != norm(want).split('\n')[0] or res[-3:] != want[-3:]): bad += 1; print(f'{x:16} new {res[:90]!r}  0.2.6 {want[:90]!r}')
shutil.rmtree(out); print(bad, 'different'); print('OPS', 'FAILED' if bad else 'OK'); sys.exit(bad > 0)
