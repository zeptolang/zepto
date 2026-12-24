#!/usr/bin/env python3
"""Does map_bits of compiler/ir/obj.zepto say of the keys of a map the same as how_of of native/rt/map.c? A compiled program gives the
runtime only the result, and a wrong one would compare texts by their addresses. Builds a runtime that compares both for every map a
program makes, and programs with maps and sets with 200 types of keys, in variables, results and structs; then the same with mistakes in how_of,
which must be noticed.     usage: mapbits.py ZC"""
import os, random, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(os.path.dirname(here))
HEADS = ['Map *map_empty(Desc *kd, u64 bits) {\n', 'Map *map_empty_at(MapPlace *to, Desc *kd, u64 bits) {', 'void map_empty_in(Map *at, Desc *kd, u64 bits) {']
CHECK = '''    if ((bits & ~(1ull << 56)) != map_bits(kd, kd->kind == K_INT || kd->kind == K_FLOAT || kd->kind == K_BOOL, bits >> 58 & 1)) failc("the compiler and the runtime differ");
'''
MISTAKES = {'': [], 'a pair is a tuple': [('how == FIELDS ? PAIR : how', '0 ? PAIR : how')], 'seven fields are too many': [('if (i == 7 ||', 'if (i == 6 ||')],
            'an enum is not a word': [(' || k == K_ENUM; }', '; }')], 'the first field that is a text is not seen': [('how |= (k == K_STR) << i;', 'how |= (i && k == K_STR) << i;')]}
BASE = {'int': 'x', 'str': 'f"{x}"', 'bool': 'x > 1', 'float': 'float(x)', 'E': '[A, B, C][x % 3]'}


def key(r, deep=0):
    """a type and the expression of a key made of x"""
    n = r.choice([0, 1, 2, 2, 3, 4, 6, 7, 7, 8]) if not deep else r.choice([0, 0, 2])
    if n < 2: return r.choice(list(BASE.items()))
    kinds = r.choice([['int'], ['int', 'str'], ['int', 'bool', 'E'], ['str'], list(BASE)])
    parts = [key(r, 1) if not deep and r.random() < 0.08 else (k, BASE[k]) for k in (r.choice(kinds) for _ in range(n))]
    return '(' + ', '.join(p[0] for p in parts) + ')', '(' + ', '.join(p[1] for p in parts) + ')'


def program(seed, n=50):
    r = random.Random(seed); out = ['enum E { A, B, C }']; calls = []
    for i in range(n):
        (k, e), v = (list(BASE.items())[i] if i < len(BASE) else key(r)), r.choice(['int', 'str', '[int]'])
        val = {'int': 'x', 'str': 'str(x)', '[int]': '[x]'}[v]
        out.append(f'''struct S{i} {{
    m: {{{k}: {v}}} = {{}}
    s: {{{k}}} = set()
}}
fn made{i}(n: int) -> {{{k}: {v}}} {{
    let m: {{{k}: {v}}} = {{}}
    for x in range(n) {{ m[{e}] = {val} }}
    return m
}}
fn f{i}() {{
    let at = S{i}()
    let m: {{{k}: {v}}} = {{}}
    for x in range(20) {{
        at.m[{e}] = {val}
        at.s.add({e})
        m[{e}] = {val}
        let k = {e}
        assert k in at.m and k in at.s
    }}
    let c = {{{e}: x for x in range(3)}}
    let d = {{{e} for x in range(3)}}
    assert at.m == m and m == made{i}(20) and len(made{i}(0)) == 0 and at.s == set(m.keys()) and len(d) == len(c)
}}''')
        calls.append(f'    f{i}()')
    return '\n'.join(out + ['fn main() {'] + calls + ['    print("DONE")', '}']) + '\n'


def runtime(d, name, edits):
    src = f'{d}/{abs(hash(name))}'; shutil.copytree(f'{root}/native/rt', src, ignore=lambda _, fs: [f for f in fs if not f.endswith(('.c', '.h'))])
    s = open(src + '/map.c').read()
    for a, b in [(h, h + '\n' * (h[-1] != '\n') + CHECK) for h in HEADS] + edits:
        assert s.count(a) == 1, (name, a, s.count(a)); s = s.replace(a, b)
    s = s.replace('// An empty map. What', 'u64 map_bits(Desc *kd, i64 kkind, i64 vkind);\n// An empty map. What', 1)
    open(src + '/map.c', 'w').write(s)
    q = subprocess.run(['sh', f'{root}/native/x86/build.sh', src + '.elf'], env={**os.environ, 'RT_DIR': src, 'ARCH': os.environ.get('ARCH', 'arm64')}, capture_output=True, text=True)
    if q.returncode: sys.exit(q.stdout[-900:] + q.stderr[-900:])
    return src + '.elf'


def main():
    zc = os.path.abspath(sys.argv[1]); bad = 0
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(int(os.environ.get('JOBS', '2'))) as ex:
        for i in range(4): open(f'{d}/p{i}.zepto', 'w').write(program(i))
        rts = dict(zip(MISTAKES, ex.map(lambda n: runtime(d, n, MISTAKES[n]), MISTAKES)))
        def one(j):
            name, i = j; p = f'{d}/p{i}-{abs(hash(name))}'
            q = subprocess.run([zc, 'build', f'{d}/p{i}.zepto', '-o', p], env={**os.environ, 'ZEPTO_RT': rts[name]}, capture_output=True, text=True)
            if q.returncode: sys.exit('not built: ' + (q.stdout + q.stderr)[-600:])
            q = subprocess.run([p], capture_output=True, text=True)
            return 'DONE' if q.stdout == 'DONE\n' and q.returncode == 0 else 'differ' if 'the compiler and the runtime differ' in q.stderr else 'WRONG ' + (q.stdout + q.stderr)[-300:]
        for name in MISTAKES:
            got = list(ex.map(one, [(name, i) for i in range(4)]))
            ok = got == ['DONE'] * 4 if not name else 'differ' in got
            bad += not ok
            print(('as it is' if not name else 'mistake: ' + name) + ':', 'ok' if ok else got)
    print('BITS OK' if not bad else 'BITS WRONG')
    sys.exit(bool(bad))


if __name__ == '__main__': main()
