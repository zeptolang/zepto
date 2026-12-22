#!/usr/bin/env python3
"""Random programs that do everything with maps and sets that the language can, with keys of every type, few and many, hits
and misses, removals, changes during a loop and errors that are caught.
usage: maprand.py DIR FILES [SEED]     writes DIR/mapSEED-N.zepto, for same.py and for a comparison with an older runtime"""
import os, random, sys

KEYS = {  # type: how a key is made of the int x
    'int': ['x', 'x * 1048576', '-x', 'x * 4294967296 + 7', '(x * 2654435761) % 1000003'],
    'str': ['f"{x}"', 'f"k{x}"', 'f"client-{x}"', 'f"a text that is much longer than the others {x} and goes on"', 'str(x) + "é"', '"abcdefghijklmnopqrstuvwxyz"[x % 9:x % 27]',
            '"abcdefg"[:x % 8] + str(x // 8)', '("x" * (x % 40))'],
    'float': ['float(x) / 4.0', '-float(x)', '0.0 * float(-x)', 'float(x) * 1e300'],
    'bool': ['x % 2 == 0'],
    'Color': ['[Red, Green, Blue][x % 3]'],
    '(int, int)': ['(x, x % 7)', '(x % 5, x)', '(x // 16, x % 16)'],
    '(str, int)': ['(f"{x % 9}", x)', '(f"a longer text, {x % 5}", x // 5)', '("", x)'],
    '(int, str, bool)': ['(x % 3, f"n{x}", x % 2 == 0)', '(x, "same", true)'],
    '((int, int), str)': ['((x, x), "a")', '((x % 4, 1), f"{x // 4}")'],
    '(float, Color)': ['(float(x % 6), [Red, Green, Blue][x % 3])', '(0.0 * float(-x), Red)'],
}
VALUES = {'int': ['i', 'x * 3', '-i'], 'str': ['f"v{i}"', '"w"', 'str(x)']}

class Prog:
    def __init__(self, r):
        self.r, self.out, self.n = r, ['enum Color { Red, Green, Blue }', ''], 0

    def map_fn(self):
        r = self.r; self.n += 1
        K, V = r.choice(list(KEYS)), r.choice(['int', 'int', 'str']); key = lambda: r.choice(ks)
        ks = r.sample(KEYS[K], r.randint(1, min(2, len(KEYS[K])))); pool = r.choice([3, 7, 8, 9, 12, 20, 60, 300, 5000]); rounds = r.choice([20, 100, 1000, 6000])
        plus = '1' if V == 'int' else '"+"'; none = '0' if V == 'int' else '""'
        val = lambda: r.choice(VALUES[V]); small = 'if len(s) > 200 { s = s[100:] }'
        ops = [
            lambda: [f'm[k] = {val()}'], lambda: [f'm[k] = {val()}'], lambda: [f'm[k] = m.get(k, {none}) + {plus}'],
            lambda: ['if k in m {', f'    m[k] += {plus}', '} else {', f'    m[k] = {val()}', '}'],
            lambda: ['if k in m { s += str(m[k]) } else { miss += 1 }'], lambda: [f's += str(m.get(k, {none}))'],
            lambda: ['let o = m.get(k)', 'if o != none { s += str(o!) }'], lambda: [f's += str(m.setdefault(k, {val()}))'],
            lambda: ['if k in m { s += str(m.pop(k)) }'], lambda: ['if k in m { m.pop(k) }'], lambda: [f's += str(m.pop(k, {none}))'],
            lambda: ['try { s += str(m[k]) } catch e { if miss < 3 { print(e) }', '    miss += 1 }'],
            lambda: ['try { m.pop(k) } catch e { if miss < 3 { print(e) }', '    miss += 1 }'],
            lambda: [f'if i % {r.randint(40, 90)} == 0 {{ m.clear() }}'], lambda: [f'if i % {r.randint(30, 60)} == 1 {{ c = m.copy() }}'],
            lambda: [f'if i % {r.randint(30, 60)} == 2 {{ m.update(c) }}'], lambda: ['if m == c { s += "=" }'],
            lambda: [f'if i % {r.randint(50, 90)} == 3 {{', '    let seen = 0', '    for a, b in m.items() {', '        seen += 1', '        if seen > 300 { break }', f'        if seen % 3 == 0 {{ m[a] = {val()} }}', '        s += str(b)', '    }', '}'],
            lambda: [f'if i % {r.randint(50, 90)} == 4 {{', '    let seen = 0', '    for a in m {', '        seen += 1', '        if seen > 50 { break }', f'        if seen % 4 == 1 and k not in m and len(m) > 1 {{', '            m.pop(a)', f'            m[k] = {val()}', '        }', '    }', '}'],
            lambda: [f'if i % {r.randint(50, 90)} == 5 {{', '    try {', '        for a in m { if k in m { m.pop(k) } else { m[k] = ' + val() + ' } }', '    } catch e { if miss < 9 { print(e) }', '        miss += 1 }', '}'],
            lambda: [f'if i % {r.randint(50, 90)} == 6 {{ s += str(len(m.keys())) + str(m.values()[:3]) + str(m.items()[:2]) }}'],
            lambda: ['let q = k', 'm[q] = m.get(k, ' + none + ') + ' + plus, 's += str(m[q])'],
        ]
        f = [f'fn maps{self.n}() {{', f'    let m: {{{K}: {V}}} = {{}}', f'    let c: {{{K}: {V}}} = {{}}', '    let s = ""', '    let miss = 0', f'    let z = {r.randint(1, 99999)}', f'    for i in range({rounds}) {{',
             '        z = (z * 48271) % 2147483647', f'        let x = z % {pool}']
        for j in range(r.randint(3, 9)):
            f += ['        if true {' if r.random() < .5 else f'        if z % {r.randint(2, 11)} == {r.randint(0, 1)} {{', f'            let k = {key()}'] + ['            ' + l for l in r.choice(ops)()] + ['        }']
        f += ['        if len(s) > 400 { s = s[200:] }', '    }', '    print(len(m), len(c), miss, s)', '    if len(m) < 50 { print(m) } else { print(m.items()[:20], m.items()[-20:]) }', '    print(m == c, c == c.copy())', '}', '']
        self.out += f; return f'maps{self.n}'

    def set_fn(self):
        r = self.r; self.n += 1; K = r.choice(list(KEYS)); ks = KEYS[K]; pool = r.choice([5, 8, 9, 30, 400])
        ops = ['a.add(k)', 'a.add(k)', 'b.add(k)', 'if k in a { n += 1 }', 'a.discard(k)', 'if k in b { b.remove(k) }', 'try { a.remove(k) } catch e { if n < 5 { print(e) } }',
               'if i % 37 == 0 { a = a | b }', 'if i % 41 == 0 { b = a & b }', 'if i % 43 == 0 { b = a - b }', 'if i % 47 == 0 { a = a ^ b }', 'if i % 53 == 0 { b = a.copy() }', 'if a == b { n += 100 }',
               'if i % 59 == 0 { for e in b { if e not in a { n += 1 } } }', 'if i % 61 == 0 { b = set(list(a)) }', 'if i % 97 == 0 { a.clear() }']
        f = [f'fn sets{self.n}() {{', f'    let a: {{{K}}} = set()', f'    let b: {{{K}}} = set()', '    let n = 0', f'    let z = {r.randint(1, 99999)}', f'    for i in range({r.choice([50, 500, 3000])}) {{', '        z = (z * 48271) % 2147483647', f'        let x = z % {pool}']
        for j in range(r.randint(4, 10)): f += [f'        if z % {r.randint(1, 7)} == 0 {{', f'            let k = {r.choice(ks)}', '            ' + r.choice(ops), '        }']
        f += ['    }', '    print(len(a), len(b), n)', '    print(list(a)[:30], list(b)[-30:])', '}', '']
        self.out += f; return f'sets{self.n}'

out, files = sys.argv[1], int(sys.argv[2]); seed = sys.argv[3] if len(sys.argv) > 3 else '1'
os.makedirs(out, exist_ok=True)
for n in range(files):
    p = Prog(random.Random(f'{seed}/{n}'))
    calls = [p.map_fn() if p.r.random() < .75 else p.set_fn() for _ in range(12)]
    open(f'{out}/map{seed}-{n}.zepto', 'w').write('\n'.join(p.out + ['fn main() {'] + [f'    print("{c}")\n    {c}()' for c in calls] + ['}', '']))
