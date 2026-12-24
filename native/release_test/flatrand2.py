#!/usr/bin/env python3
"""Random programs for compiler/ir/flat.zepto about short lists in frames, and elements that are chosen, given back by functions, by min and max,
and held. Written by a reviewer who had not seen flatrand.py, which had missed min and max of a list in a frame.
usage: flatrand2.py ZC [N=40] [SEED=1]    ZEPTO_RT: the runtime; RELEASE=1 ZEPTO=bin/zepto: --release instead; STRESS_RT=RT.elf (stress.py): also
with it; KEEP=DIR keeps what differs. Each program runs with ZEPTO_FLAT=0, as it is, with all and check, and all with ZEPTO_ESCAPE=check."""
import os, random, subprocess, sys, tempfile
USE = {'int': '{}', 'str': 'len({})', 'float': 'int({} * 4.0)', 'bool': '(if {} {{ 1 }} else {{ 0 }})'}
NEW = {'int': ['{i} * 7 % 13', '{i} + 3', '{i} * {i} % 17', '5'], 'str': ['str({i})', 'f"a{{{i}}}b"', '"xyz"', '"q" * ({i} % 4)'], 'float': ['float({i}) / 4.0', '1.5'], 'bool': ['{i} % 2 == 0', 'true']}

class T:
    def __init__(g, r, k, used):
        g.r, g.k, g.n = r, k, 0
        while True:
            g.st = r.random() < .5
            g.fs = [r.choice(['int', 'int', 'str', 'str', 'float', 'bool']) for _ in range(r.randrange(2, 5))]
            if g.st or tuple(g.fs) not in used: break
        if not g.st: used.add(tuple(g.fs))
        g.t = f'T{k}' if g.st else '(' + ', '.join(g.fs) + ')'
        g.names = [f'f{j}' for j in range(len(g.fs))] if g.st else [str(j) for j in range(len(g.fs))]
        g.tail = r.random() < .75
        g.calls = g.tail or r.random() < .3
        g.moves = r.random() < .5
        g.risk = r.random() < .15
        g.again = r.random() < .2; g.tries = r.random() < .3; g.strict = r.random() < .85; g.seen = {}   # lists get another list
    def name(g, a): g.n += 1; return f'{a}{g.n}'
    def new(g, i):
        v = ', '.join(g.r.choice(NEW[f]).format(i=i) for f in g.fs)
        return f'T{g.k}({v})' if g.st else f'({v})'
    def use(g, p):
        if g.calls and g.r.random() < .25: return f'val{g.k}({p})'
        j = g.r.randrange(len(g.fs)); return USE[g.fs[j]].format(f'{p}.{g.names[j]}')
    def ix(g, c): return g.r.choice(c['i'] + ['t % 7', 'n', '2', '1', '0'])
    def cond(g, c):
        i = g.ix(c); return g.r.choice([f'{i} % 2 == 0', f'({i} + n) % 3 == 1', f't % 5 > 2', f'{i} > 1'])
    def lit(g, c):
        i = g.ix(c); return '[' + ', '.join(g.new(g.r.choice([i, f'({i} + {j})'])) for j in range(g.r.choice([1, 2, 2, 3, 4, 5, 6, 8, 9]))) + ']'
    def lst(g, c):
        r = g.r; k = r.randrange(12); i = g.ix(c); q = g.name('q')
        if k < 5: return g.lit(c)
        if k < 7: return f'[{g.new(q)} for {q} in range(1 + {i} % {r.choice([2, 5, 6, 9, 20])})]'
        if k == 7 and not g.strict: return f'if {g.cond(c)} {{ {g.lit(c)} }} else {{ {g.lit(c)} }}'
        if k == 8 and g.calls: return f'mk{g.k}({i})'
        if k == 9 and c['l']: l = r.choice(c['l']); return f'[{g.new(f"({q}.{g.names[0]})") if g.fs[0] == "int" else g.new(i)} for {q} in {l}]'
        if k == 10 and not g.st and c['l']: return r.choice(['sorted(@)', '@[:]', '@.copy()', 'reversed(@)', '[' + g.new(i) + '] + @']).replace('@', r.choice(c['l']))
        return g.lit(c)
    def el(g, c, d=0):
        r = g.r; ls = c['l']; k = r.randrange(20); i = g.ix(c)
        if c['e'] and k < 3: return r.choice(c['e'])
        if not ls: return g.new(i) if not c['e'] else r.choice(c['e'])
        l = r.choice(ls)
        if k < 6: return r.choice([f'{l}[{i} % len({l})]', f'{l}[0]', f'{l}[-1]'])
        if d < 2 and k < 10:
            a, b = g.el(c, d + 1), g.el(c, d + 1)
            return r.choice([f'(if {g.cond(c)} {{ {a} }} else {{ {b} }})', f'(match {i} % 3 {{ 0 => {a}, 1 => {b}, _ => {g.el(c, d + 1)} }})'])
        if g.calls and k < 17:
            m = r.randrange(7)
            if m == 0: return f'pick{g.k}({l}, {i})'
            if m == 1 and d < 2: return f'big{g.k}({g.el(c, d + 1)}, {g.el(c, d + 1)})'
            if m == 2 and d < 2: return f'third{g.k}({g.el(c, d + 1)}, {g.el(c, d + 1)}, {g.el(c, d + 1)}, {i})'
            if m == 3: return f'deep{g.k}({l}, {i}, {r.randrange(4)})'
            if m == 4 and d < 2: return f'(maybe{g.k}({l}, {i}) ?? {g.el(c, d + 1)})'
            if m == 5: return f'scan{g.k}({l}, {i})'
            return f'twice{g.k}({l}, {i})'
        if k == 17 or k == 18:
            q = g.name('q')
            if not g.st and r.random() < .7: return r.choice([f'min({l})', f'max({l})', f'min({l}[0], {l}[-1])'])
            return f'{r.choice(["min", "max"])}({l}, key={q} => {USE[g.fs[0]].format(q + "." + g.names[0])} * 7 % 5)'
        return f'{l}[0]'
    def block(g, c, d, n):
        r = g.r; c = {k: list(v) for k, v in c.items()}; out = []; mine = []
        ind = lambda b: ['    ' + x for x in b]
        for _ in range(n):
            k = r.randrange(26); i = g.ix(c)
            if k < 4 or not c['l']:
                l = g.name('l'); out.append(f'let {l}: [{g.t}] = {g.lst(c)}'); c['l'].append(l); mine.append(l)
            elif k == 4 and g.again and (mine or g.risk): out.append(f'{r.choice(mine or c["l"])} = {g.lst(c)}')
            elif k < 8: p = g.name('p'); out.append(f'let {p} = {g.el(c)}'); c['e'].append(p); g.seen[p] = list(c['l'])
            elif k < 10 and c['e']:
                p = r.choice(c['e'])
                if not g.strict: out.append(f'{p} = {g.el(c)}')
                elif g.seen.get(p): out.append(f'{p} = {g.el({**c, "l": g.seen[p], "e": [p]})}')
            elif k < 13: out.append(f't = (t * 31 + {g.use(g.el(c))}) % 1000003')
            elif k == 13 and c['e']: out.append(f't = (t * 7 + {g.use(r.choice(c["e"]))}) % 1000003')
            elif k == 14 and 'str' in g.fs and c['e']: out.append(f'names.append({r.choice(c["e"])}.{g.names[g.fs.index("str")]})')
            elif k == 15 and g.calls: out.append(f't += work({r.randrange(2, 7)})')
            elif k < 18 and d < 3:
                j = g.name('i'); b = g.block({**c, 'i': c['i'] + [j]}, d + 1, r.randrange(2, 6)); out += [f'for {j} in range({r.choice([2, 3, 4])}) {{'] + ind(b) + ['}']
            elif k == 18 and d < 3:
                q = g.name('q'); l = r.choice(c['l']); b = g.block({**c, 'e': c['e'] + [q], 'x': c['x'] + [l]}, d + 1, r.randrange(1, 4))
                es = [e for e in c['e'] if not g.strict or l in g.seen.get(e, [])]
                if es: b.append(f'if {g.cond(c)} {{ {r.choice(es)} = {q} }}')
                out += [f'for {q} in {l} {{'] + ind(b) + ['}']
            elif k == 19 and d < 3: out += [f'if {g.cond(c)} {{'] + ind(g.block(c, d + 1, r.randrange(1, 4))) + ['} else {'] + ind(g.block(c, d + 1, r.randrange(1, 3))) + ['}']
            elif k == 20 and g.moves and (g.risk or not c['e']) and [l for l in c['l'] if l not in c['x']]:
                l = r.choice([l for l in c['l'] if l not in c['x']]); m = r.randrange(6); j = g.name('i')
                if m == 0: out.append(f'{l}.append({g.new(i)})')
                elif m == 1: out.append(f'if len({l}) < 60 {{ for {j} in range({r.choice([2, 7, 20])}) {{ {l}.append({g.new(j)}) }} }}')
                elif m == 2: out.append(f'if len({l}) > 1 {{ t += {g.use(l + ".pop()")} }}')
                elif m == 3: out.append(f'if len({l}) > 1 {{ t += {g.use(l + ".pop(0)")} }}')
                elif m == 4: out.append(f'{l}.reverse()' if g.st or r.random() < .5 else f'{l}.sort()')
                else: out.append(f'{l}[{i} % len({l})] = {g.new(i)}')
            elif k == 21 and d < 2 and g.tries:
                out += ['try {'] + ind(g.block(c, d + 1, r.randrange(1, 4))) + [f'    if {g.cond(c)} {{ fail(f"e{{t}}") }}'] + ['} catch e {', '    t += len(e)', '}']
            elif k == 22 and not g.strict and len(c['e']) > 1: a, b = r.sample(c['e'], 2); out.append(f'{a}, {b} = {b}, {a}')
            elif k == 23 and d > 0: out.append(f'if t % 97 == 5 {{ return t + {g.use(g.el(c))} }}')
            elif k == 24:
                o = g.name('o'); e = g.el(c); out += [f'let {o}: {g.t}? = none', f'if {g.cond(c)} {{ {o} = {e} }}', f'if {o} != none {{ t += {g.use(o)} }}']
            elif k == 25 and g.st and c['e']:
                j = g.fs.index('int') if 'int' in g.fs else -1
                if j >= 0: out.append(f'{r.choice(c["e"])}.{g.names[j]} += 1')
        for e in [x for x in c['e'] if r.random() < .5][:3]: out.append(f't = (t * 7 + {g.use(e)}) % 1000003')
        if g.tail: out += [f't += len({l})' for l in mine]
        return out
    def text(g):
        k = g.k; t = g.t; o = []
        if g.st: o.append(f'struct T{k} {{ ' + ', '.join(f'{a}: {b}' for a, b in zip(g.names, g.fs)) + ' }')
        o += [f'fn val{k}(p: {t}) -> int {{ return ' + ' + '.join(USE[f].format(f'p.{a}') for a, f in zip(g.names, g.fs)) + ' }',
              f'fn pick{k}(ps: [{t}], i: int) -> {t} {{ return ps[i % len(ps)] }}',
              f'fn big{k}(a: {t}, b: {t}) -> {t} {{', f'    if val{k}(a) >= val{k}(b) {{ return a }}', '    return b', '}',
              f'fn third{k}(a: {t}, b: {t}, c: {t}, i: int) -> {t} {{ return if i % 3 == 0 {{ a }} elif i % 3 == 1 {{ b }} else {{ c }} }}',
              f'fn deep{k}(ps: [{t}], i: int, d: int) -> {t} {{', f'    if d == 0 {{ return ps[i % len(ps)] }}', f'    return deep{k}(ps, i + 1, d - 1)', '}',
              f'fn maybe{k}(ps: [{t}], i: int) -> {t}? {{', '    if i % 3 == 0 { return none }', '    return ps[i % len(ps)]', '}',
              f'fn scan{k}(ps: [{t}], x: int) -> {t} {{', '    let b = ps[0]', f'    for p in ps {{ if val{k}(p) * x % 7 > val{k}(b) * x % 7 {{ b = p }} }}', '    return b', '}',
              f'fn twice{k}(ps: [{t}], i: int) -> {t} {{ return big{k}(pick{k}(ps, i), pick{k}(ps, i + 1)) }}',
              f'fn mk{k}(i: int) -> [{t}] {{ return [{g.new("q")} for q in range(1 + i % 7)] }}']
        bodies = []
        for b in range(3):
            body = g.block({'l': [], 'e': [], 'i': ['n'], 'x': []}, 0, g.r.randrange(5, 12))
            o += [f'fn b{k}_{b}(n: int, names: [str]) -> int {{', '    let t = n'] + ['    ' + x for x in body] + ['    return t % 1000003', '}']; bodies.append(f'b{k}_{b}')
        return o, bodies

def program(r):
    used = set(); out = ['fn work(n: int) -> int { return if n < 2 { n } else { work(n - 1) + work(n - 2) } }']; all_ = []
    for k in range(6):
        o, b = T(r, k, used).text(); out += o + ['']; all_ += b
    out += ['fn main() {', '    let names: [str] = []', '    for n in range(6) {'] + [f'        print("{b}", n, {b}(n, names))' for b in all_] + ['        let h = 0', '        for s in names { h = (h * 31 + len(s) + (if len(s) > 0 { ord(s[0]) } else { 7 })) % 1000003 }', '        print(h, len(names))', '        names.clear()', '    }', '}']
    return '\n'.join(out) + '\n'

def run(exe, env):
    try: q = subprocess.run([exe], capture_output=True, timeout=20, env={**env, 'ZEPTO_MEMORY': '1g'}); return q.returncode, q.stdout, q.stderr
    except subprocess.TimeoutExpired: return 'slow'

if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    zc = os.path.abspath(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 40; seed = sys.argv[3] if len(sys.argv) > 3 else '1'
    tool = [os.path.abspath(os.environ['ZEPTO']), 'build', '--release'] if os.environ.get('RELEASE') else [zc, 'build']
    stress = os.environ.get('STRESS_RT'); keep = os.environ.get('KEEP'); tally = {}; flat = seen = 0
    with tempfile.TemporaryDirectory() as d:
        for n in range(N):
            src = program(random.Random(f'{seed}-{n}')); p = d + '/p.zepto'; open(p, 'w').write(src); ref = None; bad = []
            q = subprocess.run([zc, 'build', p, '-o', d + '/x'], capture_output=True, text=True, env={**os.environ, 'ZEPTO_FLAT': 'say'})
            for l in q.stderr.split('\n'): flat += l.startswith('flat '); seen += l.startswith(('flat ', 'not flat '))
            for m in ['0', '1', 'all', 'check', 'all+'] + (['all*', 'all+*'] if stress else []):  # +: ZEPTO_ESCAPE=check; *: the stress runtime
                env = {**os.environ, 'ZEPTO_FLAT': m.strip('+*'), 'ZEPTO_ESCAPE': 'check' if '+' in m else '', **({'ZEPTO_RT': stress, 'STRESS': '3'} if '*' in m else {})}
                q = subprocess.run(tool + [p, '-o', d + '/x'], capture_output=True, text=True, env=env)
                got = run(d + '/x', env) if q.returncode == 0 else 'not built'
                if ref is None: ref = got
                elif got != ref: bad.append(m + (': ' + (q.stdout + q.stderr)[:200] if got == 'not built' else ''))
                if ref == 'not built' or ref == 'slow': break
            k = 'DIFFERS' if bad else ref if isinstance(ref, str) else 'error' if ref[0] else 'same'; tally[k] = tally.get(k, 0) + 1
            if bad: print(f'program {n} of seed {seed}: {bad}', flush=True)
            if keep and bad: os.makedirs(keep, exist_ok=True); open(f'{keep}/{seed}-{n}.zepto', 'w').write(src)
    print(', '.join(f'{v} {k}' for k, v in sorted(tally.items())) + f'; {flat} of {seen} types side by side')
    sys.exit(1 if tally.get('DIFFERS') or not flat else 0)
