#!/usr/bin/env python3
"""Random programs for compiler/ir/escape.zepto: texts, pieces of texts, big integers, lists and maps that are carried around loops, swapped, kept now and
then, given to functions that keep, return or drop them, returned through several functions, caught after errors.
usage: escrand.py ZC [N] [SEED]      builds N programs (default 60) with the compiler ZC (its runtime: ZEPTO_RT) three times:
without the step (ZEPTO_ESCAPE=0), with it, and checked (ZEPTO_ESCAPE=check); output and exit status must be the same.
KEEP=DIR keeps the programs that differ, STOP=1 stops at the first. Exit status 1 if one differs."""
import os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

LITS = ['""', '"a"', '"xy"', '"héé"', '"0123456789"', '"-17"', '" pad "', '"' + 'k' * 47 + '"', '"' + 'm' * 48 + '"', '"' + 'n' * 49 + '"', '"a,b,,c"', '"two words here"']
BIGS = ['big(0)', 'big(1)', 'big(-1)', 'big(9223372036854775807)', '(big(1) << 64)', '(big(3) << 190)', '(big(-5) << 254)', 'big(10)']

TYPES = dict(s='str', b='big', i='int', l='[str]', m='{str: str}')

class Gen:
    def __init__(g, r): g.r = r; g.fns = []; g.n = 0

    def text(g, d=0):
        r = g.r; v = [x for x in g.v['s']]
        k = r.random()
        if d > 2 or k < .3: return r.choice(v) if v and r.random() < .85 else r.choice(LITS)
        a = lambda: g.text(d + 1)
        k = r.randrange(22)
        if k < 5: return f'({a()} + {a()})'
        if k == 5: return f'({a()} + {a()} + {a()})'
        if k == 6: return f'str({g.int(d + 1)})'
        if k == 7: return f'({a()})[{r.randrange(-3, 3)}:]'
        if k == 8: return f'({a()})[:{r.randrange(-3, 9)}]'
        if k == 9: return f'({a()}).strip()'
        if k == 10: return f'f"{{{r.choice(v) if v else 1}}}|{{{r.choice(g.v["i"])}:>5}}"'
        if k == 11: return f'({a()}).rjust({r.randrange(0, 52)})'
        if k == 12: return f'({a()}).ljust({r.randrange(0, 12)})'
        if k == 13: return f'({a()} * {r.randrange(0, 4)})'
        if k == 14: return f'({a()}).{r.choice(["upper", "lower"])}()'
        if k == 15: return f'({a()}).replace("a", {a()})'
        if k == 16: return f'str({g.big(d + 1)})'
        if k == 17: return f'(if {g.cond(d + 1)} {{ {a()} }} else {{ {a()} }})'
        if k == 18: return f'mapped.get({a()}, {a()})'
        if k == 19: return f'({a()})[::-1]'
        fs = [f for f in g.fns if f[2] == 's']
        return g.call(r.choice(fs), d) if fs else a()

    def big(g, d=0):
        r = g.r; v = g.v['b']
        if d > 2 or r.random() < .35: return r.choice(v) if v and r.random() < .85 else r.choice(BIGS)
        a = lambda: g.big(d + 1)
        k = r.randrange(9)
        if k < 3: return f'({a()} {r.choice("+-")} {a()})'
        if k == 3: return f'cut({a()} * {a()})'
        if k == 4: return f'({a()} // big({r.choice([3, -7, 1000])}))'
        if k == 5: return f'({a()} % big({r.choice([3, -7, 1000003])}))'
        if k == 6: return f'(-{a()})'
        if k == 7: return f'big({g.int(d + 1)})'
        fs = [f for f in g.fns if f[2] == 'b']
        return g.call(r.choice(fs), d) if fs else a()

    def int(g, d=0):
        r = g.r
        if d > 2 or r.random() < .5: return r.choice(g.v['i']) if r.random() < .8 else str(r.randrange(-9, 120))
        return r.choice([lambda: f'len({g.text(d + 1)})', lambda: f'({g.int(d + 1)} % 1000 + {r.randrange(9)})', lambda: f'({g.text(d + 1)}).find({g.text(d + 1)})', lambda: f'int({g.big(d + 1)} % big(97))'])()

    def cond(g, d=0):
        r = g.r
        return r.choice([lambda: f'{g.text(d + 1)} {r.choice(["==", "!=", "<", ">="])} {g.text(d + 1)}', lambda: f'{g.big(d + 1)} {r.choice(["==", "<", ">"])} {g.big(d + 1)}',
                         lambda: f'{g.int(d + 1)} % {r.randrange(2, 5)} == {r.randrange(2)}', lambda: f'{g.text(d + 1)} in seen', lambda: f'{g.text(d + 1)} in {g.text(d + 1)}'])()

    def of(g, t, d=0): return {'s': g.text, 'b': g.big, 'i': g.int, 'l': g.list, 'm': g.map}[t](d)

    def list(g, d=0):
        r = g.r; v = g.v['l']; x = r.choice(v) if v else '[""]'; a = lambda: g.text(d + 1)
        if d > 2 or r.random() < .25: return x
        k = r.randrange(12); fs = [f for f in g.fns if f[2] == 'l']
        if k < 5: return '[' + ', '.join(a() for _ in range(r.choice([1, 2, 3, 7, 8, 9, 12] if k == 0 else [1, 2, 3]))) + ']'
        if k == 5: return f'{x}.copy()'
        if k == 6: return f'{x}[{r.randrange(-2, 3)}:]'
        if k == 7: return f'({x} + {g.list(d + 1)})[:20]'
        if k == 8: return f'sorted({x}{r.choice(["", ", reverse=true", ", key=e => len(e)"])})'
        if k == 9: return f'({a()}).split(",")'
        if k == 10: return f'[e + {a()} for e in {x}[:9]]'
        return g.call(r.choice(fs), d) if fs else x

    def map(g, d=0):
        r = g.r; v = g.v['m']; x = r.choice(v) if v else '{"": ""}'; fs = [f for f in g.fns if f[2] == 'm']
        if d > 2 or r.random() < .25: return x
        k = r.randrange(7)
        if k < 4: return '{' + ', '.join(f'{g.text(d + 1)}: {g.text(d + 1)}' for _ in range(r.choice([1, 2, 3, 4, 5, 9]))) + '}'
        if k == 4: return f'{x}.copy()'
        if k == 5: return f'{{e: {g.text(d + 1)} for e in {g.list(d + 1)}[:9]}}'
        return g.call(r.choice(fs), d) if fs else x

    def held(g, depth):
        """What is done with a list or a map: they change, and two names can mean the same one."""
        r = g.r; t = r.choice('lm'); k = r.randrange(24)
        if k < 5 or not g.v[t]:
            e = r.choice(['[]', g.list()] if t == 'l' else ['{}', g.map()]); x = g.new(t); g.v[t].append(x)
            return [f'let {x}: {dict(l="[str]", m="{str: str}")[t]} = {e}']
        x = r.choice(g.v[t]); less = [f'if len({x}) > 40 {{ {x}.clear() }}']
        if k == 5: return [f'{x} = {g.of(t)}']
        if k == 6: y = r.choice(g.v[t]); return [f'{x}, {y} = {y}, {x}']
        if k == 7: return [f'{dict(l="lists", m="maps")[t]}.append({x})']
        if k == 8: return [f'if {g.cond()} {{ {dict(l="lists", m="maps")[t]}.append({x}) }}']
        if k == 9: return [f'shelf.{dict(l="items", m="table")[t]} = {x}']
        if k == 10: f = g.new('g'); return [f'let {f} = () => ' + (f'{x}.append({g.text(1)})' if t == 'l' else f'{x}.pop({g.text(1)}, "")')] + [f'{f}()'] * r.randrange(3) + less
        if k == 11: return [f'show(str({x}))']
        if k == 12: return [f'if {x} == {r.choice(g.v[t])} {{ show("equal") }}']
        if k == 13 and depth < 3:
            save = {k: list(v) for k, v in g.v.items()}; i = g.new('i'); g.v['s'].append(i); g.fixed.add(i)
            out = [f'for {i} in {x} {{' if t == 'l' else f'for {i}, {i}v in {x}.items() {{', f'    if len({x}) > 60 {{ break }}'] + g.block(depth + 1, True) + ['}']; g.v = save
            return out
        if t == 'l': return [[f'{x}.append({g.text()})'], [f'{x}.append({g.text()})', f'{x}.append({g.text()})'], [f'{x}[0] = {g.text()}'], [f'{x}.insert({r.randrange(-2, 4)}, {g.text()})'],
                             [f'{x}.extend({g.list()})'], [f'if len({x}) > 0 {{ show({x}.pop({r.choice(["", "0"])})) }}'], [f'{x}.reverse()'], [f'{x}.sort()'],
                             [f'show(",".join({x}))'], [f'for _ in range(12) {{ {x}.append({g.text()}) }}']][k - 14] + less
        return [[f'{x}[{g.text()}] = {g.text()}'], [f'for e in {g.list()}[:12] {{ {x}[e] = {g.text()} }}'], [f'{x}[{g.text()}] = {g.text()}'], [f'show({x}.get({g.text()}, {g.text()}))'], [f'show({x}.pop({g.text()}, "none"))'],
                [f'{x}.update({g.map()})'], [f'if {g.text()} in {x} {{ show("in") }}'], [f'show(",".join(sorted({x}.keys())))'], [f'show(",".join({x}.values()))'], [f'for i in range(14) {{ {x}[str(i)] = {g.text()} }}']][k - 14] + less

    def call(g, f, d): return f'{f[0]}({", ".join([("deep - 1" if g.inside else "3")] + [g.of(t, d + 1) for t in f[1]])})'

    def new(g, t): g.n += 1; return f'{t}{g.n}'

    def block(g, depth, loop):
        r = g.r; out = []; save = {k: list(v) for k, v in g.v.items()}
        for _ in range(r.randrange(2, 7 if depth < 2 else 4)): out += g.stmt(depth, loop)
        g.v = save
        return ['    ' + x for x in out]

    def stmt(g, depth, loop):
        r = g.r; k = r.randrange(27); t = r.choice('ssb')
        if r.random() < g.holds: return g.held(depth)
        if r.random() < g.splits: return g.parts(depth, loop)
        if k < 4 or not g.v[t]:
            e = g.of(t); x = g.new(t); g.v[t].append(x); return [f'let {x} = {e}']
        x = r.choice(g.v[t])
        if x in g.fixed: x = None
        short = [f'if len({x}) > 2000 {{ {x} = {x}[:50] }}'] if x and t == 's' else []  # else some grow without end
        if k < 9 and x: return [f'{x} = {g.of(t)}'] + short
        if k == 9 and x: return [f'{x} += {g.of(t)}'] + short if t == 's' else [f'{x} = cut({x} * {g.of(t)})']
        if k == 10:
            v = [y for y in g.v[t] if y not in g.fixed]
            if len(v) > 1:
                a, b = r.sample(v, 2); return [f'{a}, {b} = {b}, {g.of(t)}'] + [y.replace(x, b) for y in short]
        if k in (11, 12): return [f'kept.append({g.text()})']
        if k == 13: return [f'nums.append({g.big()})']
        if k == 14: return [f'mapped[{g.text()}] = {g.text()}']
        if k == 15: return [f'seen.add({g.text()})']
        if k == 16: return [f'last = {g.text()}'] if r.random() < .5 else [f'box.name = {g.text()}', f'box.sum = {g.big()}']
        if k == 17: return [f'if {g.cond()} {{ {r.choice([f"kept.append({g.text()})", f"total = cut(total + {g.big()})", f"pairs.append(({g.text()}, {g.big()}))"])} }}']
        if k in (18, 19) and depth < 3:
            out = [f'if {g.cond()} {{'] + g.block(depth + 1, loop)
            return out + (['} else {'] + g.block(depth + 1, loop) if r.random() < .5 else []) + ['}']
        if k in (20, 21, 22) and depth < 3:
            save = {k: list(v) for k, v in g.v.items()}; i = g.new('i')
            w = r.randrange(5)
            if w == 0: head = f'for {i} in range({r.randrange(2, 9)}) {{'; g.v['i'].append(i)
            elif w == 1: head = f'for {i} in ({g.text()}).split({r.choice(["", chr(34) + "," + chr(34)])}) {{'; g.v['s'].append(i); g.fixed.add(i)
            elif w == 2: head = f'for {i} in ({g.text()} + "\\n" + {g.text()}).splitlines() {{'; g.v['s'].append(i); g.fixed.add(i)
            elif w == 3: head = f'for {i} in list({g.text()})[:5] {{'; g.v['s'].append(i); g.fixed.add(i)
            extra = []
            if w == 4 and g.v['s']:  # the text changes while the loop goes over its characters
                x = r.choice(g.v['s']); head = f'for {i} in {x} {{'; g.v['s'].append(i); g.fixed.add(i)
                if x not in g.fixed: extra = [f'    {x} = {x}[:20] + {g.text(1)}[:20]']
                extra.append(f'    if len({x}) > 60 {{ break }}')
            elif w == 4: head = 'while false {'
            out = [head] + extra + g.block(depth + 1, True) + ['}']; g.v = save
            return out
        if k == 23 and loop: return [f'if {g.cond()} {{ {r.choice(["break", "continue"])} }}']
        if k in (24, 25) and g.ret: return [f'if {g.cond()} {{ return {r.choice(g.v[g.ret]) if g.v[g.ret] and r.random() < .7 else g.of(g.ret)} }}']
        if k == 25 and depth < 2 and g.tries: 
            # What is changed before the error is read after it.
            g.n += 1; e = f'e{g.n}'; v = [(y, u) for u in 'sb' for y in g.v[u] if y not in g.fixed]; some = r.sample(v, min(len(v), 3))
            change = lambda: [f'    {y} = {g.of(u, 1)}' for y, u in r.sample(some, len(some))]
            return ['try {'] + change() + g.block(depth + 1, loop) + change() + [f'    show({g.text()} + {g.text()})', f'    if {g.cond()} {{ fail({g.text()}) }}', f'}} catch {e} {{', f'    show({e})'] + [f'    show({y if u == "s" else f"str({y})"})' for y, u in some] + ['}']
        fs = [f for f in g.fns if f[2] == t and t in f[1]]
        if k == 26 and x and fs:  # what goes in comes out again
            f = r.choice(fs); at = f[1].index(t); call = f'{f[0]}({", ".join(["deep - 1" if g.inside else "3"] + [x if j == at else g.of(u, 1) for j, u in enumerate(f[1])])})'
            i = g.new('i'); return [f'for {i} in range({r.randrange(2, 5)}) {{', f'    {x} = {call}'] + ['    ' + y for y in short] + ['}', f'show({x if t == "s" else f"str({x})"})']
        return [f'show({g.text()})']

    def parts(g, depth, loop):
        """The pieces of a split: read, kept, given back, written over, carried around loops. The list has one piece at least."""
        r = g.r; ps = g.v.setdefault('p', []); cut = lambda: f'({g.text(1)}).split({r.choice([chr(34) + s + chr(34) for s in (",", ",", "a", "wo", "k")])}{r.choice(["", "", "", ", 1", ", 9"])})'
        if not ps or r.random() < .35:
            x = g.new('p'); out = [f'let {x} = {cut()}']; ps.append(x); at = [f'{x}[0]', f'{x}[-1]', f'{x}[len({x}) // 2]']; g.v['s'] += at; g.fixed.update(at); return out
        x = r.choice(ps); k = r.randrange(17); y = r.choice(ps); one = f'{x}[{r.choice(["0", "-1", f"len({x}) // 2"])}]'
        if k < 3: return [f'{x} = {cut()}']
        if k == 3: return [f'kept.append({one})']
        if k == 4: return [f'mapped[{one}] = {g.text()}']
        if k == 5: return [f'{one} = {g.text()}']
        if k == 6: return [f'show("/".join({x}))'] if r.random() < .5 else [f'kept.append("+".join({x}))']
        if k == 7: return [f'{x}[0], {x}[-1] = {x}[-1], {x}[0]']
        if k == 8: return [f'show(f"{{len({x})}} {{{g.text(1)} in {x}}} {{{x}.count({one})}} {{{x}}}")']
        if k == 9: return [f'lists.append({r.choice([x, x + "[1:]", f"sorted({x})", x + ".copy()"])})']
        if k == 10: return [f'last = {r.choice(["min", "max"])}({x})']
        if k == 11: return [f'if len({x}) < 60 {{ {x}.append({g.text()}) }}'] if r.random() < .5 else [f'if len({x}) > 1 {{ show({x}.pop()) }}']
        if k == 12 and x != y: return [f'{x} = {y}'] if r.random() < .5 else [f'{x}, {y} = {y}, {cut()}']
        if k == 13 and depth < 3: i = g.new('i'); return [f'for {i} in {x} {{', f'    show({i} + {g.text()})'] + ([f'    kept.append({i})'] if r.random() < .3 else []) + ['}']
        if k > 13 and depth < 3:  # once more in every round, with something of the round before
            i = g.new('i'); return [f'for {i} in range({r.randrange(2, 9)}) {{', f'    let old{i} = {one}', f'    {x} = {cut()}'] + g.block(depth + 1, True) + [f'    show(old{i} + {x}[0])', '}']
        return [f'show({one})']

    def carried(g, t, x):
        r = g.r; g.v[t].append(x); i = g.new('i'); g.v['i'].append(i); one = f'{x} = {x} + {g.of(t, 1)}' if t == 's' else f'{x} = cut({x} * big(10) + {g.big(1)})'
        out = [f'    for {i} in range({r.randrange(1, 12)}) {{'] + ['    ' + y for y in ['    ' + one] + (g.block(1, True) if r.random() < .5 else [])]
        if t == 's': out += [f'        if len({x}) > 2000 {{ {x} = {x}[:50] }}']
        if r.random() < .4: out += [f'        if {g.cond()} {{ return {x} }}']
        if r.random() < .4: out += [f'        if {g.cond()} {{ {"kept" if t == "s" else "nums"}.append({x}) }}']
        g.v[t].remove(x); g.v['i'].remove(i)
        return out + ['    }']

    def program(g):
        r = g.r; g.holds = r.choice([0, .3, .6]); g.splits = r.choice([0, .25, .5]); out = ['struct Shelf { items: [str], table: {str: str} }', 'let shelf = Shelf([], {})', 'let lists: [[str]] = []', 'let maps: [{str: str}] = []', 'struct Box { name: str, sum: big }', 'let box = Box("", big(0))', 'let kept: [str] = []', 'let nums: [big] = []', 'let mapped: {str: str} = {}', 'let seen: {str} = set()',
                        'let pairs: [(str, big)] = []', 'let last = ""', 'let total = big(0)', 'let shown = 0', 'let steps = 0', '',
                        'fn cut(b: big) -> big {', '    if b > (big(1) << 300) or b < (big(-1) << 300) { return b % (big(1) << 130) }', '    return b', '}', '',
                        'fn show(s: str) {', '    shown += 1', '    if shown < 200 { print(s[:200]) }', '}', '']
        for k in range(r.randrange(3, 8)):
            ps = [r.choice('ssbi' if not g.holds else 'ssbillmm') for _ in range(r.randrange(1, 4))]; ret = r.choice('ssb' if not g.holds else 'ssblm'); name = f'f{k}'
            g.v = {'s': [], 'b': [], 'l': [], 'm': [], 'i': ['deep']}; g.fixed = set(); g.ret = ret; g.inside = True; g.tries = r.random() < .25; names = []
            for t in ps: x = g.new(t); g.v[t].append(x); names.append(f'{x}: {TYPES[t]}')
            zero = {'s': '"."', 'b': 'big(7)', 'l': '["z"]', 'm': '{"z": "."}'}[ret]
            if r.random() < .25: g.fns.append((name, ps, ret))  # can call itself
            body = g.block(0, False)
            tail = [f'    show({y})' if t == 's' else f'    show(str({y}))' if t in 'lm' else f'    if {y} < big(0) {{ show("negative") }}' for y, t in zip([n.split(':')[0] for n in names], ps) if t != 'i' and r.random() < .5]
            if r.random() < .6 and ret in 'sb': body = [f'    let res = {g.of(ret)}'] + g.carried(ret, 'res') + body + g.carried(ret, 'res') + tail
            g.v = {k2: [x for x in v if any(n.startswith(x + ':') for n in names) or x == 'deep'] for k2, v in g.v.items()}
            out += [f'fn {name}({", ".join(["deep: int"] + names)}) -> {TYPES[ret]} {{', '    steps += 1', f'    if deep <= 0 or steps > 2000 {{ return {zero} }}'] + body + [f'    return {"res" if body[0].startswith("    let res") else g.of(ret)}', '}', '']
            if (name, ps, ret) not in g.fns: g.fns.append((name, ps, ret))
        out += ['fn main() {']
        for part in range(3):
            g.v = {'s': [], 'b': [], 'l': [], 'm': [], 'i': ['shown']}; g.fixed = set(); g.ret = None; g.inside = False; g.tries = False
            out[-1:] = [f'fn part{part}() {{'] + g.block(0, False) + g.block(0, False) + [f'    show({g.call(f, 0)})' if f[2] == 's' else f'    show(str({g.call(f, 0)}))' for f in g.fns] + ['}', '', 'fn main() {']
        out += [f'    try {{ part{part}() }} catch e {{ show(e) }}' for part in range(3)] + [
                '    print(len(kept), len(nums), len(seen), last[:300], box.name[:300], box.sum % big(1000003), total % big(1000003))',
                '    print(len(lists), len(maps), shelf.items[:50], len(shelf.table))', '    for l in lists[:200] { print(str(l)[:300]) }', '    for m in maps[:200] { print(str(m)[:300]) }',
                '    for k in kept[:300] { print(k[:300]) }', '    for n in nums[:300] { print(n % big(1000000007)) }', '    for k, v in list(mapped.items())[:100] { print(k[:300], v[:300]) }',
                '    for p in pairs[:100] { print(p.0[:300], p.1 % big(1000000007)) }', '    for k in sorted(list(seen))[:100] { print(k[:300]) }', '}']
        return '\n'.join(out) + '\n'

def one(j):
    n, seed, zc, dir = j; src = Gen(random.Random(f'{seed}-{n}')).program(); p = f'{dir}/p{n}.zepto'; open(p, 'w').write(src); got = []
    for mode in ('0', '1', 'check'):
        exe = f'{dir}/p{n}.{mode}'; env = {**os.environ, 'ZEPTO_ESCAPE': mode}
        q = subprocess.run([zc, 'build', p, '-o', exe], capture_output=True, text=True, env=env)
        if q.returncode:
            if mode == '0': return n, 'refused', src, q.stdout + q.stderr
            return n, 'DIFFERS: not built with ' + mode, src, q.stdout + q.stderr
        try: q = subprocess.run([exe], capture_output=True, timeout=6); got.append((q.returncode, q.stdout, q.stderr))
        except subprocess.TimeoutExpired: got.append('slow')
        os.remove(exe)
        if got[-1] == 'slow': return n, 'slow', src, ''
    os.remove(p)
    bad = [m for m, x in zip(('1', 'check'), got[1:]) if x != got[0]]
    return n, 'DIFFERS: ' + ' '.join(bad) if bad else 'same', src, ''

def wide(zc, dir):
    """A function with 700 values that are all needed at once: compiling it must not take much longer than without places."""
    n = 700; p = f'{dir}/wide.zepto'; took = {}; got = {}
    lines = [f'    let x{i} = str(k + {i}) + "a"\n    let y{i} = big(k + {i}) * big({i})' for i in range(n)] + ['    let r = 0'] + [f'    r += len(x{i}) + int(y{i} % big(7))' for i in range(n)]
    open(p, 'w').write('fn f(k: int) -> int {\n' + '\n'.join(lines) + '\n    return r\n}\nfn main() { print(f(len(args()))) }\n')
    for mode in ('0', '1'):
        t = os.times(); subprocess.run([zc, 'build', p, '-o', p + mode], env={**os.environ, 'ZEPTO_ESCAPE': mode}, check=True); u = os.times()
        took[mode] = u.children_user - t.children_user; got[mode] = subprocess.run([p + mode], capture_output=True).stdout
    return got['0'] == got['1'] and got['0'] != b'' and took['1'] < 4 * took['0'] + 0.5, f'a wide function: {took["0"]:.2f} s without places, {took["1"]:.2f} s with them'

if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    zc = os.path.abspath(sys.argv[1]); count = int(sys.argv[2]) if len(sys.argv) > 2 else 60; seed = sys.argv[3] if len(sys.argv) > 3 else '1'
    tally = {}; keep = os.environ.get('KEEP'); first = {}
    with tempfile.TemporaryDirectory() as dir:
        ok, says = wide(zc, dir); print(says if ok else 'FAILED: ' + says)
    with tempfile.TemporaryDirectory() as dir, ThreadPoolExecutor(int(os.environ.get('JOBS', '3'))) as ex:
        for n, what, src, err in ex.map(one, [(n, seed, zc, dir) for n in range(count)]):
            k = what.split(':')[0]; tally[k] = tally.get(k, 0) + 1
            if k == 'DIFFERS': print(f'program {n} of seed {seed}: {what} {err[-300:]}', flush=True)
            if k == 'DIFFERS' and os.environ.get('STOP'): ex.shutdown(cancel_futures=True); break
            if keep and k != 'same': os.makedirs(keep, exist_ok=True); open(f'{keep}/{k.lower()}-{seed}-{n}.zepto', 'w').write(src); open(f'{keep}/{k.lower()}-{seed}-{n}.txt', 'w').write(err)
    print(', '.join(f'{v} {k}' for k, v in sorted(tally.items())))
    sys.exit(1 if not ok or tally.get('DIFFERS') or not tally.get('same') else 0)
