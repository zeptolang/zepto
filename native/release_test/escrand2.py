#!/usr/bin/env python3
"""Random programs for compiler/ir/escape.zepto with what escrand.py does not have: lists, maps and sets of many types, optionals, tuples, structs,
enums, closures, nested functions, sorts with keys, zip, heaps. Written by a reviewer who had not seen escrand.py.
usage: escrand2.py ZC [N=40] [SEED=1]    escrand2.py ZC I print SEED prints one. ZEPTO_RT: the runtime; STRESS_RT=RT.elf (stress.py): also with it.
JOBS=2, KEEP=DIR. Exit status 1 if a program differs."""
import os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
R = None
TY = dict(I='int', S='str', B='bool', F='float', LI='[int]', LS='[str]', LB='[bool]', LF='[float]', LT='[(int, str)]', LL='[[int]]', OL='[int]?', MI='{int: int}', MS='{str: int}',
          ML='{str: [int]}', MM='{int: {str: int}}', SI='{int}', SS='{str}', ST='{(int, int)}', MT='{(int, str): str}', MB='{bool: float}', TU='([int], {str: int})', RE='Rec', EN='En', OM='{str: int}?', LM='[{str: int}]', LO='[[int]?]', PS='(str, [int])', LP='[(str, [int])]')
CONT = [t for t in TY if t not in 'ISBF']
ELEM = dict(LI='I', LS='S', LB='B', LF='F', LL='LI', LM='MS', LO='OL')
KV = dict(MI=('I', 'I'), MS=('S', 'I'), ML=('S', 'LI'), MM=('I', 'MS'))
class G:
    def __init__(g, seed): g.r = random.Random(seed); g.n = 0; g.fns = []; g.v = {}; g.lock = set(); g.lam = 0
    def new(g, t): g.n += 1; return f'{t.lower()}{g.n}'
    def vars(g, t): return g.v.get(t, [])
    def pick(g, t): v = g.vars(t); return g.r.choice(v) if v else None
    # ---- expressions
    def I(g, d=0):
        r = g.r; v = g.pick('I')
        if d > 2 or r.random() < .4: return v if v and r.random() < .7 else str(r.randrange(-3, 14))
        k = r.randrange(16)
        if k == 0: return f'({g.I(d+1)} % 7 + {r.randrange(5)})'
        if k == 1: return f'({g.I(d+1)} % 1000 * 3 - 1)'
        if k == 2: return f'len({g.e(r.choice(["LI","LS","LB","LL","MI","MS","SI","SS","ST","ML","LT","MM"]), d+1)})'
        if k == 3: x = g.e('LI', d+1); return f'suml({x})'
        if k == 4: return f'{g.e("LI", d+1)}.count({g.I(d+1)})'
        if k == 5: return f'{g.e("MI", d+1)}.get({g.I(d+1)}, {g.I(d+1)})'
        if k == 6: return f'{g.e("MS", d+1)}.get({g.S(d+1)}, {g.I(d+1)})'
        if k == 7: return f'(if {g.B(d+1)} {{ ({g.I(d+1)}) }} else {{ ({g.I(d+1)}) }})'
        if k == 8: return f'first({g.e("LI", d+1)})'
        if k == 9: return f'sum([{g.cv("e", "I", d)} for e in {g.e("LI", d+1)}[:6]])'
        if k == 10: return f'len({g.S(d+1)})'
        if k == 11: return f'(max({g.e("LI", d+1)} + [1]) % 1000)'
        if k == 12: x = g.new('q'); return f'(match {g.e("EN", d+1)} {{ One({x}) => len({x}), Two({x}m, {x}k) => len({x}m) + {x}k % 50, Nil => {g.I(d+1)} }})'
        if k == 13: return f'min({g.e("LI", d+1)} + [{g.I(d+1)}], key=e => (e * 7) % 11)'
        if k == 14: return f'len({g.e("TU", d+1)}.0)'
        return f'olen({g.e("OL", d+1)})'
    def cv(g, name, t, d):
        s = g.v.get(t, []); g.v[t] = s + [name] * 3; g.lock.add(name); x = g.e(t, d + 2); g.v[t] = s; return x
    def S(g, d=0):
        r = g.r; v = g.pick('S')
        if d > 2 or r.random() < .4: return v if v and r.random() < .7 else r.choice(['"a"', '"b"', '"cc"', '""', '"a longer text of 32 bytes, or so"', '"seven77"', '"eight888"'])
        k = r.randrange(9)
        if k == 0: return f'str({g.I(d+1)})'
        if k == 1: return f'f"k{{{g.I(9)}}}"'
        if k == 2: return f'({g.S(d+1)} + {g.S(d+1)})[:40]'
        if k == 3: return f'"-".join({g.e("LS", d+1)}[:5])[:60]'
        if k == 4: return f'str({g.e(r.choice(["LI","LS","MI","SI","ST","LT","TU","LB","OL","EN","LL","ML"]), d+1)})[:50]'
        if k == 5: return f'firsts({g.e("LS", d+1)})'
        if k == 6: return f'{g.e("MT", d+1)}.get(({g.I(d+1)}, {g.S(d+1)}), {g.S(d+1)})'
        if k == 7: return f'min({g.e("LS", d+1)} + ["m"])[:40]'
        return f'"x".join([str(e) for e in {g.e("LI", d+1)}[:4]])'
    def B(g, d=0):
        r = g.r; k = r.randrange(9)
        if d > 2 or k == 0: return f'{g.I(9)} % {r.randrange(2,4)} == {r.randrange(2)}'
        if k == 1: return f'{g.I(d+1)} in {g.e(r.choice(["LI","SI","MI"]), d+1)}'
        if k == 2: return f'{g.S(d+1)} in {g.e(r.choice(["LS","SS","MS"]), d+1)}'
        if k == 3: return f'{g.I(d+1)} < {g.I(d+1)}'
        if k == 4: t = r.choice(['LI', 'LS', 'MS', 'SI', 'LT', 'ML', 'ST', 'LB']); return f'{g.e(t, d+1)} == {g.e(t, d+1)}'
        if k == 5: return f'({g.I(d+1)}, {g.I(d+1)}) in {g.e("ST", d+1)}'
        if k == 6: return f'any({g.e("LB", d+1)})'
        if k == 7: return f'{g.e("OL", d+1)} != none'
        return f'len({g.e(r.choice(CONTL), d+1)}) > {r.randrange(6)}'
    def F(g, d=0):
        r = g.r
        return r.choice([lambda: f'float({g.I(d+1)})', lambda: str(r.choice([0.5, 1.25, -3.0, 2.0])), lambda: f'sum({g.e("LF", d+1)})'])()
    def e(g, t, d=0):
        if t in 'ISBF': return getattr(g, t)(d)
        r = g.r; v = g.pick(t); k = r.random()
        if v and (d > 2 or k < .45): return v
        if d > 3: return v or g.zero(t)
        if k < .55: # aliases in disguise
            a = lambda: (lambda x: f'({x})' if x.startswith('{') else x)(g.e(t, d + 1))
            j = r.randrange(7); T = TY[t]
            if j == 0: return f'(if {g.B(d+1)} {{ {a()} }} else {{ {a()} }})'
            if j == 1: return f'same{t}({a()})'
            if j == 2: return f'pick{t}({g.I(d+1)}, {a()}, {a()})'
            if j == 3: return f'(match {g.I(d+1)} % 3 {{ 0 => {a()}, 1 | 2 => {a()}, _ => {a()} }})'
            if j == 4 and t not in ('OL', 'OM', 'EN'): return f'(opt{t}({g.I(d+1)}, {a()}) ?? {a()})'
            if j == 5: return f'({a()}, {g.I(d+1)}).0'
            fs = [f for f in g.fns if f[2] == t]
            return g.callf(r.choice(fs), d) if fs else a()
        if k < .66:
            fs = [f for f in g.fns if f[2] == t]
            if fs: return g.callf(r.choice(fs), d)
        return g.lit(t, d)
    def callf(g, f, d):
        return f'{f[0]}({", ".join([("deep - 1" if g.inside else "3")] + [g.e(t, d + 1) for t in f[1]])})'
    def many(g, f, most=(0, 1, 2, 3, 3, 4, 5, 7, 8, 9)):
        return ', '.join(f() for _ in range(g.r.choice(most)))
    def lit(g, t, d=0):
        r = g.r; a = lambda x: g.e(x, d + 1); k = r.randrange(10); D = d + 1
        ty = lambda s, x: s if s != '[]' and s != '{}' else (f'empty{x}()')
        if t in ELEM and k < 3 or d > 3 and t in ELEM: return ty('[' + g.many(lambda: a(ELEM[t]) if d < 3 else g.lit(ELEM[t], d+1) if ELEM[t] not in 'ISBF' else a(ELEM[t])) + ']', t) if t != 'LO' else f'mklo({a("OL")}, {a("OL")}, {g.I(D)})'
        if t in ('LI', 'LS', 'LL', 'LB', 'LF', 'LT', 'LM') and k < 7 and d < 3:
            x = a(t)
            j = r.randrange(6)
            if j == 0: return f'{x}.copy()'
            if j == 1: return f'{x}[{r.randrange(-3, 3)}:]'
            if j == 2: return f'{x}[:{r.randrange(-2, 10)}]'
            if j == 3: return f'({x} + {a(t)})[:18]'
            if j == 4 and t in ('LI', 'LS', 'LB', 'LF'): return f'({x}[:3] * {r.randrange(0, 5)})'
            return f'list(reversed({x}))' if r.random() < .5 else f'{x}[::-1]'
        if t == 'LI':
            j = r.randrange(9)
            if j == 0: return f'sorted({a("LI")})'
            if j == 1: return f'sorted({a("LI")}, key=e => (e * 5) % 7)'
            if j == 2: return f'list({a("SI")})'
            if j == 3: return f'{a("MI")}.keys()'
            if j == 4: return f'{a("MI")}.values()'
            if j == 5: return f'[{g.cv("e", "I", d)} for e in {a("LI")}[:9] if e % 3 != {r.randrange(3)}]'
            if j == 6: return f'[p.0 + len(p.1) for p in {a("LT")}[:9]]'
            if j == 7: return f'[a1 + b1 for a1, b1 in zip({a("LI")}, {a("LI")})]'
            return f'[i1 * 2 + x1 % 100 for i1, x1 in enumerate({a("LI")})][:12]'
        if t == 'LS':
            j = r.randrange(5)
            if j == 0: return f'sorted({a("LS")})'
            if j == 1: return f'{a("S")}.split("-")[:9]'
            if j == 2: return f'{a("MS")}.keys()'
            if j == 3: return f'[str(e) for e in {a("LI")}[:9]]'
            return f'list({a("SS")})'
        if t == 'LL':
            return r.choice([lambda: f'[[e, e + 1] for e in {a("LI")}[:9]]', lambda: f'{a("ML")}.values()', lambda: f'[{a("LI")}, {a("LI")}]', lambda: f'sorted({a("LL")})', lambda: f'[{a("LI")} for e in range({r.randrange(6)})]'])()
        if t == 'LB': return f'[e % 2 == 0 for e in {a("LI")}]'
        if t == 'LF': return f'[float(e) for e in {a("LI")}]'
        if t == 'LT': return r.choice([lambda: f'[{g.many(lambda: f"({g.I(D)}, {g.S(D)})", (1, 2, 5, 8, 9))}]', lambda: f'list(enumerate({a("LS")}))', lambda: f'[(v1, k1) for k1, v1 in {a("MS")}.items()]', lambda: f'zip({a("LI")}, {a("LS")})', lambda: f'sorted({a("LT")}, key=p => p.1)'])()
        if t == 'LM': return f'[{a("MS")}, {a("MS")}]'
        if t == 'LO': return f'mklo({a("OL")}, {a("OL")}, {g.I(D)})'
        if t == 'LP': return r.choice([lambda: f'{a("ML")}.items()', lambda: f'[{a("PS")}, {a("PS")}]'])()
        if t == 'PS': return f'({a("S")}, {a("LI")})'
        if t == 'OL': return r.choice([lambda: f'optLI({g.I(D)}, {a("LI")})', lambda: f'{a("ML")}.get({g.S(D)})', lambda: f'{a("RE")}.o'])()
        if t == 'OM': return r.choice([lambda: f'optMS({g.I(D)}, {a("MS")})', lambda: f'{a("MM")}.get({g.I(D)})'])()
        if t in KV:
            K, V = KV[t]
            if k < 5: return ty('{' + g.many(lambda: f'{g.e(K, D)}: {g.e(V, D)}') + '}', t)
            if k < 7: return f'{a(t)}.copy()'
            if t == 'MI': return f'{{e: {g.cv("e", "I", d)} for e in {a("LI")}[:12]}}'
            if t == 'MS': return f'{{str(e): e for e in {a("LI")}[:12]}}'
            if t == 'ML': return f'{{str(e)[:1]: {a("LI")} for e in {a("LI")}[:12]}}'
            return f'{{e: {a("MS")} for e in {a("LI")}[:6]}}'
        if t in ('SI', 'SS', 'ST'):
            K = dict(SI='I', SS='S', ST=None)[t]; j = r.randrange(6)
            if j == 0: return f'({a(t)} {r.choice("|&-^")} {a(t)})'
            if j == 1: return f'{a(t)}.copy()'
            if j == 2 and K: return f'set({a("LI" if t == "SI" else "LS")}[:12])'
            if j == 3 and t == 'ST': return f'{{(e, e % 3) for e in {a("LI")}[:12]}}'
            if j == 3 and t == 'SI': return f'{{e % 9 for e in {a("LI")}[:12]}}'
            return '{' + g.many((lambda: g.e(K, D)) if K else (lambda: f'({g.I(D)}, {g.I(D)})'), (1, 2, 4, 5, 8, 9)) + '}'
        if t == 'MT': return '{' + g.many(lambda: f'({g.I(D)}, {g.S(D)}): {g.S(D)}', (1, 2, 4, 5, 8, 9)) + '}'
        if t == 'MB': return '{' + g.many(lambda: f'{g.B(D)}: {g.F(D)}', (1, 2)) + '}'
        if t == 'TU': return f'({a("LI")}, {a("MS")})'
        if t == 'RE': return f'Rec({a("LI")}, {a("MS")}, {a("OL")})'
        if t == 'EN': return r.choice(['Nil', f'One({a("LI")})', f'Two({a("MS")}, {g.I(D)})'])
        raise Exception(t)
    # ---- statements
    def show(g, x): return f'show(str({x}))'
    def blk(g, depth, loop, lo=1, hi=5):
        save = {k: list(v) for k, v in g.v.items()}; out = []
        for _ in range(g.r.randrange(lo, hi)): out += g.st(depth, loop)
        g.v = save; return ['    ' + x for x in out]
    def st(g, depth, loop):
        r = g.r; k = r.randrange(40); t = r.choice(g.focus) if r.random() < .8 else r.choice(CONT); x = g.pick(t)
        if x is None or k < 6:
            e = g.e(t); x = g.new(t); g.v.setdefault(t, []).append(x)
            if t in ELEM and t != 'LO' and r.random() < .3: e = '[]'
            if t in KV and r.random() < .3: e = '{}'
            return [f'let {x}: {TY[t]} = {e}']
        if k < 10: return [f'{x} = {g.e(t)}'] if x not in g.lock else [g.show(x)]
        if k == 10:
            v = [y for y in g.vars(t) if y not in g.lock]
            if len(v) > 1: a, b = r.sample(v, 2); return [f'{a}, {b} = {b}, {a}' if r.random() < .6 else f'{a}, {b} = {b}, {g.e(t)}']
        if k == 11: return [f'keep{t}({x})' if r.random() < .5 else f'if {g.B()} {{ all{t}.append({x}) }}']
        if k == 12: return [f'rare{t}({x}, {g.I()})']
        if k == 13: return [g.show(x)]
        if k == 14 and depth < 3: return [f'if {g.B()} {{'] + g.blk(depth + 1, loop) + (['} else {'] + g.blk(depth + 1, loop) if r.random() < .6 else []) + ['}']
        if k in (15, 16, 17) and depth < 3:
            save = {k: list(v) for k, v in g.v.items()}; i = g.new('i'); g.lock.add(i); src = r.choice(['range', 'LI', 'LS', 'LL', 'MI', 'MS', 'ML', 'SI', 'LT', 'LP', 'while', 'enum', 'zip'])
            pre = []; extra = []
            if src == 'range': h = f'for {i} in range({r.randrange(1, 7)}) {{'; g.v.setdefault('I', []).append(i)
            elif src == 'while': pre = [f'let {i} = 0']; h = f'while {i} < {r.randrange(1, 7)} {{'; extra = [f'    {i} += 1']; g.v.setdefault('I', []).append(i)
            elif src in ('LI', 'LS', 'LL', 'SI', 'MI'):
                s = g.e(src, 1); h = f'for {i} in {s} {{'; et = dict(LI='I', LS='S', LL='LI', SI='I', MI='I')[src]; g.v.setdefault(et, []).append(i); extra = [f'    if tick() {{ break }}']
            elif src == 'enum': h = f'for {i}, {i}v in enumerate({g.e("LL", 1)}) {{'; g.lock.add(i + 'v'); g.v.setdefault('I', []).append(i); g.v.setdefault('LI', []).append(i + 'v'); extra = [f'    if tick() {{ break }}']
            elif src == 'zip': h = f'for {i}, {i}v in zip({g.e("LS", 1)}, {g.e("LL", 1)}) {{'; g.lock.add(i + 'v'); g.v.setdefault('S', []).append(i); g.v.setdefault('LI', []).append(i + 'v'); extra = [f'    if tick() {{ break }}']
            elif src in ('MS', 'ML'): h = f'for {i}, {i}v in {g.e(src, 1)}.items() {{'; g.lock.add(i + 'v'); g.v.setdefault('S', []).append(i); g.v.setdefault('I' if src == 'MS' else 'LI', []).append(i + 'v'); extra = [f'    if tick() {{ break }}']
            elif src == 'LT': h = f'for {i}, {i}v in {g.e(src, 1)} {{'; g.lock.add(i + 'v'); g.v.setdefault('I', []).append(i); g.v.setdefault('S', []).append(i + 'v'); extra = [f'    if tick() {{ break }}']
            else: h = f'for {i}, {i}v in {g.e(src, 1)} {{'; g.lock.add(i + 'v'); g.v.setdefault('S', []).append(i); g.v.setdefault('LI', []).append(i + 'v'); extra = [f'    if tick() {{ break }}']
            out = pre + [h] + extra + g.blk(depth + 1, True) + ['}']; g.v = save; return out
        if k == 18 and loop: return [f'if {g.B()} {{ {r.choice(["break", "continue"])} }}']
        if k == 19 and g.ret: return [f'if {g.B()} {{ return {g.e(g.ret)} }}']
        if k == 20 and depth < 3: return g.closure(t, x, depth)
        if k == 21: return [f'if {g.B()} and {g.I()} % 5 == 1 {{ fail("e" + str(len({g.e(r.choice(CONTL))}))) }}']
        if k == 22 and depth < 2 and g.tries: return ['try {'] + g.blk(depth + 1, loop) + g.blk(depth + 1, loop) + ['} catch er {', '    show(er)'] + g.blk(depth + 1, loop) + ['}']
        if k == 23 and depth < 3:
            q = g.new('q'); save = {k: list(v) for k, v in g.v.items()}; g.lock |= {q, q + 'm'}
            out = [f'match {g.e("EN")} {{', f'    One({q}) => {{']; g.v.setdefault('LI', []).append(q); out += ['    ' + y for y in g.blk(depth + 1, loop)]; g.v = {k: list(v) for k, v in save.items()}
            out += ['    }', f'    Two({q}m, _) => {{']; g.v.setdefault('MS', []).append(q + 'm'); out += ['    ' + y for y in g.blk(depth + 1, loop)] + ['    }', '    Nil => { show("nil") }', '}']; g.v = save; return out
        if k == 24 and depth < 3:
            o = g.new('o'); save = {k: list(v) for k, v in g.v.items()}; out = [f'let {o} = {g.e("OL")}', f'if {o} != none {{']; g.lock.add(o); g.v.setdefault('LI', []).append(o)
            out += g.blk(depth + 1, loop) + ['}']; g.v = save; g.v.setdefault('OL', []).append(o); return out
        return g.change(t, x)
    def closure(g, t, x, depth):
        r = g.r; f = g.new('fn'); save = {k: list(v) for k, v in g.v.items()}; ret, inside, tries = g.ret, g.inside, g.tries; g.tries = False; k = r.randrange(4); out = []
        if k == 0:
            g.ret = None; body = g.blk(depth + 1, False); out = [f'let {f} = () => {{'] + body + g.ind(g.change(t, x)) + ['}'] + [f'{f}()'] * r.randrange(3)
        elif k == 1:
            p = g.new('p'); rt = r.choice(CONTL); g.ret = rt; g.v.setdefault(t, []).append(p); g.lock.add(p)
            out = [f'fn {f}({p}: {TY[t]}) -> {TY[rt]} {{'] + g.blk(depth + 1, False) + [f'    return {g.e(rt)}', '}']; g.v = {k: list(v) for k, v in save.items()}; y = g.new(rt); out += [f'let {y} = {f}({g.e(t)})', g.show(y)]
            g.v = save; g.v.setdefault(rt, []).append(y); g.ret, g.inside, g.tries = ret, inside, tries; return out
        elif k == 2: g.ret = None; out = [f'let {f} = () => {x}', g.show(f'{f}()')] + ([f'{x} = {g.e(t)}'] if x not in g.lock else []) + [g.show(f'{f}()')]
        else: g.ret = None; out = [f'hooks.append(() => str({x}))'] + g.change(t, x)
        g.v = save; g.ret, g.inside, g.tries = ret, inside, tries; return out
    def ind(g, l): return ['    ' + x for x in l]
    def change(g, t, x):
        r = g.r; cap = [f'if len({x}) > 40 {{ {x}.clear() }}'] if t in CONTL else []; I = g.I; S = g.S
        if t in ('LI', 'LS', 'LB', 'LF', 'LL', 'LM', 'LT', 'LO', 'LP'):
            el = lambda: g.e(ELEM[t]) if t in ELEM else f'({I()}, {S()})' if t == 'LT' else g.e('PS')
            k = r.randrange(17)
            if k < 4: return [f'{x}.append({el()})'] * r.choice([1, 1, 2, 5]) + cap
            if k == 4: return [f'for _ in range({r.choice([3, 7, 8, 9, 17])}) {{ {x}.append({el()}) }}'] + cap
            if k == 5: return [f'if len({x}) > 0 {{ {g.show(x + ".pop(" + r.choice(["", "0"]) + ")")} }}']
            if k == 6: return [f'while len({x}) > {r.randrange(4)} {{ {x}.pop({r.choice(["", "0", "0"])}) }}']
            if k == 7: return [f'{x}.insert({r.randrange(-2, 4)}, {el()})'] + cap
            if k == 8: return [f'{x}.extend({g.e(t)})'] + cap
            if k == 9: return [f'{x} += {g.e(t)}'] + cap if x not in g.lock else [f'{x}.extend({g.e(t)})'] + cap
            if k == 10: return [f'{x}.reverse()']
            if k == 11: return [f'{x}.sort()'] if t in ('LI', 'LS', 'LB', 'LF', 'LL', 'LT') else [f'{x}.reverse()']
            if k == 12: return [f'{x}.sort(key=e => len(str(e)))']
            if k == 13: return [f'{x}.clear()'] if r.random() < .5 else [f'if {g.B()} {{ {x}.clear() }}']
            if k == 14: return [f'if len({x}) > {r.randrange(3)} {{ {x}[{r.randrange(0, 2)}] = {el()} }}']
            if k == 15 and t == 'LI': return r.choice([[f'heappush({x}, {I()})', f'{g.show(f"heappop({x})")}'], [f'if len({x}) > 1 {{ {x}[1] += {I()} }}'], [f'if {I()} in {x} {{ {x}.remove({x}[0]) }}'], [f'let i9 = 0', f'while i9 < len({x}) {{ total += {x}[i9] % 10; i9 += 1 }}'.replace('; ', '\n    ') .replace('{ total', '{\n    total').replace('1 }', '1\n}')]])
            return [g.show(x + '[-3:]')]
        if t in KV or t == 'MT':
            K, V = KV.get(t, (None, 'S')); key = (lambda: g.e(K)) if K else (lambda: f'({I()}, {S()})'); k = r.randrange(13)
            if k < 3: return [f'{x}[{key()}] = {g.e(V)}'] * r.choice([1, 1, 2]) + cap
            if k == 3: i = g.new('i'); s = g.v.get('I', []); g.v['I'] = s + [i] * 3; g.lock.add(i); q = [f'for {i} in range({r.choice([4, 5, 8, 9, 17])}) {{ {x}[{key()}] = {g.e(V)} }}'] + cap; g.v['I'] = s; return q
            if k == 4: return [g.show(f'{x}.pop({key()}, {g.e(V)})')]
            if k == 5: return [f'for {x}k in list({x}.keys())[{r.randrange(3)}:] {{ {x}.pop({x}k) }}']
            if k == 6: return [f'{x}.update({g.e(t)})'] + cap
            if k == 7: return [f'{x}.clear()']
            if k == 8: return [g.show(f'{x}.setdefault({key()}, {g.e(V)})')] + cap
            if k == 9: return [g.show(f'{x}.get({key()})')]
            if k == 10 and V == 'I': return [f'{x}[{(z := key())}] = {x}.get({z}, 0) % 1000 + {I()}'] + cap
            if k == 10 and V == 'LI': z = key(); return [f'if {z} in {x} {{ {x}[{z}].append({I()}) }}', f'if len({x}.get({z}, [])) > 40 {{ {x}[{z}] = [] }}']
            if k == 11: return [f'let {x}c = 0', f'for {x}k in {x} {{', f'    {x}c += 1', f'    if {x}c == {r.randrange(1, 5)} {{ break }}', '}', f'show(str({x}c))'] if f'{x}c' not in g.used and not g.used.add(f'{x}c') else [g.show(x)]
            return [g.show(x)]
        if t in ('SI', 'SS', 'ST'):
            key = dict(SI=g.I, SS=g.S, ST=lambda: f'({I()}, {I()})')[t]; k = r.randrange(9)
            if k < 3: return [f'{x}.add({key()})'] * r.choice([1, 2, 5]) + cap
            if k == 3: i = g.new('i'); return [f'for {i} in range({r.choice([4, 5, 8, 9, 17])}) {{ {x}.add({dict(SI=i, SS=f"str({i})", ST=f"({i}, 1)")[t]}) }}'] + cap
            if k == 4: return [f'{x}.discard({key()})']
            if k == 5: return [f'if {key()} in {x} {{ show("in") }}']
            if k == 6: return [f'{x}.clear()']
            if k == 7: return [f'{x} |= {g.e(t)}'] + cap if x not in g.lock else [g.show(x)]
            return [g.show(x)]
        if t == 'RE': return r.choice([[f'{x}.xs = {g.e("LI")}'], [f'{x}.m = {g.e("MS")}'], [f'{x}.o = {g.e("OL")}'], [f'{x}.xs.append({I()})', f'if len({x}.xs) > 40 {{ {x}.xs = [] }}']])
        if t == 'TU': return [f'{x}.0.append({I()})', f'if len({x}.0) > 40 {{ {x}.0.clear() }}', f'let {(a := g.new("LI"))}, {(b := g.new("MS"))} = {x}', g.show(a) if not (g.v.setdefault('LI', []).append(a) or g.v.setdefault('MS', []).append(b)) else '']
        return [g.show(x)]
    def program(g):
        r = g.r; g.used = set(); g.inside = False; g.ret = None; g.tries = False
        g.focus = r.sample([t for t in CONT], r.choice([2, 3, 5])) + r.sample(['LI', 'MS', 'SI', 'LL', 'ML', 'LS', 'LB', 'ST'], 2)
        o = ['struct Rec { xs: [int], m: {str: int}, o: [int]? }', 'enum En { Nil, One(xs: [int]), Two(m: {str: int}, k: int) }', 'let total = 0', 'let shown = 0', 'let ticks = 0', 'let steps = 0', 'let hooks: [fn() -> str] = []']
        for t in CONT: o += [f'let all{t}: [{TY[t] if not TY[t].endswith("?") else "(" + TY[t] + ")" if 0 else TY[t]}] = []']
        o += ['fn show(s: str) {', '    shown += 1', '    if shown < 300 { print(s[:300]) }', '    let n1 = [shown, 1, 2, 3, 4, 5, 6, 7]', '    let n2 = {"noise": shown, "n": 1, "o": 2, "p": 3}', '    let n3 = [shown] * 40', '    n1.append(len(n2) + n3[7])', '    total += n1[8] % 7', '}',
              'fn tick() -> bool {', '    ticks += 1', '    return ticks % 23 == 0 or ticks > 4000', '}', 'fn suml(xs: [int]) -> int {', '    let t = 0', '    for x in xs { t = (t + x) % 100003 }', '    return t', '}',
              'fn first(xs: [int]) -> int { return if len(xs) > 0 { xs[0] } else { -1 } }', 'fn firsts(xs: [str]) -> str { return if len(xs) > 0 { xs[0] } else { "none" } }', 'fn olen(o: [int]?) -> int {', '    if o == none { return -1 }', '    return len(o)', '}',
              'fn mklo(a: [int]?, b: [int]?, i: int) -> [[int]?] {', '    let xs: [[int]?] = [a, none, b]', '    if i % 2 == 0 { xs.append(a) }', '    return xs', '}']
        for t in CONT:
            T = TY[t]
            o += [f'fn same{t}(x: {T}) -> {T} {{ return x }}', f'fn pick{t}(i: int, x: {T}, y: {T}) -> {T} {{', '    if i % 2 == 0 { return x }', f'    return same{t}(y)', '}', f'fn keep{t}(x: {T}) {{ if len(all{t}) < 60 {{ all{t}.append(x) }} }}',
                  f'fn rare{t}(x: {T}, i: int) {{', f'    if i == 3 {{ all{t}.append(x) }}', f'    if i == 5 {{', f'        all{t}.append(same{t}(x))', '        fail("rare")', '    }', '}']
            if t not in ('OL', 'OM'): o += [f'fn opt{t}(i: int, x: {T}) -> {T}? {{', '    if i % 3 == 0 { return none }', '    return x', '}']
            if t in ELEM or t in KV: o += [f'fn empty{t}() -> {T} {{', f'    let x: {T} = {"[]" if t in ELEM else "{}"}', '    return x', '}']
        for k in range(r.randrange(2, 7)):
            ps = [r.choice(g.focus if r.random() < .7 else CONT) if r.random() < .8 else r.choice('IS') for _ in range(r.randrange(1, 5))]; ret = r.choice(g.focus + ['LI', 'I']); name = f'f{k}'; names = []
            g.v = {'I': ['deep']}; g.lock = {'deep'}; g.ret = ret; g.inside = True; g.tries = r.random() < .2
            for t in ps: x = g.new(t); g.v.setdefault(t, []).append(x); names.append((x, t))
            if r.random() < .3: g.fns.append((name, ps, ret))
            if ret == 'I': z = '0'
            else: z = f'zero{name}()'; o += [f'fn {z} -> {TY[ret]} {{', f'    return {g.zero(ret)}', '}']
            body = []
            for _ in range(r.randrange(3, 10)): body += g.st(0, False)
            tail = [g.show(x) for x, t in names if r.random() < .5]
            o += [f'fn {name}({", ".join(["deep: int"] + [f"{x}: {TY[t]}" for x, t in names])}) -> {TY[ret]} {{', '    steps += 1', f'    if deep <= 0 or steps > 1500 {{ return {z} }}'] + ['    ' + y for y in '\n'.join(body).split('\n')] + ['    ' + y for y in tail] + [f'    return {g.e(ret)}', '}']
            if (name, ps, ret) not in g.fns: g.fns.append((name, ps, ret))
        for p in range(3):
            g.v = {'I': ['shown']}; g.lock = {'shown'}; g.ret = None; g.inside = False; g.tries = p == 2; body = []
            for _ in range(r.randrange(4, 14)): body += g.st(0, False)
            for f in g.fns: body += [g.show(g.callf(f, 1))]
            o += [f'fn part{p}() {{'] + ['    ' + y for y in '\n'.join(body).split('\n')] + ['}']
        o += ['fn main() {'] + [f'    for i in range(3) {{\n        try {{ part{p}() }} catch e {{ show(e) }}\n    }}' for p in range(3)] + ['    print(total, shown, ticks, steps)', '    for h in hooks[:50] { print(h()[:200]) }']
        o += [f'    print(len(all{t}), str(all{t})[:3000])' for t in CONT] + ['}']
        return '\n'.join(o) + '\n'
    def zero(g, t):
        s, i = g.v, g.inside; g.v = {}; g.inside = False; f = g.fns; g.fns = []
        x = {'LI': '[1]', 'LS': '["z"]', 'LB': '[true]', 'LF': '[0.5]', 'LT': '[(1, "z")]', 'LL': '[[1], [2, 3]]', 'OL': 'optLI(1, [4])', 'MI': '{1: 2}', 'MS': '{"z": 1}', 'ML': '{"z": [1]}', 'MM': '{1: {"z": 2}}', 'SI': '{1}', 'SS': '{"z"}', 'ST': '{(1, 2)}', 'MT': '{(1, "z"): "y"}',
             'MB': '{true: 0.5}', 'TU': '([1], {"z": 1})', 'RE': 'Rec([1], {"z": 1}, none)', 'EN': 'One([7])', 'OM': 'optMS(1, {"q": 1})', 'LM': '[{"z": 1}]', 'LO': 'mklo(none, [1], 1)', 'PS': '("z", [1])', 'LP': '[("z", [1])]'}[t]
        g.v, g.inside, g.fns = s, i, f; return x
CONTL = ['LI', 'LS', 'LB', 'LL', 'MI', 'MS', 'SI', 'SS', 'ST', 'ML', 'LT', 'MM', 'LF', 'LM', 'LO', 'LP', 'MT']

def main():
    zc = os.path.abspath(sys.argv[1]); n = int(sys.argv[2]) if len(sys.argv) > 2 else 40; seed = sys.argv[3] if len(sys.argv) > 3 else '1'
    here = os.path.dirname(os.path.abspath(__file__)); plain = os.environ.get('ZEPTO_RT') or f'{here}/../rt/rt_arm64.elf'; hard = os.environ.get('STRESS_RT')
    if seed == 'print': print(G(f'{sys.argv[4]}-{n}').program()); return
    tally = {}; keep = os.environ.get('KEEP')
    with tempfile.TemporaryDirectory() as t:
        d = keep or t; os.makedirs(d, exist_ok=True)
        def run(cmd, env, limit):
            try: q = subprocess.run(cmd, capture_output=True, env={**os.environ, **env}, timeout=limit, cwd=d); return q.returncode, q.stdout, q.stderr
            except subprocess.TimeoutExpired: return 'slow', b'', b''
        def one(i):
            p = f'{d}/{seed}-{i}.zepto'; open(p, 'w').write(G(f'{seed}-{i}').program()); x = p[:-6]; first = None; what = 'same'
            # the program without the step; with it; with spoiled places; and both with many collections and freed memory overwritten
            for mode, rt, stress in [('0', plain, 0), ('1', plain, 0), ('check', plain, 0)] + ([('1', hard, [1, 3, 13, 101][i % 4]), ('check', hard, 7)] if hard else []):
                b = run([zc, 'build', p, '-o', x], {'ZEPTO_RT': os.path.abspath(rt), 'ZEPTO_ESCAPE': mode}, 120)
                if b[0]: what = 'refused' if first is None else 'DIFFERS: not built with the step'; break
                got = run([x], {'STRESS': str(stress)}, 10 if first is None else 60)
                if first is None: first = got
                if got[0] == 'slow': what = 'slow'; continue
                if got != first: what = f'DIFFERS with ZEPTO_ESCAPE={mode}' + (f' and STRESS={stress}' if stress else ''); break
            if what[0] != 'D': os.remove(p)
            if os.path.exists(x): os.remove(x)
            return f'{seed}-{i}', what
        with ThreadPoolExecutor(int(os.environ.get('JOBS', '2'))) as ex:
            for name, what in ex.map(one, range(n)):
                if what[0] == 'D': print(name, what, '' if keep else '(KEEP=DIR keeps the program)', flush=True); what = 'DIFFERS'
                tally[what] = tally.get(what, 0) + 1
    print(', '.join(f'{k} {w}' for w, k in tally.items()) + ('' if hard else ' (STRESS_RT is not set: only without stress)')); sys.exit('DIFFERS' in tally)
if __name__ == '__main__': main()
