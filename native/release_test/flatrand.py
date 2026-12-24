#!/usr/bin/env python3
"""Random programs for compiler/ir/flat.zepto. Each has PARTS parts, each part a type of its own (a struct, a pair of 2 to 4 words, or a list)
and lists of it that grow, shrink, are sorted, reversed, given to functions, kept in structs and maps, while elements are held, changed,
returned and given on. A part does at most a few of the things that make the rule refuse its type, so that many types are changed.
usage: flatrand.py ZC [N] [SEED]      builds N programs (default 20) with the compiler ZC (its runtime: ZEPTO_RT) three times:
ZEPTO_FLAT=0, all and check, and all with ZEPTO_ESCAPE=check; output and exit status must be the same. ZEPTO=bin/zepto and RELEASE=1: --release instead.
       flatrand.py --write DIR [N] [SEED]    only writes the programs, for same.py
KEEP=DIR keeps the programs that differ, STOP=1 stops at the first. Exit status 1 if one differs, or if no type is changed."""
import os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
PARTS = 20
NEW = {'int': ['rnd(50)', 'rnd(9) - 4', 'n'], 'str': ['"s" + str(rnd(30))', '"abc"', '""', 'str(n)'], 'float': ['float(rnd(40)) / 4.0', '0.5'], 'bool': ['rnd(2) == 0', 'n > 3'], 'big': ['big(rnd(99)) * big(n)']}
USE = {'int': '{}', 'str': 'len({})', 'float': 'int({} * 4.0)', 'bool': '(if {} {{ 1 }} else {{ 0 }})', 'big': 'int({} % big(1000))'}


class Part:
    def __init__(g, r, k, used):
        g.r, g.k, g.n = r, k, 0; what = r.choice(['struct', 'struct', 'pair', 'pair', 'list']); g.head = []
        while True:
            fs = [r.choice(['int', 'int', 'str', 'float', 'bool', 'big']) for _ in range(r.randrange(2, 5))]
            if what == 'pair' and tuple(fs) in used: continue
            break
        used.add(tuple(fs)); g.what, g.fs = what, fs
        if what == 'struct':
            g.t = f'T{k}'; names = [f'f{j}' for j in range(len(fs))]; g.head = [f'struct T{k} {{ ' + ', '.join(f'{a}: {b}' for a, b in zip(names, fs)) + ' }']
        elif what == 'pair': g.t = '(' + ', '.join(fs) + ')'; names = [str(j) for j in range(len(fs))]
        else:
            g.head = [f'struct Q{k} {{ v: int, w: str }}']; g.t = f'[Q{k}]'; names = []
        g.names = names; g.key = what == 'pair' and 'big' not in fs
        g.risky = r.choice([0, 0, 0, 1, 1, 2, 4])  # so many things the rule may refuse
        g.used = set()

    def name(g, a): g.n += 1; return f'{a}{g.n}'

    def new(g):
        r = g.r
        if g.what == 'list':
            q = f'Q{g.k}(rnd(50), "q" + str(n))'
            return r.choice([f'[{q}]', f'[{q}, {q}]', f'[Q{g.k}(i, "w") for i in range(rnd(6))]', '[]'])
        v = ', '.join(r.choice(NEW[f]) for f in g.fs)
        return f'T{g.k}({v})' if g.what == 'struct' else f'({v})'

    def use(g, x, whole=False):
        r = g.r
        if whole or r.random() < .3: g.used.add('use'); return f'use{g.k}({x})'
        if g.what == 'list': return f'len({x})'
        j = r.randrange(len(g.fs)); return USE[g.fs[j]].format(f'{x}.{g.names[j]}')

    def change(g, x):
        r = g.r
        if g.what == 'list': return r.choice([f'{x}.append(Q{g.k}(n, "more"))', f'if len({x}) > 0 {{ {x}[0].v += 1 }}', f'if len({x}) > 3 {{ {x}.clear() }}'])
        if g.what == 'pair': return f't += {g.use(x)}'
        j = r.randrange(len(g.fs)); f = g.fs[j]
        return f'{x}.{g.names[j]} = {r.choice(NEW[f])}'

    def element(g, l): return g.r.choice([f'{l}[rnd(len({l}))]', f'{l}[-1]', f'{l}[0]', f'at{g.k}({l}, rnd(len({l})))' if g.want('at') else f'{l}[-1]'])

    def want(g, what): g.used.add(what); return True

    def safe(g, l, depth=0):
        """Statements after which no element is held."""
        r = g.r; k = r.randrange(27); some = f'if len({l}) > 0 {{ '; p = g.name('p'); i = g.name('i')
        if k < 3: return [f'{l}.append({g.new()})']
        if k == 3: return [f'let {p} = {g.new()}', f'{l}.append({p})']
        if k == 4: return [f'for {i} in range({r.choice([1, 3, 7, 20])}) {{', f'    n += 1', f'    {l}.append({g.new()})', '}']
        if k == 5: return [f'for {p} in {l} {{ t = (t * 31 + {g.use(p)}) % 1000003 }}']
        if k == 6: return [f'for {p} in {l} {{ {g.change(p)} }}']
        if k == 7: return [some + f'{g.change(f"{l}[rnd(len({l}))]" if g.what != "pair" else g.element(l))} }}']
        if k == 8: return [some + f't += {g.use(g.element(l))} }}']
        if k == 9: return [some + f'{l}[rnd(len({l}))] = {g.new()} }}']
        if k == 10: return [some, f'    let {p} = {l}.pop({r.choice(["", "", "0", f"rnd(len({l}))"])})', f'    t += {g.use(p)} + {g.use(p)}', '}']
        if k == 11: return [f'{l}.insert(rnd(len({l}) + 1), {g.new()})']
        if k == 12: return [f'{l}.reverse()']
        if k == 13: return [f'show(str({l}))']
        if k == 14: g.want('grow'); return [f'grow{g.k}({l}, {r.choice([1, 5, 12])})']
        if k == 15: g.want('take'); return [some + f't += take{g.k}({l}) }}']
        if k == 16: return [f'if len({l}) > 30 {{ {l}.clear() }}']
        if k == 17: return [some, f'    let {p} = {g.element(l)}', f'    t += {g.use(p)}', f'    {g.change(p)}', f'    t += {g.use(p, True)}', '}']
        if k == 18 and g.what == 'pair': return [r.choice([f'{l}.sort()', f'heapify({l})', f'{l}.sort(key={p} => {g.use(p).replace("t +=", "")})'])]
        if k == 19 and g.what == 'pair': return [f'let {i}: [{g.t}] = []', f'for {p} in range(9) {{', '    n += 1', f'    heappush({i}, {g.new()})', '}', f'while len({i}) > 0 {{', f'    let {p} = heappop({i})', f'    t = (t * 7 + {g.use(p)}) % 1000003', '}']
        if k == 20 and depth < 2: return [f'if rnd(3) == 0 {{'] + ['    ' + x for x in g.safe(l, depth + 1)] + ['} else {'] + ['    ' + x for x in g.safe(l, depth + 1)] + ['}']
        if k == 21 and depth < 2: return ['try {'] + ['    ' + x for x in g.safe(l, depth + 1)] + [f'    t += {g.use(f"{l}[rnd(len({l}) + 9)]")}', '} catch e {', '    show(e)', f'    t += len({l})', '}']
        if 21 < k < 25: return g.taken(l)
        if k == 25: return [f'for {i} in range({r.choice([30, 90, 300])}) {{', '    n += 1', f'    {l}.append({g.new()})', f'    if len({l}) > {r.choice([1, 4, 9, 33])} {{', f'        let {p} = {l}.pop(0)', f'        t = (t * 7 + {g.use(p)}) % 1000003', '    }', '}']  # a queue
        if k == 26 and g.key: return [some + f'if {g.element(l)} in {{{g.new()}, {g.new()}}} {{ t += 1 }} }}']
        return [f't += len({l})']

    def taken(g, l):
        """Two variables with elements that were taken out: they change places, are read after the next ones, in a loop, in a `catch`, are put back."""
        r = g.r; p, q, i = g.name('p'), g.name('q'), g.name('i'); whole = r.random() < .3
        def use(x):
            if whole or g.what == 'list': return g.use(x)
            j = r.randrange(len(g.fs)); return USE[g.fs[j]].format(f'{x}.{g.names[j]}')
        pop = lambda: f'{l}.pop({r.choice(["", "", "", "0", f"rnd(len({l}))"])})'; read = lambda x: f't = (t * 7 + {use(x)}) % 1000003'
        def step():
            k = r.randrange(10); a, b = r.choice([(p, q), (q, p)])
            if k < 3: return [read(a)]
            if k == 3: return [f'{a} = {b}']
            if k == 4: return [f'{a}, {b} = {b}, {a}']
            if k == 5: return [f'{a} = {pop()}']
            if k == 6: return [f'if rnd(2) == 0 {{ {a} = {pop()} }}']
            if k == 7: return [f'for {i} in range(3) {{', '    ' + read(a), f'    {a} = {b}', f'    {b} = {pop()}', '    ' + read(a), '}']
            if k == 8: return ['try {', f'    {a} = {pop()}', f'    t += {use(f"{l}[rnd(len({l}) + 9)]")}', f'    {b} = {pop()}', '} catch e {', '    ' + read(a), '    ' + read(b), '}']
            return [f'{l}.append({g.new()})', read(a)]
        out = [f'while len({l}) < 40 {{', '    n += 1', f'    {l}.append({g.new()})', '}', f'let {p} = {pop()}', f'let {q} = {pop()}']
        for _ in range(r.randrange(2, 7)): out += step()
        back = r.randrange(6)  # most often one of them, once
        if back < 3: out += [read(q), read(p), f'{l}.{r.choice(["append(", "insert(0, "])}{p})']
        elif back == 3: out += [f'{l}.append({p})', f'{l}.append({q})']
        elif back == 4: out += [f'{l}.append({p})', read(p)]
        else: out += [read(p), read(q)]
        return ['if true {'] + ['    ' + x for x in out] + ['}']

    def bad(g, l):
        """Statements that the rule may have to refuse: something may move or be copied while an element is known by another name."""
        r = g.r; k = r.randrange(33); p, q, i = g.name('p'), g.name('q'), g.name('i'); mix = lambda: ['    ' + x for _ in range(r.randrange(1, 3)) for x in g.safe(l, 1)]; some = f'if len({l}) > 0 {{'
        end = [f'    {g.change(p)}', f'    t += {g.use(p, True)}', '}']
        if k < 4: return [some, f'    let {p} = {g.element(l)}'] + mix() + end
        if k == 4: return [some, f'    let {p} = {l}.pop()'] + mix() + end
        if k == 5: return [some, f'    {l}.append({l}[0])', f'    {g.change(l + "[0]") if g.what != "pair" else "t += 1"}', '}']
        if k == 6: return [f'let {p} = {g.new()}', f'{l}.append({p})', g.change(p), f't += {g.use(p, True)}']
        if k == 7: return [some, f'    let {p} = {l}[0]', f'    {l}[0] = {l}[-1]', f'    {l}[-1] = {p}', '}']
        if k == 8: return [f'if len({l}) > 1 {{ {l}[0], {l}[1] = {l}[1], {l}[0] }}']
        if k == 9: return [f'let {q} = {l}[:3]', f'for {p} in {q} {{ {g.change(p)} }}', f'{l}.append({g.new()})']
        if k == 10: return [f'let {q} = {l}.copy()', f'for {p} in {l} {{ {g.change(p)} }}', f'show(str({q}))']
        if k == 11: return [f'{l}.extend([{g.new()}, {g.new()}])']
        if k == 12: g.want('back'); return [some, f'    let {p} = back{g.k}({l})'] + mix() + end
        if k == 13: return [f'let {q} = () => {l}.append({g.new()})', some, f'    let {p} = {g.element(l)}', f'    {q}()'] + end
        if k == 14: return [f'let {q}: {{int: {g.t}}} = {{}}', f'for {p} in {l} {{ {q}[len({q})] = {p} }}', f'{l}.append({g.new()})', f'for {i} in range(len({q})) {{ t += {g.use(q + "[" + i + "]")} }}']
        if k == 15: return [f'for {i}, {p} in enumerate({l}) {{ t = (t * 3 + {i} + {g.use(p)}) % 1000003 }}']
        if k == 16: return [f'let {q}: {g.t}? = none', f'for {i} in range(len({l})) {{', f'    if {q} != none {{ t += {g.use(q)} }}', f'    {q} = {l}[{i}]', f'    if {i} < 5 {{ {l}.append({g.new()}) }}', '}']
        if k == 17: return [f'for {p} in {l} {{', f'    if len({l}) < 40 {{ {l}.insert(0, {g.new()}) }}', f'    t = (t + {g.use(p, True)}) % 1000003', '}']
        if k == 18: return [some, f'    let {q}: [{g.t}] = [{g.element(l)}]', f'    {l}.append({g.new()})', f'    {g.change(q + "[0]") if g.what != "pair" else "t += 1"}', f'    show(str({q}))', '}']
        if k in (19, 20): g.want('both'); return [some, f'    t += both{g.k}({l}, {g.element(l)})', '}']  # an element as an argument, and the function moves the list
        if k in (21, 22): g.want('grow'); return [some, f'    let {p} = {g.element(l)}', f'    grow{g.k}({l}, 9)'] + end
        if k in (23, 24):  # read before the next one is loaded
            return [some, f'    let {p} = {l}[0]', f'    for {i} in range({r.choice([3, 9])}) {{', f'        t = (t * 3 + {g.use(p)}) % 1000003', f'        {r.choice([f"{l}.append({g.new()})", f"{l}.insert(0, {g.new()})", f"{l}[0] = {g.new()}"])}', f'        {p} = {g.element(l)}', '    }'] + end
        if k > 28:  # += lets the list grow, also one that lies in its struct
            more = f'if len({l}) < 40 {{ {l} += {r.choice([l, l + "[:3]", f"[{g.new()}, {g.new()}]", f"[{g.new()} for {i} in range(9)]"])} }}'
            if k == 29: return [more]
            if k == 30: return [f'for {p} in {l} {{', '    ' + more, f'    t = (t + {g.use(p, True)}) % 1000003', '}']
            return [some, f'    let {p} = {g.element(l)}', '    ' + more] + end
        if k > 25 and g.key:  # as a key, and then the list goes on
            if k == 26: keep = [f'let {q}: {{{g.t}}} = set()', f'for {p} in {l} {{ {q}.add({p}) }}']
            elif k == 27: keep = [f'let {q}: {{{g.t}: int}} = {{}}', f'for {p} in {l} {{ {q}[{p}] = {q}.get({p}, 0) + 1 }}']
            else: keep = [f'let {q}: {{{g.t}: int}} = {{}}', f'for {p} in {l} {{ t += {q}.setdefault({p}, len({q})) }}']
            return ['if true {'] + ['    ' + x for x in keep] + mix() + [f'    for {p} in {l} {{ if {p} in {q} {{ t = (t * 3 + 1) % 1000003 }} }}', f'    show(str({q}))', '}']
        return [f'{l} = [{p} for {p} in {l} if {g.use(p)} % 3 != 0]']

    def text(g):
        r, k = g.r, g.k; lists = ['a', 'b']; body = [f'let a: [{g.t}] = []', f'let b = [{g.new()} for i in range({r.choice([0, 1, 4, 9])})]' if g.what != 'list' else f'let b: [{g.t}] = []']
        if r.random() < .3: g.head.append(f'struct H{k} {{ items: [{g.t}], more: int }}'); body.append(f'let h = H{k}([], 1)'); lists.append('h.items')
        if r.random() < .2: body += [f'let m: {{str: [{g.t}]}} = {{"x": []}}', 'let c = m["x"]']; lists.append('c')
        steps = [g.safe(r.choice(lists)) for _ in range(r.randrange(6, 16))]
        for _ in range(g.risky): steps.insert(r.randrange(len(steps) + 1), g.bad(r.choice([l for l in lists if l != 'c'])))
        loop = [x for s in steps for x in s]
        body += [f'for round in range({r.choice([2, 4])}) {{', '    n = round'] + ['    ' + x for x in loop] + ['}'] + [f'show(str({l}))' for l in lists] + ['show(str(t))']
        out = list(g.head); add = lambda *l: out.extend(l)
        whole = 'len(x)' if g.what == 'list' else ' + '.join(USE[f].format(f'x.{a}') for a, f in zip(g.names, g.fs))
        n = '    let n = len(ps)'
        if 'use' in g.used:
            if g.what == 'list': add(f'fn use{k}(x: {g.t}) -> int {{', '    let t = 0', '    for q in x { t += q.v + len(q.w) }', '    return t', '}')
            else: add(f'fn use{k}(x: {g.t}) -> int {{ return {whole} }}')
        if 'at' in g.used: add(f'fn at{k}(ps: [{g.t}], i: int) -> {g.t} {{ return ps[i] }}')
        if 'both' in g.used:
            g.want('grow'); x = r.choice([f'ps.append({g.new()})', f'ps.insert(0, {g.new()})', f'ps[0] = {g.new()}', f'grow{k}(ps, 9)', 'ps.reverse()'])
            add(f'fn both{k}(ps: [{g.t}], x: {g.t}) -> int {{', n, f'    if n < 60 {{ {x} }}', f'    return {whole}', '}')
        if 'grow' in g.used: add(f'fn grow{k}(ps: [{g.t}], more: int) {{', '    for n in range(more) { ps.append(' + g.new() + ') }', '}')
        if 'take' in g.used: add(f'fn take{k}(ps: [{g.t}]) -> int {{', '    let t = 0', f'    let x = ps.pop()', f'    t += {whole}', '    return t', '}')
        if 'back' in g.used: add(f'fn back{k}(ps: [{g.t}]) -> {g.t} {{', '    if len(ps) > 2 { return ps[1] }', n, f'    ps.append({g.new()})', '    return ps[-1]', '}')
        add(f'fn part{k}() {{', f'    print("part {k}")', '    let t = 0', '    let n = 0'); add(*['    ' + x for x in body], '}', '')
        return out


def program(r):
    used = set(); out = ['let state = 12345', 'let shown = 0', 'fn rnd(n: int) -> int {', '    state = (state * 1103515245 + 12345) % 2147483648', '    return state // 65536 % n', '}',
                         'fn show(s: str) {', '    shown += 1', '    print(s[:400])', '}', '']
    for k in range(PARTS): out += Part(r, k, used).text()
    return '\n'.join(out + ['fn main() {'] + [f'    part{k}()' for k in range(PARTS)] + ['}']) + '\n'


MODES = ('0', 'all', 'check', 'all+')  # +: with ZEPTO_ESCAPE=check


def one(j):
    n, seed, zc, dir = j; src = program(random.Random(f'{seed}-{n}')); p = f'{dir}/p{n}.zepto'; open(p, 'w').write(src); got = []; flat = seen = 0
    release = ['--release'] if os.environ.get('RELEASE') else []; tool = os.environ.get('ZEPTO') if release else zc
    for mode in MODES:
        exe = f'{dir}/p{n}.{mode}'; env = {**os.environ, 'ZEPTO_FLAT': mode.strip('+'), **({'ZEPTO_ESCAPE': 'check'} if mode[-1] == '+' else {})}
        if mode == 'all':
            q = subprocess.run([zc, 'build', p, '-o', exe], capture_output=True, text=True, env={**env, 'ZEPTO_FLAT': 'say'})
            for l in q.stderr.split('\n'): seen += l.startswith(('flat ', 'not flat ')) and 'does not pay' not in l; flat += l.startswith('flat ') or 'does not pay' in l
        q = subprocess.run([tool, 'build', *release, p, '-o', exe], capture_output=True, text=True, env=env)
        if q.returncode:
            if mode == '0': return n, 'refused', src, q.stdout + q.stderr, 0, 0
            return n, 'DIFFERS: not built with ' + mode, src, q.stdout + q.stderr, 0, 0
        try: q = subprocess.run([exe], capture_output=True, timeout=20); got.append((q.returncode, q.stdout, q.stderr))
        except subprocess.TimeoutExpired: got.append('slow')
        os.remove(exe)
        if got[0] == 'slow': return n, 'slow', src, '', 0, 0
    os.remove(p); bad = [m for m, x in zip(MODES[1:], got[1:]) if x != got[0]]
    return n, 'DIFFERS: ' + ' '.join(bad) if bad else 'same', src, '', flat, seen


if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    if sys.argv[1] == '--write':
        os.makedirs(sys.argv[2], exist_ok=True); n, seed = (sys.argv[3:] + ['20', '1'][len(sys.argv) - 3:])[:2]
        for k in range(int(n)): open(f'{sys.argv[2]}/flat-{seed}-{k}.zepto', 'w').write(program(random.Random(f'{seed}-{k}')))
        sys.exit()
    zc = os.path.abspath(sys.argv[1]); count = int(sys.argv[2]) if len(sys.argv) > 2 else 20; seed = sys.argv[3] if len(sys.argv) > 3 else '1'
    tally = {}; keep = os.environ.get('KEEP'); flat = seen = 0
    with tempfile.TemporaryDirectory() as dir, ThreadPoolExecutor(int(os.environ.get('JOBS', '2'))) as ex:
        for n, what, src, err, f, s in ex.map(one, [(n, seed, zc, dir) for n in range(count)]):
            k = what.split(':')[0]; tally[k] = tally.get(k, 0) + 1; flat += f; seen += s
            if k == 'DIFFERS': print(f'program {n} of seed {seed}: {what} {err[-300:]}', flush=True)
            if k == 'DIFFERS' and os.environ.get('STOP'): ex.shutdown(cancel_futures=True); break
            if keep and k != 'same': os.makedirs(keep, exist_ok=True); open(f'{keep}/{k.lower()}-{seed}-{n}.zepto', 'w').write(src); open(f'{keep}/{k.lower()}-{seed}-{n}.txt', 'w').write(err)
    print(', '.join(f'{v} {k}' for k, v in sorted(tally.items())) + f'; {flat} of {seen} types side by side')
    sys.exit(1 if tally.get('DIFFERS') or not flat else 0)
