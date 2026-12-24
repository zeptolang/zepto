#!/usr/bin/env python3
"""Random programs that hand lists, maps or sets around: functions that take, keep, change and return them, loops, early ends, errors that
are caught, constructors that get a variable which is read again or not. A list or a map goes into a struct with its header only
if nobody uses the old one afterwards (compiler/ir/owned.zepto); a mistake there gives two headers for the same elements. An
interpreter here says what must be printed. MODE=list, map or set: only these (else a program has one of the three).
usage: moverand.py ZC RTDIR [SEED] [PROGRAMS] [all]     as aliasrand.py"""
import os, random, randrun


class Leave(Exception):
    def __init__(self, how, value=None): self.how, self.value = how, value


class TooLong(Exception): pass


class S:
    def __init__(self, k, fields): self.k, self.f = k, fields


# How each of them is written, from a list of numbers, and the value that the interpreter has for it.
def plain(xs): return str(xs), list(xs)
def pairs(xs): return '{' + ', '.join(f'{x}: {x + 1}' for x in xs) + '}', {x: x + 1 for x in xs}
def group(xs): return '{' + ', '.join(map(str, xs)) + '}' if xs else 'set()', dict.fromkeys(xs)
MODES = {'list': ('[int]', plain), 'map': ('{int: int}', pairs), 'set': ('{int}', group)}


class Gen:
    """Statements and expressions are pairs: the text, and a function that does the same with `env`, the variables."""

    def __init__(self, seed):
        r = self.r = random.Random(seed)
        self.mode = os.environ.get('MODE') or r.choice(['list', 'map', 'map', 'set'])
        self.type, self.new = MODES[self.mode]
        self.structs = {f'S{i}': [f'f{j}' for j in range(r.randint(1, 3))] for i in range(r.randint(1, 2))}
        self.heavy = {k: r.random() < .3 for k in self.structs}  # a text in the struct
        self.fns = {}  # name: (parameters, result, body)
        self.sigs = {f'g{i}': ([r.choice(['L', 'L', 'S0']) for _ in range(r.randint(1, 3))], r.choice(['L', 'L', 'S0', ''])) for i in range(r.randint(2, 5))}
        self.helped, self.renewed = r.choice([0, .3, .8]), r.choice([0, 0, .3, .7])
        self.leaky = r.random() < .2  # fields are given away
        self.slips = r.choice([0, 1, 1, 1, 1, 2, 999])  # how often a list that was handed on is used again: mostly once, for more hide each other
        self.hot = None  # the list of the last slip: what follows changes it and looks at it
        self.gone, self.level, self.loops = set(), {}, 0  # variables that were handed on; the loop in which one was made
        self.n = 0
        for name in self.sigs: self.function(name)
        self.main = self.block([('L', 'xs')], 0, 0, None, 9)

    def name(self, p):
        self.n += 1
        return f'{p}{self.n}'

    def hand_on(self, vs, t):
        """a variable of type t whose value may go elsewhere, or none"""
        slip = self.slips > 0 and self.r.random() < (.12 if self.slips < 9 else .7)
        c = [n for u, n in vs if u == t and n not in self.gone and (slip or self.level.get(n, 0) == self.loops)]
        if not c: return None
        n = self.r.choice(c)
        if not slip: self.gone.add(n)
        else: self.slips -= 1; self.hot = n
        return n

    def lists(self, vs): return [n for t, n in vs if t == 'L' and n not in self.gone]

    # expressions
    def number(self, vs):
        r = self.r; ls = self.lists(vs); k = r.randint(0, 9)
        if ls and r.random() < .6: v = r.choice(ls); return f'len({v})', lambda e: len(e[v])
        return ('d', lambda e: e['d']) if r.random() < .5 else (str(k), lambda e: k)

    def cond(self, vs):
        a, f = self.number(vs); m = self.r.randint(2, 4); k = self.r.randrange(m); i = [n for t, n in vs if t == 'I']
        if i and self.r.random() < .6: v = self.r.choice(i); a, f = v, lambda e: e[v]
        return f'{a} % {m} == {k}', lambda e: f(e) % m == k

    def value(self, t, vs, deep=0):
        r = self.r; own = self.lists(vs) if t == 'L' else [n for u, n in vs if u == t]; k = r.random()
        if t in self.structs:
            if own and k < .3: v = r.choice(own); return v, lambda e: e[v]
            if deep > 2 or k < .85: return self.make(t, vs, deep)
        elif own and k < .4 and (w := self.hand_on(vs, t)): return w, lambda e: e[w]
        elif self.leaky and k < .5 and [n for u, n in vs if u in self.structs]:
            u, v = r.choice([x for x in vs if x[0] in self.structs]); f = r.choice(self.structs[u]); return f'{v}.{f}', lambda e: e[v].f[f]
        elif own and k < .55:
            v = r.choice(own)
            if self.mode == 'list': return f'{v}[1:]', lambda e: e[v][1:]
            return (f'{{q: y for q, y in {v}.items() if q % 2 == 0}}' if self.mode == 'map' else f'{{q for q in {v} if q % 2 == 0}}'), lambda e: {q: y for q, y in e[v].items() if q % 2 == 0}
        elif own and k < .6:
            v = r.choice(own)
            if self.mode == 'list': return f'({v} + [4])', lambda e: e[v] + [4]
            return f'{v}.copy()', lambda e: dict(e[v])
        elif own and k < .65 and deep < 2:
            c = self.cond(vs); before = set(self.gone); a = self.value(t, vs, deep + 1); after = self.gone; self.gone = before; b = self.value(t, vs, deep + 1); self.gone |= after
            x, y = [f'({t})' if t[0] == '{' else t for t in (a[0], b[0])]  # a block that holds only a map or a set may be read as another block
            return f'(if {c[0]} {{ {x} }} else {{ {y} }})', lambda e: a[1](e) if c[1](e) else b[1](e)
        fs = [f for f, (_, u) in self.sigs.items() if u == t]
        if fs and k > .72 and deep < 2: return self.call(r.choice(fs), vs, deep)
        if t in self.structs: return self.make(t, vs, deep)
        xs = [r.randint(0, 99) for _ in range(r.randint(0, 4))]
        return self.new(xs)[0], lambda e: self.new(xs)[1]

    def make(self, t, vs, deep):
        a = [self.value('L', vs, deep + 1) for _ in self.structs[t]]; fs = self.structs[t]
        if self.r.random() < self.renewed:  # by one that takes something new instead of its first argument, sometimes
            c = self.cond(vs); xs = self.r.choice([[], [], [5, 6]])
            def make(e): v = [x[1](e) for x in a]; return S(t, dict(zip(fs, [self.new(xs)[1]] + v[1:] if c[1](e) else v)))
            return f'or{t}{len(xs)}({", ".join(x[0] for x in a)}, {c[0]})', make
        by = f'new{t}' if self.r.random() < self.helped else t  # by a function that does nothing else: the parameters move on into the struct
        return f'{by}({", ".join(x[0] for x in a)})', lambda e: S(t, dict(zip(fs, [x[1](e) for x in a])))

    def call(self, f, vs, deep=0):
        a = [self.value(t, vs, deep + 1) for t in self.sigs[f][0]]
        return f'{f}({", ".join(x[0] for x in a)}{", " if a else ""}d - 1)', lambda e: self.run(f, [x[1](e) for x in a], e['d'] - 1)

    # the interpreter
    def tick(self, n=1):
        self.steps += n
        if self.steps > 6000: raise TooLong()

    def run(self, f, args, d):
        self.tick()
        ps, body, last = self.fns[f]
        env = dict(zip(ps, args), d=d)
        try: body(env)
        except Leave as x:
            if x.how == 'return': return x.value
            raise
        return last(env) if last else None

    def do(self, body):
        def go(e):
            for x in body: self.tick(); x(e)
        return go

    def function(self, name):
        ts, res = self.sigs[name]
        self.gone, self.hot = set(), None; ps = [self.name('p') for _ in ts]; vs = list(zip(ts, ps))
        first = self.value(res, vs, 9) if res else ('', lambda e: None)
        def stop(e):
            if e['d'] <= 0: raise Leave('return', first[1](e))
        text, body = self.block(vs, 0, 1, res, self.r.randint(2, 6))
        last = self.value(res, vs) if res else None
        lines = [f'    if d <= 0 {{ return{" " if res else ""}{first[0]} }}'] + text + ([f'    return {last[0]}'] if last else [])
        self.fns[name] = (ps, self.do([stop, body]), last[1] if last else None)
        types = {'L': self.type}
        head = ', '.join(f'{p}: {types.get(t, t)}' for p, t in zip(ps, ts))
        self.fns[name] += (f'fn {name}({head}{", " if ps else ""}d: int){" -> " + types.get(res, res) if res else ""} {{\n' + '\n'.join(lines) + '\n}',)
        self.fns[name], self.text = self.fns[name][:3], getattr(self, 'text', []) + [self.fns[name][3]]

    def block(self, vs, loops, depth, res, count):
        """count statements; vs grows with what they declare. res: what the function returns, None in main"""
        vs = list(vs) if loops or depth > 1 else vs; text, acts = [], []
        for _ in range(count):
            t, a = self.statement(vs, loops, depth, res)
            text += t; acts.append(a)
        return text, self.do(acts)

    def statement(self, vs, loops, depth, res):
        r = self.r; k = r.random(); pad = '    ' * max(depth, 1); own = self.lists(vs); objs = [(t, n) for t, n in vs if t in self.structs]
        self.loops = loops
        inner = lambda n=2: self.block(list(vs), loops, max(depth, 1) + 1, res, r.randint(1, n))
        def bind(n, f):
            self.level.setdefault(n, loops); self.gone.discard(n)
            def go(e): e[n] = f(e)
            return go
        if k < .16 or not own:
            n = self.name('v'); x = self.value('L', vs); vs.append(('L', n)); return [f'{pad}let {n}: {self.type} = {x[0]}'], bind(n, x[1])
        if k < .34:
            t = r.choice(list(self.structs)); n = self.name('s'); x = self.make(t, vs, 0); vs.append((t, n)); to = bind(n, x[1])
            if r.random() < .5: return [f'{pad}let {n} = {x[0]}'], to
            def both(e): to(e); self.all[t].append(e[n])  # printed at the end
            return [f'{pad}let {n} = {x[0]}', f'{pad}all{t}.append({n})'], both
        if k < .42: n = r.choice(own); x = self.value('L', vs); return [f'{pad}{n} = {x[0]}'], bind(n, x[1])
        if k < .6:  # a change, often of so many elements that the list moves
            m, c = r.choice([1, 1, 3, 9]), r.randint(0, 99)
            if self.hot in own and r.random() < .6: n = self.hot; m = 9; p, get = n, lambda e: e[n]
            elif objs and r.random() < .5: t, n = r.choice(objs); f = r.choice(self.structs[t]); p, get = f'{n}.{f}', lambda e: e[n].f[f]
            else: n = r.choice(own); p, get = n, lambda e: e[n]
            less = self.mode != 'list' and r.random() < .3
            def push(e):
                l = get(e); self.tick(m)
                if self.mode == 'list': l.extend([c] * m)
                elif less: [l.pop(q, None) for q in range(m)]
                else: l.update((c + q, q if self.mode == 'map' else None) for q in range(m))
            what = f'{p}.append({c})' if self.mode == 'list' else (f'{p}.pop(q, 0)' if self.mode == 'map' else f'{p}.discard(q)') if less else f'{p}[{c} + q] = q' if self.mode == 'map' else f'{p}.add({c} + q)'
            return [f'{pad}for {"_" if self.mode == "list" else "q"} in range({m}) {{ {what} }}'], push
        if k < .7:
            t, n = ('L', self.hot) if self.hot in own and r.random() < .4 else r.choice([v for v in vs if v[0] != 'I' and v[1] not in self.gone])
            def show(e): x = e[n]; self.tick(len(self.out) > 300 and 9999); self.out.append(self.show(x))
            return [f'{pad}print({n})'], show
        if k < .74 and objs:
            t, n = r.choice(objs); return [f'{pad}all{t}.append({n})'], lambda e: self.all[t].append(e[n])
        if k < .79:
            f = r.choice(list(self.sigs)); x = self.call(f, vs)
            if self.sigs[f][1]: n = self.name('r'); vs.append((self.sigs[f][1], n)); return [f'{pad}let {n} = {x[0]}'], bind(n, x[1])
            return [pad + x[0]], x[1]
        if depth > 3: return [f'{pad}count += 1'], lambda e: None
        c = self.cond(vs)
        if k < .87:
            before = set(self.gone); a = inner(); end = r.random(); tail, leave = [], None
            if loops and end < .4: how = r.choice(['break', 'continue']); tail, leave = [f'{pad}    {how}'], Leave(how)
            elif res is not None and end < .6:
                x = self.value(res, vs) if res else ('', lambda e: None); tail = [f'{pad}    return {x[0]}'.rstrip()]
                def leave(e): raise Leave('return', x[1](e))
            elif end < .7: tail, leave = [f'{pad}    fail("stop")'], Leave('fail')
            after = before if tail else self.gone; self.gone = set(before); b = inner(1); self.gone |= after
            def go(e):
                if c[1](e):
                    a[1](e)
                    if isinstance(leave, Leave): raise Leave(leave.how)
                    if leave: leave(e)
                else: b[1](e)
            return [f'{pad}if {c[0]} {{'] + a[0] + tail + [f'{pad}}} else {{'] + b[0] + [f'{pad}}}'], go
        if k < .95:
            i = self.name('i'); m = r.randint(1, 4); each = r.random() < .3; l = r.choice(own)
            body = self.block(vs + [('I', i)], loops + 1, max(depth, 1) + 1, res, r.randint(1, 4)); self.loops = loops
            def go(e):
                xs = list(e[l]) if each else range(m)
                for x in xs:
                    e[i] = x
                    try: body[1](e)
                    except Leave as y:
                        if y.how == 'break': break
                        if y.how != 'continue': raise
            return [f'{pad}for {i} in {l + ".copy()" if each else f"range({m})"} {{'] + body[0] + [f'{pad}}}'], go
        if k < .98: return self.again(vs, loops, max(depth, 1), res, r.choice(own))
        a, b = inner(3), inner(2)
        def go(e):
            try: a[1](e)
            except Leave as x:
                if x.how != 'fail': raise
                b[1](e)
        return [f'{pad}try {{'] + a[0] + [f'{pad}}} catch _ {{'] + b[0] + [f'{pad}}}'], go

    def again(self, vs, loops, depth, res, v):
        """a loop that tries once more after an error: the constructor gets the same variable again"""
        r = self.r; pad = '    ' * depth; t = r.choice(list(self.structs)); n, i = self.name('s'), self.name('i'); m, k = r.randint(2, 4), r.randint(0, 99)
        self.loops = loops + 1; near = vs + [('I', i)]
        at = r.randrange(len(self.structs[t])); a = [(v, lambda e: e[v]) if j == at else self.value('L', [], 9) for j in range(len(self.structs[t]))]
        some = lambda: self.block(near, loops + 1, depth + 2, res, r.randint(0, 2))
        a0 = some(); self.gone.discard(v); self.hot = v; a1, c, a2 = some(), self.cond(near), some(); new = r.random() < .4  # a new list for the next round, if nothing failed
        self.loops = loops
        if r.random() < .5: self.gone.add(v)
        def body(e):
            a0[1](e); s = S(t, dict(zip(self.structs[t], [x[1](e) for x in a]))); self.all[t].append(s); a1[1](e)
            if c[1](e): raise Leave('fail')
            if new: e[v] = self.new([k])[1]
        def go(e):
            for x in range(m):
                e[i] = x; self.tick()
                try:
                    try: body(e)
                    except Leave as y:
                        if y.how != 'fail': raise
                        a2[1](e)
                except Leave as y:
                    if y.how == 'break': break
                    if y.how != 'continue': raise
        q = pad + '        '
        return ([f'{pad}for {i} in range({m}) {{', f'{pad}    try {{'] + a0[0] + [f'{q}all{t}.append({t}({", ".join(x[0] for x in a)}))'] + a1[0]
                + [f'{q}if {c[0]} {{ fail("again") }}'] + ([f'{q}{v} = {self.new([k])[0]}'] if new else []) + [f'{pad}    }} catch _ {{'] + a2[0] + [f'{pad}    }}', f'{pad}}}']), go

    def show(self, x):
        if not isinstance(x, S): return str(x) if self.mode != 'set' else '{' + ', '.join(map(str, x)) + '}' if x else 'set()'
        return x.k + '(' + ', '.join([f'{f}={self.show(v)}' for f, v in x.f.items()] + (["note='n'"] if self.heavy[x.k] else [])) + ')'

    def program(self):
        self.steps, self.out, self.all = 0, [], {k: [] for k in self.structs}
        end = ''
        try: self.main[1]({'xs': self.new([1, 2, 3])[1], 'd': 3})
        except Leave as x: end = x.how
        for k, xs in self.all.items(): self.out += [self.show(x) for x in xs]
        head = [f'struct {k} {{ ' + ', '.join([f'{f}: {self.type}' for f in fs] + (['note: str = "n"'] if self.heavy[k] else [])) + ' }' for k, fs in self.structs.items()]
        head += [f'fn new{k}({", ".join(f"{f}: {self.type}" for f in fs)}) -> {k} {{ return {k}({", ".join(fs)}) }}' for k, fs in self.structs.items()]
        head += [f'fn or{k}{len(xs)}({", ".join(f"{f}: {self.type}" for f in fs)}, fresh: bool) -> {k} {{\n    if fresh {{ {fs[0]} = {self.new(xs)[0]} }}\n    return {k}({", ".join(fs)})\n}}' for k, fs in self.structs.items() for xs in ([], [5, 6])]
        head += [f'let all{k}: [{k}] = []' for k in self.structs] + ['let count = 0'] + self.text
        tail = [f'    for x in all{k} {{ print(x) }}' for k in self.structs]
        body = ['fn work() {', f'    let xs = {self.new([1, 2, 3])[0]}', '    let d = 3'] + self.main[0] + ['}', 'fn main() {', '    try { work() } catch _ {}'] + tail + ['}', '']
        return '\n'.join(head + body), ''.join(x + '\n' for x in self.out)


def program(seed):
    k = 0
    while True:  # one that ends soon and prints something
        try: return Gen(seed * 1000 + k).program()
        except (TooLong, RecursionError): k += 1


if __name__ == '__main__': randrun.main(program, r'call void @"?(?:list|map)_put"?\(', 'lists, maps or sets that were moved into structs')
