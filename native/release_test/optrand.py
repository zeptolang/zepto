#!/usr/bin/env python3
"""Random programs for the check mode of llgen.go: optional lists, strings, maps and structs that are tested inside of
loops, nested loops, break and continue, values that change on one path only. Few of them call anything in their loops,
because only such loops are changed by the optimizer.
usage: optrand.py zepto DIR FILES [SEED]      writes DIR/optSEED-N.zepto, 20 functions each; functions that the checker
refuses (a value that is not known to be there) are left out."""
import os, random, re, subprocess, sys

OPTS = ['[int]?', 'str?', '[str]?', '[[int]]?', '{str: int}?', 'Rec?', '[Rec]?', 'int?']
GIVE = {'[int]?': ['[3, 1, 2]', '[7]', '[1, 2, 3, 4, 5, 6]'], 'str?': ['"abc"', '"x"', '"hello world"'], '[str]?': ['["a", "bcd"]', '[""]'],
        '[[int]]?': ['[[1, 2], [3]]', '[[4, 5, 6]]'], '{str: int}?': ['{"a": 1, "b": 2}', '{"k": 5}'], 'Rec?': ['Rec(1, [4, 5], none, "n", none)', 'Rec(2, [], [9], "mm", "t")'],
        '[Rec]?': ['[Rec(3, [1], [8, 9], "q", none), Rec(4, [], none, "", "uv")]'], 'int?': ['5', '-3']}

class Fn:
    def __init__(self, r, name):
        self.r, self.name, self.lines, self.depth, self.n, self.loops = r, name, [], 1, 0, 0
        self.vars = {}   # name -> type, with ? when it may be none here
        self.ints = ['n', 't']
        self.budget = r.randint(8, 22)

    def emit(self, s): self.lines.append('    ' * self.depth + s)
    def new(self, p='v'): self.n += 1; return f'{p}{self.n}'

    def int(self):
        r = self.r
        if r.random() < 0.3: return str(r.randint(0, 5))
        return r.choice(self.ints)

    def known(self, *types): return [v for v, t in self.vars.items() if t in types]

    def value(self):  # an int out of something that is there
        r = self.r; c = []
        for v, t in self.vars.items():
            if t in ('[int]', 'str', '[str]', '[[int]]', '[Rec]', '{str: int}'): c.append(f'len({v})')
            if t == '[int]': c += [f'(if {i} >= 0 and {i} < len({v}) {{ {v}[{i}] }} else {{ 1 }})' for i in [self.int()]]
            if t == 'str': c += [f'(if {i} >= 0 and {i} < len({v}) and {v}[{i}] == "b" {{ 2 }} else {{ 3 }})' for i in [self.int()]]
            if t == '[[int]]': c += [f'(if {i} >= 0 and {i} < len({v}) {{ len({v}[{i}]) }} else {{ 4 }})' for i in [self.int()]]
            if t == 'Rec': c += [f'{v}.id', f'len({v}.xs)', f'len({v}.name)']
            if t == '{str: int}': c.append(f'({v}.get("a") ?? 6)')
            if t == 'int': c.append(v)
        return r.choice(c) if c and r.random() < 0.8 else self.int()

    def test(self):
        r = self.r
        return r.choice([f'{self.int()} % {r.randint(2, 4)} == {r.randint(0, 2)}', f'{self.int()} > {self.int()}', f't % 2 == 0'])

    def scoped(self, f):
        saved, ints = dict(self.vars), list(self.ints)
        self.depth += 1; f(); self.depth -= 1
        self.vars, self.ints = saved, ints

    def opt(self):
        c = [v for v, t in self.vars.items() if t.endswith('?')]
        return self.r.choice(c) if c else None

    def stmts(self, k):
        for _ in range(k): self.stmt()

    def some(self): self.stmts(self.r.randint(1, 3))

    def stmt(self):
        r = self.r; self.budget -= 1
        if self.budget < 0 or self.depth > 6:
            return self.emit(f't += {self.value()}')
        k = r.randrange(20); o = self.opt()
        if k < 5 and o:  # tested here, used inside
            t = self.vars[o]
            def there():
                self.vars[o] = t[:-1]; self.emit(f't += {self.value()}'); self.some()
            extra = f' and {self.test()}' if r.random() < 0.3 else ''
            self.emit(f'if {o} != none{extra} {{'); self.scoped(there)
            if r.random() < 0.3: self.emit('} else {'); self.scoped(self.some)
            self.emit('}')
        elif k < 7 and o and self.loops:  # leave the round or the loop without it; from here on it is there
            self.emit(f'if {o} == none {{ t += 1; {r.choice(["continue", "break", "return t"])} }}')
            self.vars[o] = self.vars[o][:-1]
        elif k == 7 and o:
            self.emit(f'if {o} == none or {self.test()} {{'); self.scoped(self.some); self.emit('}')
        elif k < 11 and self.loops < 3:
            self.loops += 1
            j = self.new('i')
            m = r.randrange(5)
            ls = self.known('[int]', '[str]', '[[int]]', '[Rec]')
            def body():
                self.some()
                if r.random() < 0.3: self.emit(f'if {self.test()} {{ {r.choice(["break", "continue"])} }}')
                self.some()
            if m == 0 and ls:
                v = r.choice(ls); et = {'[int]': 'int', '[str]': 'str', '[[int]]': '[int]', '[Rec]': 'Rec'}[self.vars[v]]
                self.emit(f'for {j} in {v} {{')
                def each(): self.vars[j] = et; body()
                self.scoped(each)
            elif m == 1:
                self.emit(f'let {j} = 0'); self.emit(f'while {j} < {r.choice(["n", "4"])} {{')
                def rounds():
                    self.emit(f'{j} += 1'); self.ints.append(j); body()
                self.scoped(rounds)
            else:
                self.emit(f'for {j} in range({r.choice(["n", "3", "n + 1", "2, n"])}) {{')
                def counted(): self.ints.append(j); body()
                self.scoped(counted)
            self.emit('}')
            self.loops -= 1
        elif k < 13 and o:  # another value on one path only
            t = self.vars[o]
            self.emit(f'if {self.test()} {{ {o} = {r.choice(GIVE[t] + ["none"] * 2)} }}')
        elif k == 13 and o:
            v = self.new(); self.emit(f'let {v} = {o}'); self.vars[v] = self.vars[o]
        elif k == 14:
            t = r.choice(OPTS); v = self.new()
            self.emit(f'let {v}: {t} = {r.choice(GIVE[t] + ["none"] * 2)}'); self.vars[v] = t
        elif k == 15 and self.known('Rec'):
            v = self.new(); q = r.choice(self.known('Rec')); f, t = r.choice([('more', '[int]?'), ('tag', 'str?'), ('xs', '[int]'), ('name', 'str')])
            self.emit(f'let {v} = {q}.{f}'); self.vars[v] = t
        elif k == 16 and self.known('[int]'):
            v = r.choice(self.known('[int]'))
            self.emit(r.choice([f'{v}.append({self.int()})', f'if len({v}) > 1 {{ {v}[1] = {self.int()} }}', f'if len({v}) > 2 {{ {v}.pop() }}']))
        elif k == 19 and self.known('[int]'):  # an index that changes between two uses; may end the function with an error
            v, q = r.choice(self.known('[int]')), self.new('q')
            self.emit(f'let {q} = {r.randint(0, 1)}'); self.emit(f't += {v}[{q}]'); self.emit(f'{q} += {r.choice([1, 1, 2, 7])}')
            self.emit(r.choice([f't += {v}[{q}]', f'{v}[{q}] = t', f'if {v}[{q}] > 2 {{ t += {v}[{q}] }}'])); self.ints.append(q)
        elif k == 17 and o and self.vars[o] in ('[int]?', 'str?', '[str]?'):
            self.emit(f't += len({o} ?? {GIVE[self.vars[o]][0]})')
        elif k == 18 and self.known('[[int]]'):
            v = self.new(); self.emit(f'let {v} = {r.choice(self.known("[[int]]"))}[0]'); self.vars[v] = '[int]'
        else:
            self.emit(f't = (t * 3 + {self.value()}) % 100003')

    def text(self):
        ps = [(self.new('p'), self.r.choice(OPTS)) for _ in range(self.r.randint(1, 3))]
        self.vars = dict(ps); self.params = [t for _, t in ps]
        self.emit('let t = 0')
        while self.budget > 0: self.stmt()
        self.emit('return t')
        return f'fn {self.name}({", ".join(f"{n}: {t}" for n, t in ps)}, n: int) -> int {{\n' + '\n'.join(self.lines) + '\n}\n'

HEAD = 'struct Rec { id: int, xs: [int], more: [int]?, name: str, tag: str? }\n'

def main():
    zepto, out, files = os.path.abspath(sys.argv[1]), sys.argv[2], int(sys.argv[3]); seed = sys.argv[4] if len(sys.argv) > 4 else '1'
    os.makedirs(out, exist_ok=True); kept = dropped = 0
    for k in range(files):
        r = random.Random(f'{seed}/{k}'); fns = []
        for j in range(20):
            f = Fn(r, f'f{j}'); text = f.text()
            calls = []
            for _ in range(4):
                args = [r.choice(GIVE[t] + ['none'] * 2) for t in f.params]
                calls.append(f'{f.name}({", ".join(args)}, {r.randint(0, 6)})')
            fns.append((text, calls))
        path = f'{out}/opt{seed}-{k}.zepto'
        while True:
            text, at = HEAD, []
            for t, _ in fns:
                a = text.count('\n') + 1; text += t; at.append((a, text.count('\n')))
            text += 'fn main() {\n' + ''.join(f'    try {{ print("{c.split("(")[0]}", {c}) }} catch e {{ print(e) }}\n' for _, cs in fns for c in cs) + '}\n'
            open(path, 'w').write(text)
            p = subprocess.run([zepto, 'check', '--native', path], capture_output=True, text=True)
            if not p.returncode: break
            lines = {int(x) for x in re.findall(r':(\d+):\d+: error', p.stderr)}
            good = [f for f, (a, b) in zip(fns, at) if not any(a <= l <= b for l in lines)]
            if len(good) == len(fns) or not good: sys.exit(f'{path}: {p.stderr[:600]}')
            dropped += len(fns) - len(good); fns = good
        kept += len(fns)
    print(f'{files} files, {kept} functions, {dropped} refused by the checker')

main()
