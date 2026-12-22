#!/usr/bin/env python3
"""Random programs in which lists have several names: in variables, in fields of structs, in lists, in function values. A
list may lie inside a struct (selfgen/embed.zepto) only if no program can notice it: a change through one name is seen
through every other. The model here keeps the lists as Python objects and knows what must be printed.
usage: aliasrand.py ZC RTDIR [SEED] [PROGRAMS] [all]     ZC a compiler for this Mac, RTDIR its native/rt; all: --release too
Prints how many lists were put into structs, so that a run that tests nothing is seen."""
import os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
zc, rt = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
count = int(sys.argv[4]) if len(sys.argv) > 4 else 100
both = 'all' in sys.argv


class Gen:
    """Makes a program and runs it at the same time: every value is held as a Python object beside its text."""

    def __init__(self, seed):
        self.r = r = random.Random(seed)
        self.out, self.expect, self.n = [], [], 0
        # what this program does at all: the fewer kinds of trouble, the more lists lie inside structs
        self.kinds = [k for k in ('assign', 'copy', 'alias_arg', 'keep', 'lambda', 'json', 'swap') if r.random() < 0.18]
        self.structs = []
        for i in range(r.randint(1, 3)):
            fields = [(f'f{j}', r.choice(['[int]', '[int]', '[str]', 'int', 'str', '[bool]'] + ([f'[S{i - 1}]', f'S{i - 1}'] if i else []))) for j in range(r.randint(1, 5))]
            self.structs.append((f'S{i}', fields))
        self.vars = [{}]  # scopes: name -> (type, value)

    def name(self, p='v'):
        self.n += 1
        return f'{p}{self.n}'

    def pick(self, t):
        c = [(n, v) for s in self.vars for n, (u, v) in s.items() if u == t]
        return self.r.choice(c) if c else None

    def scalar(self, t):
        r = self.r
        if t == 'int': v = r.randint(0, 99); return str(v), v
        if t == 'str': v = r.choice(['a', 'bc', '', 'zepto', 'é']); return f'"{v}"', v
        v = r.random() < 0.5; return str(v).lower(), v

    def value(self, t, depth=0):
        """text and object of a value that nobody else has, or, for structs, perhaps another name"""
        r = self.r
        if t in ('int', 'str', 'bool'):
            return self.scalar(t)
        if t[0] == '[':
            e = t[1:-1]
            k = r.random()
            old = self.pick(t)
            if k < 0.25: return '[]', []
            if old and k < 0.35: return f'{old[0]}[:]', list(old[1])
            if old and k < 0.45: return f'{old[0]}.copy()', list(old[1])
            if old and k < 0.5: return f'({old[0]} + {old[0]})', old[1] + old[1]
            if old and k < 0.55 and e != 'bool' and e[0] != 'S': return f'[x for x in {old[0]}]', list(old[1])
            if old and k < 0.6 and e in ('int', 'str'): return f'sorted({old[0]})', sorted(old[1], key=lambda x: x.encode() if e == 'str' else x)
            if old and k < 0.63: return f'reversed({old[0]})', old[1][::-1]
            if e == 'int' and k < 0.66: n = r.randint(0, 9); return f'range({n})' if r.random() < 0 else f'[x * 2 for x in range({n})]', [x * 2 for x in range(n)]
            if e == 'str' and k < 0.7: return '"a b  c".split()', ['a', 'b', 'c']
            if e == 'str' and k < 0.73: return '"a,b,,c".split(",")', ['a', 'b', '', 'c']
            if e == 'int' and k < 0.7: return '[7] * 3', [7] * 3
            if k < 0.8 and self.r.random() < 0.5 and depth < 2:
                a, b = self.value(t, depth + 1), self.value(t, depth + 1); c = r.random() < 0.5
                return f'(if {str(c).lower()} {{ {a[0]} }} else {{ {b[0]} }})', a[1] if c else b[1]
            xs = [self.value(e, depth + 1) for _ in range(r.randint(1, 3 if e[0] != 'S' else 2))]
            return '[' + ', '.join(x[0] for x in xs) + ']', [x[1] for x in xs]
        old = self.pick(t)
        if old and r.random() < 0.4: return old[0], old[1]
        return self.make(t, depth + 1)

    def make(self, t, depth=0):
        fields = dict(self.structs)[t]
        o, args = Obj(t), []
        named = self.r.random() < 0.3
        for f, u in fields:
            old = self.pick(u) if u[0] == '[' and 'alias_arg' in self.kinds and self.r.random() < 0.4 else None
            x = (old[0], old[1]) if old else self.value(u, depth)
            args.append((f, x[0])); setattr(o, f, x[1])
        return f'{t}(' + ', '.join(f'{f}={x}' if named else x for f, x in args) + ')', o

    def emit(self, line, depth): self.out.append('    ' * depth + line)

    def paths(self, t):
        """every way to a list or struct of type t: variables, fields of variables"""
        out = []
        for s in self.vars:
            for n, (u, v) in s.items():
                if u == t: out.append((n, v, None))
                if u[0] == 'S':
                    for f, w in dict(self.structs)[u]:
                        if w == t: out.append((f'{n}.{f}', getattr(v, f), (v, f)))
                        if w[0] == 'S':
                            for g, x in dict(self.structs)[w]:
                                if x == t: out.append((f'{n}.{f}.{g}', getattr(getattr(v, f), g), (getattr(v, f), g)))
        return out

    def show(self, x, t):
        if t == 'int': return str(x)
        if t == 'str': return repr(x)
        if t == 'bool': return str(x).lower()
        if t[0] == '[': return '[' + ', '.join(self.show(y, t[1:-1]) for y in x) + ']'
        return t + '(' + ', '.join(f'{f}={self.show(getattr(x, f), u)}' for f, u in dict(self.structs)[t]) + ')'

    def statement(self, depth):
        r = self.r
        lists = sorted({u for _, fs in self.structs for _, u in fs if u[0] == '['}) or ['[int]']
        k = r.random()
        if k < 0.2:
            t = r.choice(self.structs)[0]; n = self.name(); x = self.make(t); self.emit(f'let {n} = {x[0]}', depth); self.vars[-1][n] = (t, x[1])
        elif k < 0.3:
            t = r.choice(lists); n = self.name(); x = self.value(t); self.emit(f'let {n}: {t} = {x[0]}', depth); self.vars[-1][n] = (t, x[1])
        elif k < 0.42:  # a second name of a list or a struct
            t = r.choice(lists + [s for s, _ in self.structs]); p = self.paths(t)
            if p: a = r.choice(p); n = self.name(); self.emit(f'let {n} = {a[0]}', depth); self.vars[-1][n] = (t, a[1])
        elif k < 0.8:  # a change
            t = r.choice(lists); p = self.paths(t)
            if not p: return
            a, v, _ = r.choice(p); e = t[1:-1]; c = r.random()
            if c < 0.45 or not v: x = self.value(e, 1); self.emit(f'{a}.append({x[0]})', depth); v.append(x[1])
            elif c < 0.55: i = r.randrange(len(v)); x = self.value(e, 1); self.emit(f'{a}[{i}] = {x[0]}', depth); v[i] = x[1]
            elif c < 0.62: self.emit(f'{a}.pop()', depth); v.pop()
            elif c < 0.7: self.emit(f'{a}.pop(0)', depth); v.pop(0)
            elif c < 0.75: self.emit(f'{a}.clear()', depth); v.clear()
            elif c < 0.8: self.emit(f'{a}.reverse()', depth); v.reverse()
            elif c < 0.9: x = self.value(t, 1); self.emit(f'{a} += {x[0]}', depth); v.extend(list(x[1]))
            elif c < 0.95: n = r.randint(1, 40); x = self.value(e, 3); self.emit(f'for i in range({n}) {{ {a}.append({x[0]}) }}', depth) if x[1].__class__ in (int, str, bool) and '(' not in x[0] else None; v.extend([x[1]] * n) if x[1].__class__ in (int, str, bool) and '(' not in x[0] else None
            else: self.emit(f'{a}.insert(0, {a}[{len(v) - 1}])', depth); v.insert(0, v[-1])
        elif k < 0.84 and 'assign' in self.kinds:
            t = r.choice(lists); p = [q for q in self.paths(t) if q[2]]
            if p: a, v, (o, f) = r.choice(p); x = self.pick(t) or self.value(t); self.emit(f'{a} = {x[0]}', depth); setattr(o, f, x[1])
        elif k < 0.87 and 'swap' in self.kinds:
            t = r.choice(lists); p = [q for q in self.paths(t) if q[2]]
            if len(p) > 1:
                a, b = r.sample(p, 2)
                if a[2][0] is not b[2][0] or a[2][1] != b[2][1]:
                    self.emit(f'{a[0]}, {b[0]} = {b[0]}, {a[0]}', depth); x, y = getattr(*a[2]), getattr(*b[2]); setattr(*a[2], y); setattr(*b[2], x)
        elif k < 0.9 and 'copy' in self.kinds:
            t = r.choice(self.structs)[0]; p = self.paths(t)
            if p:
                a = r.choice(p); n = self.name(); o = Obj(t)
                for f, _ in dict(self.structs)[t]: setattr(o, f, getattr(a[1], f))
                self.emit(f'let {n} = {a[0]}.copy()', depth); self.vars[-1][n] = (t, o)
        elif k < 0.95:
            c = self.name('g'); t = r.choice(self.structs)[0]; p = self.pick(t)
            if p:
                fs = [f for f, u in dict(self.structs)[t] if u == '[int]']
                if fs: f = r.choice(fs); self.emit(f'grow{t}_{f}({p[0]}, {self.n})', depth); getattr(p[1], f).append(self.n)
        else: self.show_all(depth)

    def show_all(self, depth):
        for s in self.vars:
            for n, (t, v) in s.items():
                self.emit(f'print({n})', depth); self.expect.append(self.show(v, t) if t != 'str' else v)

    def program(self):
        for _ in range(self.r.randint(8, 40)):
            self.statement(1)
        self.show_all(1)
        head = []
        for s, fs in self.structs:
            head.append(f'struct {s} {{ ' + ', '.join(f'{f}: {t}' for f, t in fs) + ' }')
            for f, t in fs:
                if t == '[int]': head.append(f'fn grow{s}_{f}(s: {s}, n: int) {{ let l = s.{f}\n    l.append(n) }}')
        return '\n'.join(head + ['fn main() {'] + self.out + ['}', '']), ''.join(x + '\n' for x in self.expect)


class Obj:
    def __init__(self, t): self.t = t


def run(s):
    text, want = Gen(s).program()
    p = f'{tmp}/{s}'
    open(p + '.zepto', 'w').write(text)
    args = ['--target', 'darwin/arm64', '--rt', rt + '/rt_arm64.elf', '--tls', rt + '/tls_arm64.elf']
    q = subprocess.run([zc, 'build', p + '.zepto', '-o', p + '.out'] + args, capture_output=True, text=True)
    if q.returncode: return s, 'not built: ' + (q.stderr + q.stdout)[:300], 0
    ll = subprocess.run([zc, 'build', '--release', p + '.zepto', '-o', p + '.ll'] + args[:4], capture_output=True, text=True)
    n = sum('call void @"list_put' in l for l in open(p + '.ll')) if ll.returncode == 0 else 0
    got = {'ordinary': subprocess.run([p + '.out'], capture_output=True, text=True, timeout=20)}
    if both:
        lib = f'{tmp}/lib'
        q = subprocess.run(['sh', f'{lib}/llvm.sh', 'build', p + '.zepto', p + '.rel', 'darwin/arm64'], capture_output=True, text=True)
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
    bad = inside = some = 0
    with ThreadPoolExecutor(3) as ex:
        for s, why, n in ex.map(run, range(seed, seed + count)):
            inside += n; some += n > 0
            if why:
                bad += 1
                if bad < 4: print(f'seed {s}: {why}')
print(f'{count} programs from seed {seed}, {some} with lists inside structs ({inside} places), {bad} wrong')
sys.exit(bad > 0)
