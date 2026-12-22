#!/usr/bin/env python3
"""Random programs in which methods of parts of a row change that row, others, and themselves, against the same programs in Python.
usage: nested.py ZC RT [PROGRAMS [SEED]] [--target darwin/arm64] [--stress N]
There are always changes inside of changes: r.box.m3(r, s) changes r.no, calls s.box.m1(s, r), which changes r.name to one that is
taken, and catches that; replaces r.box while a method of it runs; then goes on with self. In Python all of that is ordinary,
but for one rule: what is put into a row is a copy (put), also self and what a method has in a variable. A list that a method gives
to self is its own until the method ends, then it is the row's (call); the variable out has some of them still."""
import argparse, os, random, subprocess, sys, tempfile

ZEPTO = '''table Row {
    name: str unique
    no: int = 0
    log: [str] = []
    by: {str: int} = {}
    box: Box = Box()
    boxes: [Box] = []
    maybe: Box? = none
    past: [Box] = []
    kept: {str: Box} = {}
    lists: [[int]] = []
    two: (int, Box) = (0, Box())
}

let out: [[int]] = []

fn text(b: Box) -> str {
    return f"{b.n} {b.k} {b.xs} {b.m}"
}

fn show(r: Row) {
    print(r.name, r.no, r.log, r.by, text(r.box), [text(b) for b in r.boxes], text(r.maybe!))
    print(r.lists, [text(b) for b in r.past], [f"{k}: {text(b)}" for k, b in r.kept.items()], r.two.0, text(r.two.1))
}

fn found(name: str) -> int {
    let r = Row.find(name=name)
    if r != none { return r.id }
    return 0
}

fn new(name: str) -> Row {
    return Row.add(name=name, boxes=[Box(), Box(n=1)], maybe=Box(n=2))
}

'''
PYTHON = '''import copy
put = copy.deepcopy
class Fail(Exception): pass
class Row: pass
rows, out = [], []
def lists(r): # where they are: (an object, how to put another one there)
    for b in [r.box, *r.boxes, r.maybe, *r.past, *r.kept.values(), r.two[1]]:
        yield b.xs, lambda v, b=b: setattr(b, "xs", v)
        for k in b.m: yield b.m[k], lambda v, b=b, k=k: b.m.__setitem__(k, v)
def call(r, f):
    r.open += 1
    before = [x for x, _ in lists(r)] if r.open > 1 else []
    try: f()
    finally:
        r.open -= 1
        for x, to in list(lists(r)):
            if not any(x is y for y in before): to(list(x))
def name(r, v):
    if any(o is not r and o.name == v for o in rows): raise Fail()
    r.name = v
def few(b, k):
    if k > 9: raise Fail()
    b.k = k
def text(b): return f"{b.n} {b.k} {b.xs} {b.m}"
def show(r):
    print(r.name, r.no, r.log, r.by, text(r.box), [text(b) for b in r.boxes], text(r.maybe))
    print(r.lists, [text(b) for b in r.past], [f"{k}: {text(b)}" for k, b in r.kept.items()], r.two[0], text(r.two[1]))
def found(v): return next((r.id for r in rows if r.name == v), 0)
def new(v):
    r = Row(); r.id = len(rows) + 1; r.open = 0; r.name = v; r.no = 0; r.log = []; r.by = {}; r.box = Box(); r.boxes = [Box(), Box(1)]; r.maybe = Box(2)
    r.past = []; r.kept = {}; r.lists = []; r.two = (0, Box())
    rows.append(r); return r
'''
READS = "--reads" in sys.argv # also methods that change the row, but nothing of self: needs a compiler that opens the row for them
METHODS, NAMES = 6, ["a", "b", "c", "d", "e"]

class Gen:
    def __init__(self, seed): self.r, self.z, self.p, self.k = random.Random(seed), [], [], 0
    def out(self, deep, z, p=None): self.z.append("    " * deep + z), self.p.append("    " * deep + (z if p is None else p))
    def part(self, r):
        k = self.r.randrange(5)
        return (f"{r}.box",) * 2 if k < 3 else (f"{r}.boxes[{self.r.randrange(2)}]",) * 2 if k < 4 else (f"{r}.maybe!", f"{r}.maybe")
    def call(self, deep, m, rows): # a method with a lower number, so that it ends
        a, b, (z, p) = self.r.choice(rows), self.r.choice(rows), self.part(self.r.choice(rows))
        if deep > 1 and self.r.random() < .3: z = p = "self"
        self.out(deep, f"{z}.m{m}({a}, {b})", f"{p}.m{m}({a}, {b})" if p == "self" else f"call({p.split('.')[0]}, lambda: {p}.m{m}({a}, {b}))")
    def statement(self, deep, m, tries=2):
        r, k, n = self.r.choice("rs"), self.r.random(), self.r.randrange(1, 9)
        if k < .20: self.out(deep, f"self.n += {n}")
        elif k < .28: self.out(deep, f"self.xs.append(self.n + {n})")
        elif k < .34: self.out(deep, f'self.m["k{n % 3}"] = [self.n, {r}.no]')
        elif k < .37: self.out(deep, f'self.m.pop("k{n % 3}", [])')
        elif k < .40 and tries: self.loop(deep, r, n)
        elif k < .46: self.out(deep, f"{r}.no += {n}")
        elif k < .52: self.out(deep, f'{r}.log.append(f"{n} {{self.n}} {{{r}.no}}")')
        elif k < .57: self.out(deep, f'{r}.by["k{n % 3}"] = self.n')
        elif k < .62: self.out(deep, f"{r}.box.n += {n}")
        elif k < .65: self.out(deep, f"{r}.box = Box(n={n * 100})", f"{r}.box = Box({n * 100})")
        elif k < .67: self.out(deep, f"{r}.boxes.append(Box(n={n}))", f"{r}.boxes.append(Box({n}))")
        elif k < .68: self.out(deep, f"ys.append({n})")
        elif k < .69: self.out(deep, "out.append(ys)")
        elif k < .71: self.out(deep, "self.xs = ys" if n < 6 else f'self.m["k{n % 3}"] = ys')
        elif k < .72: self.out(deep, f"if len(out) > 0 {{ out[len(out) - 1].append({n}) }}", f"if out: out[-1].append({n})")
        elif k < .80: self.put(deep, r, n)
        elif k < .82: z, p = self.part(r); self.out(deep, f"{z}.k = {n}", f"few({p}, {n})")
        elif k < .83: v = self.r.choice(NAMES); self.out(deep, f'print(found("{v}"), self.n, {r}.box.n)')
        elif k < .84 and m: self.out(deep, "if self.n > 5000 { return }", "if self.n > 5000: return")
        elif k < .92 and m: self.call(deep, self.r.randrange(m), "rs")
        elif tries:
            self.out(deep, "try {", "try:")
            for _ in range(self.r.randrange(3)): self.statement(deep + 1, m, tries - 1)
            v = self.r.choice(NAMES)
            if self.r.random() < .5: self.out(deep + 1, f'{r}.name = "{v}"', f'name({r}, "{v}")')
            elif self.r.random() < .5: z, p = self.part(r); self.out(deep + 1, f"{z}.k = {n + 5}", f"few({p}, {n + 5})") # refused from 10 on
            elif self.r.random() < .5: self.out(deep + 1, 'fail("no")', "raise Fail()")
            else: self.out(deep + 1, f"{r}.box.xs[99] = self.n", "raise Fail()") # fails in the middle of a change
            self.out(deep, "} catch e {", "except Fail:")
            self.statement(deep + 1, m, 0)
            self.out(deep, "}", "")
        else: self.out(deep, f"self.n += {n}")
    def loop(self, deep, r, n): # it goes on in the right place whatever becomes of the changes in it
        z, p = self.part(r)
        for i in range(self.r.choice((0, 4, 20))): self.out(deep, f'self.m["k{i}"] = [{n}]')
        for i in range(self.r.randrange(3)): self.out(deep, f'self.m.pop("k{i * n}", [])')
        self.out(deep, "for key in self.m {", "for key in self.m:")
        self.out(deep + 1, "self.n += len(self.m[key])")
        self.out(deep + 1, "try {", "try:")
        if n < 3: self.out(deep + 2, f"{r}.log.append(key)")
        if n < 6: self.out(deep + 2, f"{z}.bad()", f"call({r}, {p}.bad)")
        else: self.out(deep + 2, f"{z}.k = {n + 5}", f"few({p}, {n + 5})")
        self.out(deep + 1, "} catch e {", "except Fail:")
        self.out(deep + 2, "print(key, self.n)")
        self.out(deep + 1, "}", "")
        self.out(deep, "}", "")
    def put(self, deep, r, n):
        k = self.r.randrange(9)
        if k == 0: self.out(deep, f"{r}.past.append(self)", f"{r}.past.append(put(self))")
        elif k == 1: self.out(deep, f'{r}.kept["k{n % 3}"] = self', f'{r}.kept["k{n % 3}"] = put(self)')
        elif k == 2: self.out(deep, f"{r}.lists.append(ys)", f"{r}.lists.append(put(ys))")
        elif k == 3: self.out(deep, f"{r}.lists.append(self.xs)", f"{r}.lists.append(put(self.xs))")
        elif k == 4: self.out(deep, f"{r}.two = ({n}, self)", f"{r}.two = ({n}, put(self))")
        elif k == 5: self.out(deep, f"{r}.box = self", f"{r}.box = self if {r}.box is self else put(self)") # its own part stays where it is
        elif k == 6: self.out(deep, f"{r}.boxes.append(self)", f"{r}.boxes.append(put(self))")
        elif k == 7: self.out(deep, f'{r}.box.m["k{n % 3}"] = ys', f'{r}.box.m["k{n % 3}"] = put(ys)')
        else: self.out(deep, f"if len({r}.past) > 0 {{ {r}.past[0].xs.append({n}) }}", f"if {r}.past: {r}.past[0].xs.append({n})")
        if self.r.random() < .8: self.out(deep, f"ys.append({n})" if k in (2, 7) else f"self.xs.append({n})" if k == 3 or n < 4 else f"self.n += {n}") # it must not follow
    def program(self):
        self.out(0, "struct Box {", "class Box:")
        self.z += ["    n: int = 0", "    k: int(0..9) = 0", "    xs: [int] = []", "    m: {str: [int]} = {}"]
        self.p += ["    def __init__(self, n=0): self.n, self.k, self.xs, self.m = n, 0, [], {}"]
        for m in range(METHODS):
            self.out(1, f"fn m{m}(self, r: Row, s: Row) {{", f"def m{m}(self, r, s):")
            if not READS: self.out(2, f"self.n += {m + 1}")
            self.out(2, f"let ys = [{m}]", f"ys = [{m}]")
            for _ in range(self.r.randrange(2, 6)): self.statement(2, m)
            self.out(1, "}", "")
        self.z += ["    fn bad(self) {", '        self.m.pop("k1", [])', '        self.m["k2"] = [0]', '        self.m["k9"] = self.xs', "        self.xs.append(0)", "        self.n += 1", "        self.k = 50", "    }"]
        self.p += ["    def bad(self): raise Fail()"]
        self.out(0, "}\n", "")
        self.z.append(ZEPTO), self.p.append(PYTHON)
        self.out(0, "fn main() {", "def main():")
        for v in "abc": self.out(1, f'let {v} = new("{v}")', f'{v} = new("{v}")')
        for _ in range(14):
            self.call(1, self.r.randrange(METHODS), "abc")
            for v in "abc": self.out(1, f"show({v})")
            self.out(1, "print([found(x) for x in %s])" % str(NAMES).replace("'", '"'))
        self.out(0, "}", "main()")
        return "\n".join(self.z) + "\n", "\n".join(self.p) + "\n"

def main():
    a = argparse.ArgumentParser(); a.add_argument("zc"), a.add_argument("rt"), a.add_argument("n", type=int, nargs="?", default=100), a.add_argument("seed", type=int, nargs="?", default=1)
    a.add_argument("--target", default="darwin/arm64" if sys.platform == "darwin" else "linux/arm64"), a.add_argument("--stress", type=int, default=0), a.add_argument("--reads", action="store_true")
    a = a.parse_args(); bad = 0; lines = 0; env = dict(os.environ, STRESS=str(a.stress))
    with tempfile.TemporaryDirectory() as d:
        for seed in range(a.seed, a.seed + a.n):
            z, p = Gen(seed).program()
            open(f"{d}/p.zepto", "w").write(z), open(f"{d}/p.py", "w").write(p)
            want = subprocess.run([sys.executable, f"{d}/p.py"], capture_output=True, text=True, timeout=30)
            if want.returncode: print(f"seed {seed}: python: {want.stderr[-300:]}"); bad += 1; continue
            c = subprocess.run([a.zc, "build", f"{d}/p.zepto", "-o", f"{d}/p", "--target", a.target, "--rt", a.rt], capture_output=True, text=True, timeout=60)
            if c.returncode: print(f"seed {seed}: not compiled: {(c.stdout + c.stderr)[:400]}"); bad += 1; continue
            got = subprocess.run([f"{d}/p"], capture_output=True, text=True, timeout=60, env=env)
            lines += want.stdout.count("\n")
            if got.returncode or got.stdout != want.stdout:
                x, y = got.stdout.split("\n"), want.stdout.split("\n")
                i = next((i for i in range(min(len(x), len(y))) if x[i] != y[i]), min(len(x), len(y)) - 1)
                print(f"seed {seed}: line {i + 1}, exit {got.returncode} {got.stderr[-200:]}\n   zepto  {x[i][:300]}\n   python {y[i][:300]}"); bad += 1
                if bad == 1: open(os.environ.get("KEEP", d) + "/bad.zepto", "w").write(z), open(os.environ.get("KEEP", d) + "/bad.py", "w").write(p)
                if bad > 5: break
    print(f"{a.n} programs, {lines} lines: " + ("NESTED OK" if not bad else f"{bad} DIFFER")); sys.exit(bad != 0)

main()
