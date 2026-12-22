#!/usr/bin/env python3
"""Random programs in which methods of parts of a row change that row, others, and themselves, against the same programs in Python.
usage: nested.py ZC RT [PROGRAMS [SEED]] [--target darwin/arm64] [--stress N]
There are always changes inside of changes: r.box.m3(r, s) changes r.no, calls s.box.m1(s, r), which changes r.name to one that is
taken, and catches that; replaces r.box while a method of it runs; then goes on with self. In Python all of that is ordinary."""
import argparse, os, random, subprocess, sys, tempfile

ZEPTO = '''table Row {
    name: str unique
    no: int = 0
    log: [str] = []
    by: {str: int} = {}
    box: Box = Box()
    boxes: [Box] = []
    maybe: Box? = none
}

fn show(r: Row) {
    print(r.name, r.no, r.log, r.by, r.box.n, r.box.xs, r.box.m, [(b.n, b.xs, b.m) for b in r.boxes], r.maybe!.n, r.maybe!.xs, r.maybe!.m)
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
PYTHON = '''class Fail(Exception): pass
class Row: pass
rows = []
def name(r, v):
    if any(o is not r and o.name == v for o in rows): raise Fail()
    r.name = v
def show(r):
    if r in rows: print(r.name, r.no, r.log, r.by, r.box.n, r.box.xs, r.box.m, [(b.n, b.xs, b.m) for b in r.boxes], r.maybe.n, r.maybe.xs, r.maybe.m)
def found(v): return next((r.id for r in rows if r.name == v), 0)
def new(v):
    r = Row(); r.id = len(rows) + 1; r.name = v; r.no = 0; r.log = []; r.by = {}; r.box = Box(); r.boxes = [Box(), Box(1)]; r.maybe = Box(2)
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
        self.out(deep, f"{z}.m{m}({a}, {b})", f"{p}.m{m}({a}, {b})")
    def statement(self, deep, m, tries=2):
        r, k, n = self.r.choice("rs"), self.r.random(), self.r.randrange(1, 9)
        if k < .20: self.out(deep, f"self.n += {n}")
        elif k < .28: self.out(deep, f"self.xs.append(self.n + {n})")
        elif k < .34: self.out(deep, f'self.m["k{n % 3}"] = [self.n, {r}.no]')
        elif k < .46: self.out(deep, f"{r}.no += {n}")
        elif k < .52: self.out(deep, f'{r}.log.append(f"{n} {{self.n}} {{{r}.no}}")')
        elif k < .57: self.out(deep, f'{r}.by["k{n % 3}"] = self.n')
        elif k < .62: self.out(deep, f"{r}.box.n += {n}")
        elif k < .65: self.out(deep, f"{r}.box = Box(n={n * 100})", f"{r}.box = Box({n * 100})")
        elif k < .67: self.out(deep, f"{r}.boxes.append(Box(n={n}))", f"{r}.boxes.append(Box({n}))")
        elif k < .72: v = self.r.choice(NAMES); self.out(deep, f'print(found("{v}"), self.n, {r}.box.n)')
        elif k < .74 and m: self.out(deep, "if self.n > 5000 { return }", "if self.n > 5000: return")
        elif k < .88 and m: self.call(deep, self.r.randrange(m), "rs")
        elif tries:
            self.out(deep, "try {", "try:")
            for _ in range(self.r.randrange(3)): self.statement(deep + 1, m, tries - 1)
            v = self.r.choice(NAMES)
            if self.r.random() < .7: self.out(deep + 1, f'{r}.name = "{v}"', f'name({r}, "{v}")')
            elif self.r.random() < .5: self.out(deep + 1, 'fail("no")', "raise Fail()")
            else: self.out(deep + 1, f"{r}.box.xs[99] = self.n", "raise Fail()") # fails in the middle of a change
            self.out(deep, "} catch e {", "except Fail:")
            self.statement(deep + 1, m, 0)
            self.out(deep, "}", "")
        else: self.out(deep, f"self.n += {n}")
    def program(self):
        self.out(0, "struct Box {", "class Box:")
        self.z += ["    n: int = 0", "    xs: [int] = []", "    m: {str: [int]} = {}"]
        self.p += ["    def __init__(self, n=0): self.n, self.xs, self.m = n, [], {}"]
        for m in range(METHODS):
            self.out(1, f"fn m{m}(self, r: Row, s: Row) {{", f"def m{m}(self, r, s):")
            if not READS: self.out(2, f"self.n += {m + 1}")
            for _ in range(self.r.randrange(2, 6)): self.statement(2, m)
            self.out(1, "}", "")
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
