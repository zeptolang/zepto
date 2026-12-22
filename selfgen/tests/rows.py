#!/usr/bin/env python3
"""Random programs that change parts of rows with values that change the same rows, against the same programs in Python.
usage: rows.py ZC RT [PROGRAMS [SEED]]      e.g. rows.py build/zc-darwin native/rt/rt_arm64.elf 20 1
Every program has functions that change parts of a row (lists, maps, sets, structs) in place and give a number, and changes whose
targets, indexes and values call them. Python gives the reference: there a part of an object is always the part itself. A program
may also end with the error that says that a list was changed meanwhile: then all lines before it must be right."""
import os, random, subprocess, sys, tempfile

MOVED = "elements of the list moved while the new value for one of them was calculated"
HEAD_Z = '''struct Box {
    n: int = 0
    xs: [int] = [1, 2, 3]
    m: {str: [int]} = {"k0": [1, 2, 3], "k1": [4, 5, 6], "k2": [7, 8, 9]}
}

table Row {
    n: int = 0
    log: [int] = []
    by: {str: int} = {}
    tags: {int} = set()
    box: Box = Box()
    boxes: [Box] = []
    maybe: Box? = none
}

let trace = [0]

fn new(n: int) -> Row {
    return Row.add(n=n, log=[1, 2, 3], by={"k0": 1, "k1": 2, "k2": 3}, boxes=[Box(n=1), Box(n=2), Box(n=3)], maybe=Box(n=5))
}

fn show(r: Row) {
    print(r.n, r.log, r.by, sorted(r.tags), r.box.n, r.box.xs, r.box.m, [(b.n, b.xs) for b in r.boxes], [b.m for b in r.boxes], r.maybe!.n, r.maybe!.xs)
}
'''
HEAD_P = '''import copy
class Box:
    def __init__(self, n=0): self.n = n; self.xs = [1, 2, 3]; self.m = {"k0": [1, 2, 3], "k1": [4, 5, 6], "k2": [7, 8, 9]}
class Row: pass
trace = [0]
def new(n):
    r = Row(); r.n = n; r.log = [1, 2, 3]; r.by = {"k0": 1, "k1": 2, "k2": 3}; r.tags = set(); r.box = Box(); r.boxes = [Box(1), Box(2), Box(3)]  # equal ones could change places unseen
    r.maybe = Box(5)
    return r
def show(r):
    print(r.n, r.log, r.by, sorted(r.tags), r.box.n, r.box.xs, r.box.m, [(b.n, b.xs) for b in r.boxes], [b.m for b in r.boxes], r.maybe.n, r.maybe.xs)
'''

class Gen:
    def __init__(self, seed): self.r = random.Random(seed)
    def pick(self, *xs): return self.r.choice(xs)
    # the functions f0..f(fns-1) may be called: each of them calls only earlier ones
    def row(self, fns, rows): return f"p{self.r.randrange(fns)}({self.pick(*rows)}, {self.pick(*rows)})" if fns and self.r.random() < .15 else self.pick(*rows)
    def num(self, fns, rows, deep=2):
        k = self.r.random()
        if fns and k < .6: return f"f{self.r.randrange(fns)}({self.pick(*rows)}, {self.pick(*rows)})"
        if deep and k < .75: return f"{self.num(fns, rows, deep - 1)} + {self.num(fns, rows, deep - 1)}"
        if k < .85: return f"{self.pick(*rows)}.log[{self.r.randrange(3)}] % 1000"
        return str(self.r.randrange(10))
    def last(self, fns, rows): return str(-self.r.randrange(1, 4)) if self.r.random() < .3 else self.small(fns, rows)
    def small(self, fns, rows): return str(self.r.randrange(3)) if self.r.random() < .4 else f"({self.num(fns, rows, 1)}) % 3"
    def key(self, fns, rows): return f'"k{self.r.randrange(3)}"' if self.r.random() < .4 else f'f"k{{({self.num(fns, rows, 1)}) % 3}}"'
    def box(self, fns, rows):
        r = self.row(fns, rows)
        return self.pick(f"{r}.box", f"{r}.boxes[{self.pick(-1, self.small(fns, rows))}]", f"{r}.maybe!")
    def ints(self, fns, rows):  # a list of at least 3 numbers
        return self.pick(f"{self.row(fns, rows)}.log", f"{self.box(fns, rows)}.xs", f"{self.box(fns, rows)}.m[{self.key(fns, rows)}]")
    def place(self, fns, rows):  # a number
        return self.pick(f"{self.row(fns, rows)}.n", f"{self.ints(fns, rows)}[{self.last(fns, rows)}]", f"{self.row(fns, rows)}.by[{self.key(fns, rows)}]", f"{self.box(fns, rows)}.n")
    def change(self, fns, rows):
        n = lambda: self.num(fns, rows)
        k = self.r.randrange(13)
        if k < 2: return f"{self.ints(fns, rows)}.append({n()})"
        if k == 2: return f"{self.ints(fns, rows)} += [{n()}, {n()}]"
        if k == 3: return f"{self.ints(fns, rows)}.insert({self.small(fns, rows)}, {n()})"
        if k == 4: return f"{self.ints(fns, rows)}.extend([{n()}])"
        if k == 5: return self.pick(f"{self.row(fns, rows)}.tags.add({n()})", f"{self.row(fns, rows)}.tags |= {{{n()}}}")
        if k < 8: return f"{self.place(fns, rows)} = {n()}"
        if k < 11: return f"{self.place(fns, rows)} += {n()}"
        if k == 11:  # the elements move
            r = self.pick(*rows)
            return self.pick(f"{r}.boxes.append({r}.boxes.pop(0))", f"{r}.boxes.insert(0, {r}.boxes.pop())", f"{r}.boxes.append(Box())")
        return f"{self.place(fns, rows)}, {self.place(fns, rows)} = {n()}, {n()}"
    def program(self):
        z, p = [HEAD_Z], [HEAD_P]
        def fn(name, ret, body, back):
            z.append(f"fn {name}(a: Row, b: Row) -> {ret} {{\n" + "".join(f"    {s}\n" for s in body) + f"    return {back}\n}}\n")
            p.append(f"def {name}(a, b):\n" + "".join(f"    {s}\n" for s in body).replace("!", "") + f"    return {back}\n")
        for i in range(5):
            mark = f"trace[0] = (trace[0] * 7 + {i + 1}) % 1000003"
            fn(f"f{i}", "int", [mark] + [self.change(i, ["a", "b"]) for _ in range(self.pick(1, 1, 2))], f"(len(a.log) + b.n + trace[0]) % 1000")
            fn(f"p{i}", "Row", [mark] + [self.change(i, ["a", "b"]) for _ in range(self.pick(0, 1))], self.pick("a", "b"))
        body = []
        for _ in range(12): body += [self.change(5, ["a", "b"]), "show(a)", "show(b)", "print(trace)"]
        z.append("fn main() {\n    let a = new(1)\n    let b = new(2)\n" + "".join(f"    {s}\n" for s in body) + "}\n")
        p.append("a = new(1)\nb = new(2)\n" + "".join(s.replace("!", "") + "\n" for s in body))
        return "\n".join(z), "\n".join(p)

def main():
    zc, rt = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
    count, seed = int(sys.argv[3]) if len(sys.argv) > 3 else 20, int(sys.argv[4]) if len(sys.argv) > 4 else 1
    bad = changes = ended = 0
    for s in range(seed, seed + count):
        z, p = Gen(s).program()
        with tempfile.TemporaryDirectory() as d:
            src, exe = os.path.join(d, "rows.zepto"), os.path.join(d, "rows")
            open(src, "w").write(z)
            ref = subprocess.run([sys.executable, "-c", p], capture_output=True, text=True, timeout=60)
            if ref.returncode != 0 or len(ref.stdout) > 1_000_000: continue  # an index or a number that is out of range there too
            b = subprocess.run([zc, "build", src, "-o", exe, "--rt", rt], capture_output=True, text=True, timeout=60)
            got = subprocess.run([exe], capture_output=True, text=True, timeout=60) if b.returncode == 0 else b
        changes += 12
        if got.returncode == 1 and MOVED in got.stderr and ref.stdout.startswith(got.stdout): ended += 1
        elif got.stdout != ref.stdout or got.returncode != 0:
            bad += 1
            a, r = got.stdout.split("\n"), ref.stdout.split("\n")
            i = next((i for i in range(min(len(a), len(r))) if a[i] != r[i]), min(len(a), len(r)))
            print(f"seed {s}: line {i + 1} differs\n  zepto  {a[i][:300] if i < len(a) else got.stderr[:300]}\n  python {r[i][:300] if i < len(r) else ''}")
            if os.environ.get("KEEP"): open(f"rows-{s}.zepto", "w").write(z); open(f"rows-{s}.py", "w").write(p)
    print(f"{changes // 12} programs, {bad} differ, {ended} ended because a list was changed meanwhile")
    print("ROWS OK" if changes and not bad else "ROWS FAILED")
    sys.exit(0 if changes and not bad else 1)

main()
