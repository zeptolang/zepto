#!/usr/bin/env python3
"""Random loops with several counters, all of them needed behind the loop, as Zepto and as Python: what Python prints is right. For `--release`: Apple's
clang 21 computes such loops wrong with all its passes (release/llvm.sh).

usage: counters.py PACKAGE... [--n 100] [--seed 1] [--work DIR] [--plain] [--jobs 1] [--clang PATH] [--show SEED]
Each program has 60 functions, each called with 14 numbers. For every PACKAGE: how many functions are wrong in --release (with --plain in the ordinary
build too). Exit status 1 if the last PACKAGE has one."""
import argparse, collections, os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
LOW, HIGH, MANY = -2**63, 2**63 - 1, 60
class Over(Exception): pass
def c(v):
    if not LOW <= v <= HIGH: raise Over("integer overflow (use big for larger values)")
    return v
def at(l, i):
    if not -len(l) <= i < len(l): raise Over(f"index out of range [{i}] with length {len(l)}")
    return l[i]
ARGS = [0, 1, 2, 3, 5, 7, 9, 10, 25, -1, -3, -10, 2**63 - 6, -2**63 + 5]

class F:
    """One function. z and p: its lines in both languages, with the same places."""
    def __init__(self, r, name):
        self.r = r; self.z = [f"fn {name}(x: int, y: int) -> int {{"]; self.p = [f"def {name}(x, y):"]; self.vars = ["x", "y"]; self.n = 0; self.deep = 1; self.own = []; self.loops = 0
        self.list = None; self.lean = r.random() < .5  # lean: only counters and ^, as in the loop that was found
        if not self.lean and r.random() < .5: k = r.choice([3, 8, 17]); self.line(f"let xs = [i * 3 - 7 for i in range({k})]", f"xs = [i * 3 - 7 for i in range({k})]"); self.list = k
        for _ in range(r.randint(2, 5)): self.new(self.start())
        for _ in range(1 if self.lean else r.choice([1, 1, 1, 2, 2, 3])): self.loop()
        a = self.own[:]; r.shuffle(a); z = p = a[0]
        for v in a[1:]:
            o = r.choice(["^", "^", "^", "+", "-", "|", "&"]); z = f"({z} {o} {v})"; p = f"c({p} {o} {v})"
        self.line(f"return {z}", f"return {p}"); self.z.append("}")
    def line(self, z, p): self.z.append("    " * self.deep + z); self.p.append("    " * self.deep + p)
    def new(self, e): v = f"v{self.n}"; self.n += 1; self.line(f"let {v} = {e[0]}", f"{v} = {e[1]}"); self.vars.append(v); self.own.append(v); return v
    def start(self):
        r = self.r; k = r.randrange(5 if self.lean else 6)
        if k < 2: v = str(r.choice([0, 0, 1, -1, 10, 9, 100])); return v, v
        if k < 5: a, o, b = r.choice("xxy"), r.choice("+-"), r.choice([1, 1, 1, 2, 3, 9, 10]); return f"{a} {o} {b}", f"c({a} {o} {b})"
        return self.expr(1)
    def expr(self, d=0):
        r = self.r; k = r.randrange(15) if d < 3 else r.randrange(3)
        if k < 2: v = r.choice(self.vars); return v, v
        if k == 2: v = str(r.choice([0, 1, 2, 3, 7, 8, 9, 10, 15, 63, -1, -2])); return v, v
        a, b = self.expr(d + 1), self.expr(d + 1)
        if k < 7: o = r.choice("+-+-*"); return f"({a[0]} {o} {b[0]})", f"c({a[1]} {o} {b[1]})"
        if k < 9: o = r.choice("^&|"); return f"({a[0]} {o} {b[0]})", f"({a[1]} {o} {b[1]})"
        if k < 12: f = r.choice(["min", "max"]); return f"{f}({a[0]}, {b[0]})", f"{f}({a[1]}, {b[1]})"
        if k == 12: o, n = r.choice(["//", "%"]), r.choice([2, 3, 7, 8, 10]); return f"({a[0]} {o} {n})", f"({a[1]} {o} {n})"
        if k == 13: n = r.randrange(1, 9); return f"({a[0]} >> {n})", f"({a[1]} >> {n})"
        q = self.cond(d + 1); return f"(if {q[0]} {{ {a[0]} }} else {{ {b[0]} }})", f"({a[1]} if {q[1]} else {b[1]})"
    def cond(self, d=1):
        r = self.r; a, b = self.expr(d + 1), self.expr(d + 1); o = r.choice(["<", "<=", ">", ">=", "==", "!="]); z, p = f"{a[0]} {o} {b[0]}", f"{a[1]} {o} {b[1]}"
        if d < 3 and r.random() < .2: q = self.cond(d + 1); w = r.choice(["and", "or"]); return f"({z}) {w} ({q[0]})", f"({p}) {w} ({q[1]})"
        return z, p
    def step(self, i):
        """One statement of the body."""
        r = self.r; k = r.choice([0, 1, 2, 3, 4, 5, 6]) if self.lean else r.randrange(16); v = r.choice(self.own); n = r.choice([1, 1, 1, 1, 2, 3, 10])
        if k < 6: o = r.choice("+-"); return self.line(f"{v} {o}= {n}", f"{v} = c({v} {o} {n})")
        if k < 9: w = r.choice(self.own + [i]); o = r.choice("^^&|"); return self.line(f"{v} = {v} {o} ({w} + {n})", f"{v} = {v} {o} c({w} + {n})")
        if k < 11: e = self.expr(1); return self.line(f"{v} = {e[0]}", f"{v} = {e[1]}")
        if k == 11 and self.list: return self.line(f"{v} = {v} ^ xs[{i} % {self.list}]", f"{v} = {v} ^ at(xs, {i} % {self.list})")
        if k == 12 and self.list: w = r.choice(self.own); return self.line(f"if {w} >= 0 and {w} < len(xs) {{ {v} += xs[{w}] }}", f"if {w} >= 0 and {w} < len(xs): {v} = c({v} + at(xs, {w}))")
        if k < 15:
            q = self.cond(); self.line(f"if {q[0]} {{", f"if {q[1]}:"); self.deep += 1; self.step(i); self.deep -= 1; self.z.append("    " * self.deep + "}"); return
        e = self.expr(1); self.line(f"{v} += {e[0]} & 15", f"{v} = c({v} + ({e[1]} & 15))")
    def loop(self):
        r = self.r; self.loops += 1; i = f"i{self.loops}"; n = r.choice([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 16, 17, 33, 100]); k = r.randrange(8); w = None
        if k < 3: a = r.choice([0, 0, 1, -3]); self.line(f"for {i} in range({a}, {a + n}) {{", f"for {i} in range({a}, {a + n}):")
        elif k < 5: s = r.choice([-1, -1, 2, 3, -2]); a = r.choice([0, 1, 10]); self.line(f"for {i} in range({a if s > 0 else a + n * -s}, {a + n * s if s > 0 else a}, {s}) {{", f"for {i} in range({a if s > 0 else a + n * -s}, {a + n * s if s > 0 else a}, {s}):")
        elif k == 5: self.line(f"for {i} in range(min(max({r.choice('xy')}, 0), {n})) {{", None or f"for {i} in range(min(max({'%s'}, 0), {n})):"); v = self.z[-1].split("max(")[1][0]; self.p[-1] = self.p[-1] % v
        else: w = i; self.line(f"let {i} = 0", f"{i} = 0"); self.line(f"while {i} < {n} {{", f"while {i} < {n}:")
        self.deep += 1; self.vars.append(i)
        if w and r.random() < .5: self.line(f"{i} += 1", f"{i} = c({i} + 1)"); w = None
        if self.lean:
            for v in self.own:
                if r.random() < .8: o = r.choice("+-"); self.line(f"{v} {o}= 1", f"{v} = c({v} {o} 1)")
        for _ in range(r.randint(1, 2) if self.lean else r.randint(2, 6)): self.step(i)
        if self.deep < 3 and self.loops < 4 and not self.lean and r.random() < .12: self.loop()
        if not self.lean and r.random() < .12: q = self.cond(); self.line(f"if {q[0]} {{ break }}", f"if {q[1]}: break")
        if w: self.line(f"{i} += 1", f"{i} = c({i} + 1)")
        self.deep -= 1; self.vars.remove(i); self.z.append("    " * self.deep + "}")
def program(seed):
    r = random.Random(seed); fs = [F(r, f"f{k}") for k in range(MANY)]; z = [l for f in fs for l in f.z]; p = [l for f in fs for l in f.p]
    z += ["fn main() {", "    let numbers = [" + ", ".join(str(a) if a > LOW else f"({a + 1} - 1)" for a in ARGS) + "]"]
    for k in range(MANY): z += ["    for i in range(len(numbers)) {", f'        try {{ print("f{k}", i, f{k}(numbers[i], numbers[(i * 5 + 3) % len(numbers)])) }} catch e {{ print("f{k}", i, e) }}', "    }"]
    return "\n".join(z) + "\n}\n", "\n".join(p)
def right(p):
    env = {"c": c, "at": at}; exec(p, env); out = []
    for k in range(MANY):
        for i, x in enumerate(ARGS):
            try: out.append(f"f{k} {i} {env[f'f{k}'](x, ARGS[(i * 5 + 3) % len(ARGS)])}")
            except Over as e: out.append(f"f{k} {i} {e}")
    return out
def main():
    a = argparse.ArgumentParser(); a.add_argument("package", nargs="*"); a.add_argument("--n", type=int, default=100); a.add_argument("--seed", type=int, default=1); a.add_argument("--work"); a.add_argument("--plain", action="store_true")
    a.add_argument("--jobs", type=int, default=1); a.add_argument("--clang"); a.add_argument("--show", type=int); o = a.parse_args()
    if o.show is not None: z, p = program(o.show); print(z); print("# " + p.replace("\n", "\n# ")); return 0
    work = o.work or tempfile.mkdtemp(); os.makedirs(work, exist_ok=True); count = collections.Counter(); shown = collections.Counter(); env = dict(os.environ, **({"ZEPTO_CLANG": o.clang} if o.clang else {}))
    def one(seed):
        z, p = program(seed); want = right(p); src = f"{work}/k{seed}.zepto"; res = []
        with open(src, "w") as f: f.write(z)
        for k, pk in enumerate(o.package):
            for mode in ["release"] + ["plain"] * o.plain:
                exe = f"{work}/k{seed}-{k}-{mode}"; b = subprocess.run([os.path.abspath(pk) + "/bin/zepto", "build"] + ["--release"] * (mode == "release") + [src, "-o", exe], capture_output=True, text=True, env=env)
                if b.returncode: res.append((pk, mode, "BUILD", (b.stdout + b.stderr)[-400:])); continue
                q = subprocess.run([exe], capture_output=True, text=True, timeout=60); os.remove(exe); got = q.stdout.split("\n")[:-1]
                if q.returncode or len(got) != len(want): res.append((pk, mode, "EXIT", f"{q.returncode} {len(got)} lines of {len(want)} {q.stderr[-200:]}")); continue
                bad = [(g, w) for g, w in zip(got, want) if g != w]; res.append((pk, mode, len({g.split()[0] for g, w in bad}), bad[:1]))
        if not any(x[2] for x in res): os.remove(src)
        return seed, res
    with ThreadPoolExecutor(o.jobs) as pool:
        for seed, res in pool.map(one, range(o.seed, o.seed + o.n)):
            for pk, mode, bad, what in res:
                key = (os.path.basename(os.path.normpath(pk)), mode); count[key + ("programs",)] += 1
                if bad: count[key + ("programs wrong",)] += 1; count[key + ("functions wrong" if isinstance(bad, int) else bad,)] += bad if isinstance(bad, int) else 1; shown[key] += 1
                if bad and shown[key] <= 3: print(f"  {key[0]} {mode} seed {seed}: {bad if isinstance(bad, str) else f'{bad} of {MANY} functions wrong'} {what}"[:500], flush=True)
    last = 0
    for pk in o.package:
        for mode in ["release"] + ["plain"] * o.plain:
            n = os.path.basename(os.path.normpath(pk)); d = {k[2]: v for k, v in count.items() if k[:2] == (n, mode)}; last = len(d) > 1; print(f"{n} {mode}, seeds {o.seed}..{o.seed + o.n - 1}: " + ", ".join(f"{v} {k}" for k, v in d.items()))
    return int(last)
if __name__ == "__main__": sys.exit(main())
