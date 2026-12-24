"""`x op= y` on lists and sets that several names hold (variables, globals, fields, elements, function values), against Python, which changes them in place too.
Loops over indexes of one name while another one makes the list shorter are there for the checks that the compiler leaves out.
usage: in_place.py PACKAGE [--n 40] [--seed 1] [--release] [--rt RT.elf] [--fields] [--show SEED]     one program holds 25 functions"""
import argparse, contextlib, io, os, random, shutil, subprocess, sys, tempfile
Z = '''struct P {
    xs: [int] = []
    s: {int} = {}
    fn twice(self, k: int) -> int { self.xs *= cap(k, self.xs)
        return len(self.xs) }
    fn less(self, o: {int}) -> int { self.s -= o
        return len(self.s) }
}
let ga: [int] = []
let gs: {int} = {}
let fuel = 0
let grown = 0
fn cap(k: int, v: [int]) -> int {  # v may be another list than the one that grows
    grown += 1
    return if len(v) < 40 and grown < 6 { min(k, 3) } else { min(k, 1) }
}
fn low() {
    fuel -= 1
    if fuel < 0 { fail("too long") }
}
fn reset() {
    ga = [1, 2, 3]
    gs = {1, 2, 3}
    fuel = 60
    grown = 0
}
fn rep(v: [int], k: int) -> int { v *= cap(k, v)
    return len(v) }
fn both(v: {int}, w: {int}) -> int { v &= w
    return len(v) }
fn odd(v: {int}, w: {int}) -> {int} { v ^= w
    return v }
fn swap_g(k: int) -> int { ga = [k, k]
    return k }
fn clear_g(k: int) -> int { ga *= 0
    gs -= gs
    return k }
'''
P = '''
class Fail(Exception): pass
class P:
    def __init__(self, xs, s): self.xs = xs; self.s = s
    def twice(self, k): self.xs *= cap(k, self.xs); return len(self.xs)
    def less(self, o): self.s -= o; return len(self.s)
def cap(k, v):
    global grown
    grown += 1; return min(k, 3) if len(v) < 40 and grown < 6 else min(k, 1)
def low():
    global fuel
    fuel -= 1
    if fuel < 0: raise Fail()
def reset():
    global ga, gs, fuel, grown
    ga = [1, 2, 3]; gs = {1, 2, 3}; fuel = 60; grown = 0
def rep(v, k): v *= cap(k, v); return len(v)
def both(v, w): v &= w; return len(v)
def odd(v, w): v ^= w; return v
def swap_g(k):
    global ga
    ga = [k, k]; return k
def clear_g(k):
    global ga, gs
    ga *= 0; gs -= gs; return k
'''
LISTS = ["a", "b", "ga", "p.xs", "q.xs", "ll[0]", "ll[-1]", "ml['k']"]; SETS = ["s", "t", "gs", "p.s", "q.s", "ls[0]", "ms['k']"]
def z(x): return x.replace("'", '"')
class Gen:
    def __init__(self, r, own=False): self.r = r; self.n = 0; self.own = own
    def int(self, sc, d=1):
        r = self.r; k = r.randrange(10 if d else 3)
        if k < 2: return str(r.randrange(5))
        if k < 3 and sc: return r.choice(sc)
        if k < 5: return f"len({r.choice(LISTS + SETS)})"
        if k == 5: return f"swap_g({r.randrange(9)})"
        if k == 6: return f"clear_g({r.randrange(5)})"
        if k == 7: return f"rep({r.choice(LISTS)}, {r.randrange(3)})"
        if k == 8: return f"{r.choice(['p', 'q'])}.twice({r.randrange(3)})"
        return f"f({r.randrange(3)})"
    def list(self, sc): r = self.r; return r.choice([lambda: f"{r.choice(LISTS)}[:30]", lambda: f"[{self.int(sc)}, {self.int(sc)}]", lambda: f"{r.choice(LISTS)}[1:30]", lambda: f"{r.choice(LISTS)}[:9] + {r.choice(LISTS)}[-9:]"])()
    def set(self, sc): r = self.r; return r.choice([lambda: r.choice(SETS), lambda: f"{{{self.int(sc)}, {self.int(sc)}}}", lambda: f"({r.choice(SETS)} | {r.choice(SETS)})", lambda: f"odd({r.choice(SETS)}, {r.choice(SETS)})"])()
    def stmt(self, sc, d, loop=False):
        """lines (Zepto, Python) """
        r = self.r; k = r.choice(["op"] * 6 + ["sop"] * 5 + ["name"] * 4 + ["change"] * 2 + ["call"] * 2 + ["show"] * 2 + (["for", "for", "while", "each", "if", "try"] if d else [])); ind = lambda b: [("    " + x, "    " + y) for x, y in b]; one = lambda x: [(z(x), x)]
        if k == "op":
            x = r.choice(LISTS); o = "+=" if self.own and "." in x else r.choice(["*=", "*=", "+="]); y = self.int(sc) if o == "*=" else self.list(sc); c = f"if len({x}) < 40"; return [(f"{z(c)} {{ {z(x)} {o} {z(y)} }}", f"{c}: {x} {o} {y}")] if o == "+=" else [(f"{z(x)} {o} cap({z(y)}, {z(x)})", f"{x} {o} cap({y}, {x})"), ("low()", "low()")]
        if k == "sop": x = r.choice(SETS); return one(f"{x} {'|=' if self.own and '.' in x else r.choice(['-=', '&=', '^=', '|='])} {self.set(sc)}")
        if k == "name": x, y = (r.sample(LISTS, 2) if r.random() < .5 else r.sample(SETS, 2)); x, y = (y, x) if self.own and "." in x else (x, y); return self.stmt(sc, 0) if self.own and "." in x else one(f"{x} = {y}")
        if k == "change": return one(r.choice([f"{r.choice(LISTS)}.append({self.int(sc)})", f"{r.choice(LISTS)}.pop()", f"{r.choice(SETS)}.add({self.int(sc)})", f"{r.choice(SETS)}.discard({self.int(sc)})", f"{r.choice(LISTS)}[0] = {self.int(sc)}"]))
        if k == "call": return one(r.choice([f"both({r.choice(SETS)}, {r.choice(SETS)})", f"rep({r.choice(LISTS)}, {r.randrange(3)})", f"{r.choice('pq')}.less({r.choice(SETS)})", f"f({r.randrange(3)})"]))
        if k == "show": x, y = r.choice(LISTS), r.choice(SETS); return [(f'print(f"{{{x}}} {{sorted({y})}}")'.replace("['k']", "[\"k\"]"), f'print({x}, sorted({y}))')]
        self.n += 1; v = f"i{self.n}"; body = lambda more: [("low()", "low()")] + self.stmt(more, d - 1, True) + (self.stmt(more, d - 1, True) if r.random() < .5 else [])
        if k == "for":  # what the compiler knows about the length of one name
            x, y = r.choice(LISTS), r.choice(LISTS); w = r.choice([f"range(len({x}))", f"range(1, len({x}))", f"range(len({x}) - 1, -1, -1)"]); b = body(sc + [v]) + [(f'print({v}, {z(x)}[{v}])', f'print({v}, {x}[{v}])')]; b = b if r.random() < .6 else [b[-1]] + b[:-1]; return [(f"for {v} in {z(w)} {{", f"for {v} in {w}:")] + ind(b) + [("}", "")]
        if k == "while": x = r.choice(LISTS); return [(f"let {v} = 0", f"{v} = 0"), (f"while {v} < len({z(x)}) {{", f"while {v} < len({x}):")] + ind(body(sc) + [(f"print({z(x)}[{v}])", f"print({x}[{v}])"), (f"{v} += 1", f"{v} += 1")]) + [("}", "")]
        if k == "each": x = r.choice(SETS); return [(f"for {v} in sorted({z(x)}) {{", f"for {v} in sorted({x}):")] + ind(body(sc + [v]) + [(f'print({v} in {z(x)})', f'print("true" if {v} in {x} else "false")')]) + [("}", "")]
        if k == "if": a, b = r.choice([r.sample(LISTS, 2), r.sample(SETS, 2)]); return [(f"if {z(a)} == {z(b)} {{", f"if {a} == {b}:")] + ind(self.stmt(sc, d - 1, loop)) + [("}", "")]
        return [("try {", "try:")] + ind(self.stmt(sc, d - 1, loop) + self.stmt(sc, d - 1, loop)) + [('} catch _ { print("caught") }', "except (Fail, IndexError, KeyError): print('caught')")]
    def fn(self, i):
        r = self.r; head = [("reset()", "reset()"), ("let a = [4, 5]", "a = [4, 5]"), ("let b = a", "b = a"), ("let s = {4, 5}", "s = {4, 5}"), ("let t = s", "t = s"), ("let p = P(a, s)", "p = P(a, s)"), ("let q = P([6], {6})", "q = P([6], {6})"), ("let ll = [b, ga]", "ll = [b, ga]"), ("let ls = [t, gs]", "ls = [t, gs]"), ('let ml = {"k": q.xs}', "ml = {'k': q.xs}"), ('let ms = {"k": q.s}', "ms = {'k': q.s}")]
        if self.own: head[1:7] = [("let p = P([4, 5], {4, 5})", "p = P([4, 5], {4, 5})"), ("let a = p.xs", "a = p.xs"), ("let b = a", "b = a"), ("let s = p.s", "s = p.s"), ("let t = s", "t = s"), ("let q = P([6], {6})", "q = P([6], {6})")]
        x, y = r.choice(LISTS), r.choice(SETS); o = r.choice(["*= cap(k, X)", "+= [k]"]); w = r.choice(["-=", "^=", "&=", "|="])
        if self.own: o = "+= [k]" if "." in x else o; w = "|=" if "." in y else w
        o = o.replace("X", x); fz = [("let f = (k: int) => {", "def f(k):\n        nonlocal a, b, s, t\n        global ga, gs"), ("    low()", "    low()"), (f"    if len({z(x)}) < 40 {{ {z(x)} {z(o)} }}", f"    if len({x}) < 40: {x} {o}"), (f"    {z(y)} {w} {{k, 5}}", f"    {y} {w} {{k, 5}}"), (f"    return len({z(x)})", f"    return len({x})"), ("}", "")]
        b = []
        for _ in range(r.randrange(4, 9)): b += self.stmt([], 2)
        end = [('print(f"{a} {b} {ga} {p.xs} {q.xs} {ll} {sorted(s)} {sorted(t)} {sorted(gs)} {sorted(p.s)} {sorted(q.s)} {sorted(ls[0])} {ml} {sorted(ms["k"])}")', "print(a, b, ga, p.xs, q.xs, ll, sorted(s), sorted(t), sorted(gs), sorted(p.s), sorted(q.s), sorted(ls[0]), ml, sorted(ms['k']))")]
        b = head + fz + b + end; g = "    global ga, gs\n"
        return f"fn go{i}() {{\n" + "\n".join("    " + x for x, _ in b) + "\n}", f"def go{i}():\n{g}" + "\n".join("    " + y for _, y in b if y.strip())
    def program(self, n=25):
        fs = [self.fn(i) for i in range(n)]
        zs, ps = Z, P
        if self.own:
            for a, b in (("self.xs *= cap(k, self.xs)", "self.xs += range(cap(k, self.xs))"), ("self.s -= o", "self.s |= o")): assert a in zs and a in ps; zs = zs.replace(a, b); ps = ps.replace(a, b)
        return zs + "\n".join(a for a, _ in fs) + "\nfn main() {\n" + "".join(f'    print("== {i}")\n    try {{ go{i}() }} catch _ {{ print("failed") }}\n' for i in range(n)) + "}\n", ps + "\n".join(b for _, b in fs), n
def expected(p, n):
    g = {}; exec(compile(p, "model", "exec"), g); out = []
    for i in range(n):
        s = io.StringIO()
        with contextlib.redirect_stdout(s):
            print(f"== {i}")
            try: g[f"go{i}"]()
            except (g["Fail"], IndexError, KeyError): print("failed")
        out.append(s.getvalue())
    return out
if __name__ == "__main__":
    o = argparse.ArgumentParser(); o.add_argument("package"); o.add_argument("--n", type=int, default=40); o.add_argument("--seed", type=int, default=1); o.add_argument("--release", action="store_true"); o.add_argument("--rt"); o.add_argument("--fields", action="store_true", help="the lists and sets of a struct lie in it (embed.zepto)"); o.add_argument("--show", type=int); a = o.parse_args()
    if a.show is not None: print(Gen(random.Random(a.show), a.fields).program()[0]); sys.exit()
    good = bad = failed = 0; env = dict(os.environ, ZEPTO_RT=os.path.abspath(a.rt)) if a.rt else None
    for seed in range(a.seed, a.seed + a.n):
        t, p, n = Gen(random.Random(seed), a.fields).program(); d = tempfile.mkdtemp(); f = d + "/p.zepto"; open(f, "w").write(t); b = subprocess.run([a.package + "/bin/zepto", "build", *["--release"] * a.release, f, "-o", d + "/p"], capture_output=True, text=True, env=env)
        if b.returncode: print(f"seed {seed} refused {f}: {(b.stdout + b.stderr)[:400]}"); bad += 1; continue
        q = subprocess.run([d + "/p"], capture_output=True, text=True, timeout=300); got = ["== " + x for x in q.stdout.split("== ")[1:]]; want = expected(p, n); wrong = [i for i in range(n) if i >= len(got) or got[i] != want[i]]; good += n - len(wrong); bad += len(wrong); failed += sum("failed" in x or "caught" in x for x in want)
        for i in wrong[:3]:
            g, w = (got[i] if i < len(got) else f"nothing, exit {q.returncode} {q.stderr[:200]}").split("\n"), want[i].split("\n"); k = next((k for k in range(min(len(g), len(w))) if g[k] != w[k]), 0); print(f"seed {seed} go{i} {f}\n  is:     {g[k][:300]}\n  python: {w[k][:300]}")
        if not wrong: shutil.rmtree(d)
    print(f"{os.path.basename(a.package)} seeds {a.seed}..{a.seed + a.n - 1}: {good} functions right, {bad} wrong; {failed} with a failure in both"); sys.exit(1 if bad or not good else 0)
