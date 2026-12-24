"""Random programs with maps, sets and lists in structs: given to constructors, methods and functions, kept, handed back, changed in loops, taken out
of maps of structs, with keys of every kind and with sizes on both sides of every form a map has (0, 1, 4, 8, 16 entries, an index, removed ones).
Another version of Zepto says what is right: OLD should have other maps than PACKAGE and the same `x |= y`: for
a state with `row-parts` one with it (0.2.8 makes a new set there), before that 0.2.8, which has no maps inside of structs.
usage: map_fields.py PACKAGE OLD [--n 60] [--seed 1] [--modes plain,check,stress,release,releasestress] [--rt STRESS.elf] [--rs PACKAGE2] [--show SEED] [--jobs 2]
STRESS.elf: the runtime of native/release_test/stress.py; PACKAGE2: a copy of PACKAGE that has it as its own (see frames.py)."""
import argparse, collections, os, random, resource, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

INT, STR, BOOL, FLOAT, COLOR = ("int",), ("str",), ("bool",), ("float",), ("Color",)
KEYS = [INT] * 5 + [STR] * 6 + [("tup", INT, INT), ("tup", INT, STR), ("tup", STR, STR, INT), ("tup", STR, FLOAT), FLOAT, BOOL, COLOR]
TEXTS = ["", "a", "bb", "seven77", "eight888", "sixteen letters!", "a text of more than sixteen bytes", "é", "k1", "k2"]
Z_HEAD = '''enum Color { Red, Green, Blue }
let steps = 0
fn tick() {
    steps += 1
    if steps > 6000 { print("END")
        exit(0) }
}
fn color(i: int) -> Color { return [Red, Green, Blue][i % 3] }
'''
def zt(t):
    k = t[0]
    if k == "tup": return "(" + ", ".join(zt(x) for x in t[1:]) + ")"
    return {"list": lambda: f"[{zt(t[1])}]", "set": lambda: f"{{{zt(t[1])}}}", "map": lambda: f"{{{zt(t[1])}: {zt(t[2])}}}", "opt": lambda: zt(t[1]) + "?"}.get(k, lambda: k)()
def par(x): return f"({x})" if x.startswith("{") else x  # `{ {1: 2} }` is a block in a block
class Gen:
    """One unit of a program, with structs and functions of its own: what keeps a field out of a struct does so for all of the program."""
    def __init__(self, r, unit, small):
        self.r = r; self.unit = unit; self.small = small; self.n = unit * 10000; self.fns = []; self.scope = []; self.depth = 0; self.taken = set()
        # One second name anywhere, or one print of the whole map, and a field lies outside in the whole program: most programs have few of them or none.
        self.trouble = r.choice([0, 0, 0, .01, .03, .1, .4, 1]); self.tries = r.choice([0, 0, .1, .4]); self.loop = 0; self.where = {}
        self.keys = [r.choice(KEYS) for _ in range(r.choice([1, 2, 2, 3]))]; self.structs = []; self.types = []
        for i in range(r.choice([1, 1, 2]) if small else r.randint(1, 4)):  # the last fields of a struct with many have no room in it
            fs = [(f"f{j}", self.field(i)) for j in range(r.choice([1, 1, 2, 2, 3] if small else [1, 1, 2, 2, 3, 4, 5]))]
            if not any(t[0] in ("map", "set") for _, t in fs): fs[r.randrange(len(fs))] = ("m", self.keyed(i))
            self.structs.append((self.s(i), fs, {n for n, t in fs if r.random() < .5}, {n for n, t in fs if t[0] in ("map", "set", "list") and r.random() < .15}))
            self.types += [t for _, t in fs if t[0] in ("map", "set", "list")] + [(self.s(i),)] * 2
    def name(self, p="v"): self.n += 1; n = f"{p}{self.n}"; self.where[n] = self.loop; return n
    def s(self, i): return f"S{self.unit * 10 + i}"
    def leaf(self, i):
        r = self.r; return r.choice([INT, INT, STR, ("list", INT), ("set", r.choice(self.keys)), ("map", r.choice(self.keys), INT)] + ([(self.s(r.randrange(i)),)] * 3 if i else []))
    def keyed(self, i): r = self.r; k = r.choice(self.keys); return ("set", k) if r.random() < .35 else ("map", k, self.leaf(i))
    def field(self, i):
        r = self.r; x = r.random()
        return self.keyed(i) if x < .55 else ("list", self.leaf(i)) if x < .68 else r.choice([INT, STR, BOOL]) if x < .85 or not i else ("opt", (self.s(r.randrange(i)),)) if x < .9 else (self.s(r.randrange(i)),)
    def fields(self, t): return next(s for s in self.structs if s[0] == t[0])
    def is_struct(self, t): return t[0][0] == "S" and t[0][1:].isdigit()
    # ways to values of type t that exist
    def paths(self, t):
        out = []
        for n, v, _ in self.scope:
            if v == t: out += [n] * 3
            if self.is_struct(v):
                for f, ft in self.fields(v)[1]:
                    if ft == t: out += [f"{n}.{f}"] * 2
                    if self.is_struct(ft): out += [f"{n}.{f}.{g}" for g, gt in self.fields(ft)[1] if gt == t]
                    if ft == ("opt", t): out.append(f"({n}.{f} ?? DEFAULT)")
                    if ft[0] == "map" and ft[2] == t: out.append(f"({n}.{f}.get(KEY{zt(ft[1])}) ?? DEFAULT)")
            if v[0] == "map" and v[2] == t: out.append(f"({n}.get(KEY{zt(v[1])}) ?? DEFAULT)")
            if v[0] == "list" and v[1] == t: out.append(f"(if len({n}) > 1 {{ {n}[{self.r.choice(['0', '1', '-1'])}] }} else {{ DEFAULT }})")
        return out
    def path(self, t, d, into=False):
        calm = t[0] in ("map", "set", "list") and self.r.random() >= self.trouble  # then only variables, and each of them once
        # A constructor may take a variable that is read again (owned.zepto: `again`). Whoever else takes it is the last one, and none in a loop around which it lives.
        ps = [n for n, v, _ in self.scope if v == t and n not in self.taken and not n.startswith("kept") and self.where.get(n, 0) == self.loop] if calm else self.paths(t)
        if not ps: return None
        p = self.r.choice(ps)
        if calm:
            self.taken.add(p)
            if not into and self.r.random() >= self.trouble: self.scope = [x for x in self.scope if x[0] != p]
            return p
        if "KEY" in p:
            for k in dict.fromkeys(self.keys): p = p.replace(f"KEY{zt(k)})", self.fresh(k, -1) + ")") if f"KEY{zt(k)})" in p else p
        return p.replace("DEFAULT", par(self.fresh(t, min(d - 1, 0)))) if "DEFAULT" in p else p
    def expr(self, t, d=2):
        r = self.r; k = t[0]; x = r.random()
        if d < 0: return self.fresh(t, d)
        if x < (.45 if d > 0 else .6):
            p = self.path(t, d)
            if p: return p
        if d > 0 and x < .62:
            fs = [f for f in self.fns if f[2] == t]
            if fs: f = r.choice(fs); return f"{f[0]}({', '.join(self.expr(a, d - 1) for _, a in f[1])})"
        if d > 0 and x < .68 and k in ("map", "set", "list") or d > 0 and x < .66: return f"(if {self.cond()} {{ {par(self.expr(t, d - 1))} }} else {{ {par(self.expr(t, d - 1))} }})"
        return self.fresh(t, d)
    def cond(self):
        r = self.r; ms = [(n, v) for n, v, _ in self.scope if v[0] in ("map", "set")]
        if ms and r.random() < .4: n, v = r.choice(ms); return f"{self.expr(v[1], 0)} in {n}"
        return f"{self.expr(INT, 0)} % {r.choice([2, 3])} == {r.choice([0, 1])}"
    def size(self): return self.r.choice([0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 8, 9, 16, 17, 20])
    def key(self, k, i):  # a key made of the number i
        a = k[0]
        return {"int": lambda: i, "str": lambda: self.r.choice(['f"k{%s}"', 'f"a longer key with {%s}"']) % i, "bool": lambda: f"({i}) % 2 == 0", "float": lambda: f"float({i}) / 2.0", "Color": lambda: f"color({i})", "tup": lambda: "(" + ", ".join(self.key(x, i) for x in k[1:]) + ")"}[a]()
    def fresh(self, t, d):
        r = self.r; k = t[0]; e = lambda x: self.expr(x, d - 1) if d > 0 else self.fresh(x, d - 1) if self.is_struct(x) or x[0] in ("map", "set", "list", "opt") else self.expr(x, min(d, 0))
        if k == "int": return str(r.randrange(-2, 24)) if r.random() < .7 or d <= 0 else f"({self.expr(INT, 0)} + {self.expr(INT, 0)}) % 1000"
        if k == "str": return '"' + r.choice(TEXTS) + '"' if r.random() < .7 else f'f"k{{{self.expr(INT, min(d, 0))}}}"'
        if k == "bool": return r.choice(["true", "false"])
        if k == "float": return r.choice(["0.0", "-0.0", "0.5", "1.0", "2.5", "10.0"])
        if k == "Color": return r.choice(["Red", "Green", "Blue"])
        if k == "tup": return "(" + ", ".join(self.expr(x, min(d, 0)) for x in t[1:]) + ")"
        if k == "opt": return "none" if r.random() < .5 else e(t[1])
        if self.is_struct(t):
            s = self.fields(t); named = False; out = []
            for f, ft in s[1]:
                if f in s[2] and r.random() < .4: named = True; continue
                p = self.path(ft, d, True) if ft[0] in ("map", "set", "list") and r.random() < .6 else None
                out.append((f"{f}=" if named else "") + (p or e(ft)))
            return f"{t[0]}({', '.join(out)})"
        n = self.size() if d >= 0 else r.choice([0, 0, 1, 2]); i = self.name("i"); how = r.random(); x0 = min(d, 0)
        if k == "list":
            if how < .5: return "[" + ", ".join(e(t[1]) for _ in range(min(n, 3))) + "]"
            p = self.path(t, d) if d >= 0 else None; return f"{p}.copy()" if p and how < .7 else f"[{self.fresh(t[1], min(d - 1, 0))} for _ in range({n})]"
        if how < .5:
            m = min(n, r.choice([2, 3, 17]) if d > 0 else 2)
            if k == "set": return "{" + ", ".join(self.expr(t[1], x0) for _ in range(m)) + "}" if m else "set()"
            return "{" + ", ".join(f"{self.expr(t[1], x0)}: {e(t[2])}" for _ in range(m)) + "}"
        p = self.path(t, d) if d >= 0 else None; q = self.path(t, d) if p else None
        if p and how < .65: return f"{p}.copy()"
        if k == "set" and p and q and how < .8: return f"({p} {r.choice('|&-^')} {q})"
        self.loop += 1; self.where[i] = self.loop; self.scope.append((i, INT, False)); v = "" if k == "set" else ": " + (self.expr(t[2], x0) if not self.is_struct(t[2]) else self.fresh(t[2], min(d - 1, 0))); self.loop -= 1; self.scope = [x for x in self.scope if x[0] != i]
        return f"{{{self.key(t[1], i)}{v} for {i} in range({n})}}"
    # statements
    def body(self, n, ind, ret=None):
        out = []; before = {x[0] for x in self.scope}; self.depth += 1
        for _ in range(n): out += self.stmt(ind, ret)
        self.depth -= 1; self.scope = [x for x in self.scope if x[0] in before]; return out or [ind + "tick()"]
    def change(self, p, t, ind):  # of the map, set or list at p
        r = self.r; k = t[0]
        if k == "list": return [ind + r.choice([f"{p}.append({self.expr(t[1], 1)})", f"{p}.clear()" if r.random() < .3 else f"{p}.append({self.expr(t[1], 1)})", f"if len({p}) > 1 {{ {p}.pop(0) }}"])]
        ke = self.expr(t[1], 0); i = self.name("i"); n = self.size()
        if k == "set": return [ind + r.choice([f"{p}.add({ke})", f"{p}.add({ke})", f"{p}.discard({ke})", f"{p}.clear()", f"{p} |= {self.expr(t, 1)}", f"for {i} in range({n}) {{ {p}.add({self.key(t[1], i)}) }}", f"for {i} in range({n}) {{ {p}.discard({self.key(t[1], i)}) }}", f"{p}.remove({ke})"])]
        v = self.expr(t[2], 1); w = self.expr(t[2], 0)
        l = [f"{p}[{ke}] = {v}"] * 4 + [f"{p}.pop({ke}, {w})", f"{p}.setdefault({ke}, {v})", f"{p}.clear()", f"{p}.update({self.expr(t, 1)})", f"for {i} in range({n}) {{ {p}[{self.key(t[1], i)}] = {w} }}", f"for {i} in range({n}) {{ {p}.pop({self.key(t[1], i)}, {w}) }}", f"{p}.pop({ke})"]
        if t[2] == INT: l += [f"{p}[{ke}] = {p}.get({ke}, 0) + 1", f"if {ke} in {p} {{ {p}[{ke}] += {self.expr(INT, 1)} }}"]
        if t[2][0] in ("map", "set", "list"): j = self.name("e"); l += [f"let {j} = {p}.get({ke})\n{ind}if {j} != none {{\n" + "\n".join(self.change(j, t[2], ind + "    ")) + f"\n{ind}}}"] * 2
        return [ind + r.choice(l)]
    def show(self, n, t, ind):
        w = f'"{self.name("p")}"'
        if t[0] not in ("map", "set", "list") or self.r.random() < self.trouble: return [f"{ind}print({w}, {n})"]
        a = self.name("a"); return [f"{ind}print({w}, len({n}))", f"{ind}for {a}, b{a} in {n}.items() {{ print({a}, b{a}) }}" if t[0] == "map" else f"{ind}for {a} in {n} {{ print({a}) }}"]
    def stmt(self, ind, ret):
        r = self.r; x = r.random(); deep = self.depth > 3
        holders = [(n, v) for n, v, _ in self.scope if v[0] in ("map", "set", "list")] + [(f"{n}.{f}", ft) for n, v, _ in self.scope if self.is_struct(v) for f, ft in self.fields(v)[1] if ft[0] in ("map", "set", "list")]
        if x < .28 or not holders:
            t = r.choice(self.types); n = self.name(); s = f"{ind}let {n}: {zt(t)} = {self.expr(t)}"; self.scope.append((n, t, True)); return [s]
        if x < .52: return self.change(*r.choice(holders), ind)
        if x < .60:
            vs = [v for v in self.scope if v[2]]
            if vs:
                n, t, _ = r.choice(vs); empty = t[0] in ("map", "set") and r.random() < .5; v = ("{}" if t[0] == "map" else "set()") if empty else self.expr(t)
                if self.where.get(n, 0) == self.loop: self.taken.discard(n)
                return [f"{ind}if {self.cond()} {{ {n} = {v} }}" if empty else f"{ind}{n} = {v}"]
        if x < .64:
            fs = [(f"{n}.{f}", ft) for n, v, _ in self.scope if self.is_struct(v) for f, ft in self.fields(v)[1] if f in self.fields(v)[3] or ft[0] not in ("map", "set", "list")]
            if fs: p, t = r.choice(fs); return [f"{ind}{p} = {self.expr(t)}"]
        if x < .72: n, t = r.choice(holders); return self.show(n, t, ind)
        if x < .76 and self.scope: n, t, _ = r.choice(self.scope); return self.show(n, t, ind)
        if deep: return [ind + "tick()"]
        if x < .86:
            n, t = r.choice(holders); a = self.name("a"); b = self.name("b"); before = {x[0] for x in self.scope}; self.loop += 1
            if t[0] == "map": how = r.choice([f"{a}, {b} in {n}.items()", f"{a} in {n}", f"{b} in {n}.values()"]); self.scope += [(a, t[1], False)] * (a in how) + [(b, t[2], False)] * (b in how)
            else: how = f"{a} in {n}"; self.scope.append((a, t[1], False))
            inner = self.body(r.randint(1, 3), ind + "    "); self.scope = [x for x in self.scope if x[0] in before]; stop = [f"{ind}    if {self.cond()} {{ {r.choice(['break', 'continue'])} }}"] if r.random() < .3 else []
            loop = [f"{ind}for {how} {{", ind + "    tick()"] + stop + inner + [ind + "}"]
            self.loop -= 1
            return [f"{ind}try {{"] + ["    " + y.replace("\n", "\n    ") for y in loop] + [f"{ind}}} catch e{a} {{ print(e{a}) }}"] if r.random() < self.tries else loop
        if x < .92: return [f"{ind}if {self.cond()} {{"] + self.body(r.randint(1, 3), ind + "    ", ret) + ([f"{ind}}} else {{"] + self.body(r.randint(1, 2), ind + "    ", ret) if r.random() < .4 else []) + [ind + "}"]
        if x < .95 and ret: return [f"{ind}if {self.cond()} {{ return {self.expr(ret)} }}"]
        if x < .95 + self.tries / 10: c = self.name("e"); return [f"{ind}try {{"] + self.body(r.randint(1, 4), ind + "    ", ret) + [f"{ind}}} catch {c} {{ print({c}) }}"]
        g = self.name("g"); t = r.choice(self.types); a = self.name("a"); keep = self.scope[:]; self.scope = [(n, v, False) for n, v, _ in self.scope] + [(a, t, False)]; d = self.depth; self.depth = 3; self.loop += 1
        inner = self.body(r.randint(1, 3), ind + "    "); u = r.choice(self.types); last = self.expr(u, 1); self.scope = [x for x in keep if x[0] not in self.taken or x[0] in {y[0] for y in self.scope}]; self.depth = d; self.loop -= 1
        out = [f"{ind}let {g} = ({a}: {zt(t)}) => {{"] + inner + [f"{ind}    return {last}", ind + "}"]; n = self.name(); out.append(f"{ind}let {n}: {zt(u)} = {g}({self.expr(t)})"); self.scope.append((n, u, True)); return out
    def program(self):
        r = self.r; out = []; small = self.small
        for name, fs, dflt, _ in self.structs:
            lines = []; seen = False
            for f, t in fs:
                if f in dflt or seen: seen = True; dflt.add(f)
                lines.append(f"    {f}: {zt(t)}" + (f" = {'none' if t[0] == 'opt' else 'set()' if t[0] == 'set' and r.random() < .5 else self.fresh(t, 0)}" if f in dflt else ""))
            out.append(f"struct {name} {{\n" + "\n".join(lines) + "\n}")
        keep = []
        for t in dict.fromkeys(self.types):
            if r.random() < .3: k = self.name("kept"); keep.append((k, ("list", t), False)); out.append(f"let {k}: [{zt(t)}] = []")
        for i in range(r.randint(1, 2) if small else r.randint(3, 7)):
            ps = [(self.name("x"), r.choice(self.types)) for _ in range(r.randint(1, 3))]; t = r.choice(self.types); self.scope = [(n, p, True) for n, p in ps] + keep; b = self.body(r.randint(2, 5) if small else r.randint(1, 7), "    ", t)
            self.scope = [(n, p, True) for n, p in ps] + keep; last = self.expr(t); f = f"go{self.unit * 10 + i}"; out.append(f"fn {f}({', '.join(f'{n}: {zt(p)}' for n, p in ps)}) -> {zt(t)} {{\n    tick()\n" + "\n".join(b) + f"\n    return {last}\n}}"); self.fns.append((f, ps, t))
        m = []; self.scope = keep[:]
        for i in range(r.randint(2, 4) if small else r.randint(3, 8)):
            if r.random() < .6 or not self.fns: m += self.stmt("    ", None); continue
            f = r.choice(self.fns); n = self.name(); c = self.name("e"); m += [f"    let {n}: {zt(f[2])} = {self.fresh(f[2], 1)}", f"    try {{ {n} = {f[0]}({', '.join(self.expr(a) for _, a in f[1])})", f"        print({n}) }} catch {c} {{ print({c}) }}"] if r.random() < self.trouble or self.is_struct(f[2]) else [f"    let {n}: {zt(f[2])} = {self.fresh(f[2], 1)}", f"    try {{ {n} = {f[0]}({', '.join(self.expr(a) for _, a in f[1])}) }} catch {c} {{ print({c}) }}"] + self.show(n, f[2], "    "); self.scope.append((n, f[2], True))
        for n, t, _ in self.scope: m += self.show(n, t, "    ")
        out.append(f"fn unit{self.unit}() {{\n    steps = 0\n" + "\n".join(m) + "\n}"); return "\n".join(out) + "\n"

def program(seed):
    r = random.Random(seed); n = r.choice([1, 12, 12]); units = [Gen(r, u, n > 1).program() for u in range(n)]
    return Z_HEAD + "".join(units) + "fn main() {\n" + "".join(f'    print("unit", {u})\n    try {{ unit{u}() }} catch e {{ print(e) }}\n' for u in range(n)) + "}\n"

def main():
    p = argparse.ArgumentParser(); p.add_argument("package"); p.add_argument("old"); p.add_argument("--n", type=int, default=60); p.add_argument("--seed", type=int, default=1); p.add_argument("--modes", default="plain,check")
    p.add_argument("--rt"); p.add_argument("--rs"); p.add_argument("--show", type=int); p.add_argument("--jobs", type=int, default=2); a = p.parse_args(); d = tempfile.mkdtemp(prefix="mapf-"); c = collections.Counter()
    def run(package, mode, src, exe):
        env = dict(os.environ); env.pop("STRESS", None)
        if mode in ("check", "stress"): env["ZEPTO_ESCAPE"] = "check"
        if mode == "stress": env["ZEPTO_RT"] = os.path.abspath(a.rt)
        b = subprocess.run([package + "/bin/zepto", "build"] + ["--release"] * ("release" in mode) + [src, "-o", exe], capture_output=True, text=True, env=env, timeout=300)
        if b.returncode: return "REFUSED " + (b.stdout + b.stderr).replace(d, "")[:300]
        if "stress" in mode: env["STRESS"] = "7"
        with open(exe + ".out", "w+b") as f:  # some print hundreds of megabytes: the system ends them at 6 MB, and 5 are compared
            try: x = subprocess.run([exe], stdout=f, stderr=subprocess.PIPE, env=env, timeout=120, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (6 << 20, 6 << 20)))
            except subprocess.TimeoutExpired: return "SLOW"
            f.seek(0); said = f.read(5 << 20)
        if len(said) == 5 << 20: return "0 much\n" + said.decode("utf-8", "replace")
        return f"{x.returncode}\n" + said.decode("utf-8", "replace") + (x.stderr.decode("utf-8", "replace").replace(d, "")[:300] if x.returncode else "")
    def one(seed):
        src = f"{d}/p{seed}.zepto"; open(src, "w").write(program(seed)); want = run(a.old, "plain", src, f"{d}/p{seed}-old"); res = []
        for m in a.modes.split(","):
            got = run(a.rs if m == "releasestress" else a.package, m, src, f"{d}/p{seed}-{m}"); same = got == want or got[:7] == want[:7] == "REFUSED"
            res.append((m, "same" if same else "slow" if "SLOW" in (got, want) else "OTHER", got))
        for f in os.listdir(d):
            if f.startswith(f"p{seed}-"): os.remove(f"{d}/{f}")
        return seed, want, res
    if a.show is not None: print(program(a.show)); return 0
    bad = 0
    with ThreadPoolExecutor(a.jobs) as pool:
        for seed, want, res in pool.map(one, range(a.seed, a.seed + a.n)):
            c["refused" if want.startswith("REFUSED") else "ended by a failure" if want[0] != "0" else "much output" if want.startswith("0 much") else "cut at 6,000 steps" if want.endswith("END\n") else "through"] += 1; c["lines"] += want.count("\n")
            if want.startswith("REFUSED"): print(seed, want.replace("\n", " ")[:260], flush=True)
            for m, r, got in res:
                c[f"{m} {r}"] += 1
                if r == "OTHER":
                    bad = 1; w, g = want.split("\n"), got.split("\n"); i = next((i for i in range(min(len(w), len(g))) if w[i] != g[i]), min(len(w), len(g))); print(f"OTHER seed {seed} {m} line {i}: right {w[i:i + 1]} but {g[i:i + 2]}   {d}/p{seed}.zepto", flush=True)
    print(f"seeds {a.seed}..{a.seed + a.n - 1}: " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())))
    if not bad: shutil.rmtree(d)
    return bad
if __name__ == "__main__": sys.exit(main())
