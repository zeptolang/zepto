#!/usr/bin/env python3
"""find, all and count by several conditions, also as len(T.all(...)): after every step of random routes the program compares them with a look at every row. Steps change
rows of all kinds, are refused, are caught, happen inside of each other, are undone with their route. While a change is open the answers are only printed, and OLD has to print the same.
usage: index_exact.py PACKAGE [OLD] [--n 20] [--seed 1] [--release] [--rt STRESS] [--show SEED]"""
import argparse, os, random, re, subprocess, sys, tempfile
COL = {"a": ["0", "1", "2", "3", "k", "k % 3"], "b": ['"x"', '"y"', '"z"', 'f"w{k % 3}"'], "c": ["0.0", "-0.0", "1.5", 'float("nan")', "float(k % 3)"], "d": ["none", "1", "2", "k % 3"], "e": ["Small", "Large", "Huge", "if k % 2 == 0 { Large } else { Huge }"],
       "f": ["(0, 0)", "(1, 2)", "(k % 3, 0)"], "g": ["[]", "[1]", "[1, k % 3]"], "h": ["true", "false"]}
NOT = "g"  # columns that cannot be searched
HEAD = '''enum Kind { Small, Large, Huge }
struct In {
    n: int = 0
    t: [int] = []

    fn plus(self, k: int) -> int { return self.n + k }
    fn add(self, k: int) -> int {
        self.n += k
        self.t.append(k)
        return self.n
    }
    fn bad(self, k: int) -> int {
        self.n += 1
        if k % 2 == 0 { fail(409, "bad") }
        self.t.append(k)
        return k
    }
    fn deep(self, k: int, r: A) -> int {
        self.n += 1
        r.a = k % 4
        show(k)
        r.b = f"w{k % 3}"
        self.t.append(show(k))
        if k % 3 == 0 { fail(410, "deep") }
        return k
    }
}
table A {
    a: int(-90..90) = 0
    b: str = "x"
    c: float = 0.0
    d: int? = none
    e: Kind = Small
    f: (int, int) = (0, 0)
    g: [int](..6) = []
    h: bool = false
    i: In = In()
    u: str unique
    unique(a, b, u)
}
let looks = 0
let wrong = 0
let names = 0
fn name() -> str {
    names += 1
    return f"u{names}"
}
fn row(k: int) -> A {
    let all_ = list(A)
    if len(all_) == 0 { return A.add(u=name(), a=k % 4) }
    return all_[k % len(all_)]
}
fn id_of(r: A?) -> int { return if r == none { 0 } else { r!.id } }
fn same(what: str, k: int, got: [A], first: A?, n: int, m: int, want: [A]) {
    looks += 1
    let ids = [r.id for r in want]
    let head = if len(want) == 0 { none } else { want[0].id }
    let one = if first == none { none } else { first!.id }
    if [r.id for r in got] != ids or n != len(want) or m != len(want) or one != head {
        wrong += 1
        print("WRONG", what, k, [r.id for r in got], one, n, m, "but", ids)
    }
}
'''
class Gen:
    def __init__(s, seed): s.r = random.Random(seed)
    def conds(s): cs = s.r.sample([c for c in COL if c not in NOT], s.r.choice([1, 2, 2, 2, 3, 4])); return [(c, s.r.choice(COL[c])) for c in cs]
    def look(s, name, n, show):
        o = [f"fn {name}(k: int) -> int {{"]
        for j in range(n):
            cs = s.conds(); arg = ", ".join(f"{c}={v}" for c, v in cs); cond = " and ".join(f"r.{c} == {v}" for c, v in cs); id_ = s.r.random() < .15
            if id_: arg, cond = ("id=k, " + arg, "r.id == k and " + cond) if s.r.random() < .5 else (arg + ", id=k", cond + " and r.id == k")
            if show: o.append(f"    print({j}, [r.id for r in A.all({arg})], A.count({arg}), len(A.all({arg})), id_of(A.find({arg})))")
            else: o.append(f"    same({j}, k, A.all({arg}), A.find({arg}), A.count({arg}), len(A.all({arg})), [r for r in A if {cond}])".replace("same(", 'same("').replace(", k, A.all", '", k, A.all', 1))
        return "\n".join(o + ["    return k", "}"]) + "\n"
    def step(s, d, open_=False):
        r = s.r; v = f"r{r.randrange(3)}"; k = r.choice(["k", "k + 1", str(r.randrange(9)), "look(k)" if not open_ else "show(k)", "look2(k + 1)" if not open_ else "show(k)"]); c = r.choice(list(COL)); pad = "    "
        x = r.randrange(22)
        if x < 5: return [f"{v}.{c} = {r.choice(COL[c])}"]
        if x == 5: return [f"{v}.a = {k} % 5"]
        if x == 6: return [f"{v}.a += 1"]
        if x == 7: return [f"{v}.g.append({k} % 4)"]
        if x == 8: return [f"if len({v}.g) > 0 {{ {v}.g.pop() }}"]
        if x == 9: return [f"{v}.i.add({k})"]
        if x == 10: return [f"{v}.i.bad({k})"]
        if x == 11: return [f"{v}.i.deep({k}, {r.choice(['r0', 'r1', 'r2'])})"]
        if x == 12: return [f"t += {v}.i.plus({k})"]
        if x == 13: return [f"{v}.u = {r.choice(['r0', 'r1', 'r2'])}.u"]
        if x == 14: return [f"{v}.a = 900"]
        if x == 15: return [f"r{r.randrange(3)} = A.add(u=name(), a={k} % 4, {c}={r.choice(COL[c])})" if c != "a" else "A.add(u=name(), a=2)"]
        if x == 16: return [f"{v}.delete()", f"{v} = row(k)"]
        if c in NOT: c = "d"
        if x == 17 and d: return [f"for x in A.all({c}={r.choice(COL[c])}) {{"] + [pad + "x.a = (x.a + 1) % 5", pad + r.choice(["look(x.a)", "x.b = \"y\"", "x.delete()"])] + ["}"]
        if x < 21 and d: return ["try {"] + [pad + q for _ in range(r.randint(1, 3)) for q in s.step(d - 1)] + ["} catch e {", pad + "print(e)", pad + "look(k)", "}"]
        return ["look(k)", "look2(k)"]
    def program(s, script=False):
        o = [HEAD, s.look("look", 5, False), s.look("look2", 5, False), s.look("show", 4, True)]; n = 6
        for j in range(n):
            o.append(f'route POST "/r{j}/{{k}}" (k: int) -> int {{\n    let t = 0\n    let r0 = row(k)\n    let r1 = row(k + 1)\n    let r2 = row(k * 7)\n' + "\n".join("    " + q for _ in range(s.r.randint(3, 8)) for q in s.step(2)) + (f'\n    if k % 3 == {s.r.randrange(3)} {{ fail(409, "undone") }}' if s.r.random() < .5 else "") + "\n    look(k)\n    return t\n}\n")
        o.append('test "all" {\n    for q in range(12) { A.add(u=name(), a=q % 4, b=["x", "y", "w1"][q % 3], c=float(q % 2), d=if q % 2 == 0 { none } else { q % 3 }, e=if q % 3 == 0 { Large } else { Small }, h=q > 5) }\n    for k in range(30) {\n' + f"        let a = if k % 2 == 0 {{ call(\"POST\", f\"/r{{k * {s.r.choice([1, 5, 7])} % {n}}}/{{k}}\") }} else {{ call(\"POST\", f\"/r{{k % {n}}}/{{k * 3}}\") }}\n        print(k, a.status, a.body)\n        look(k)\n        look2(k)\n        show(k)\n    }}\n    print(\"looks\", looks, \"wrong\", wrong, len(A))\n}}\nfn main() {{}}\n")
        t = "\n".join(o)
        if script:  # --release knows no `zepto test`: the routes are functions, and what one that fails has changed stays
            for j in range(n): t = t.replace(f'route POST "/r{j}/{{k}}" (k: int)', f"fn r{j}(k: int)")
            t = t.replace('test "all" {', "fn main() {").replace("fn main() {}\n", "").replace("print(k, a.status, a.body)", "print(k, a)")
            t = re.sub(r'call\("POST", f"/r\{(.*?)\}/\{(.*?)\}"\)', lambda m: f"go({m[1]}, {m[2]})", t)
            t += "fn go(j: int, k: int) -> str {\n    try {\n" + "".join(f"        if j == {j} {{ return str(r{j}(k)) }}\n" for j in range(n)) + '    } catch e { return str(e) }\n    return ""\n}\n'
        return t
def run(pk, f, a, stress=False, old=False):
    e = {**os.environ, **({"ZEPTO_RT": os.path.abspath(a.rt), "STRESS": "3"} if stress else {})}
    if old: e.pop("ZEPTO_RT", None)  # the judge has its own runtime
    if a.release:
        q = subprocess.run([pk + "/bin/zepto", "build", "--release", f, "-o", f + ".x"], capture_output=True, text=True, env=e)
        if q.returncode: return (q.stdout + q.stderr) + ": error: "
    try: q = subprocess.run([f + ".x"] if a.release else [pk + "/bin/zepto", "test", f], capture_output=True, text=True, env=e, timeout=300, cwd=os.path.dirname(f))
    except subprocess.TimeoutExpired: return "too long"
    return (q.stdout + q.stderr).replace(os.path.dirname(f), "")
if __name__ == "__main__":
    o = argparse.ArgumentParser(); o.add_argument("package"); o.add_argument("old", nargs="?"); o.add_argument("--n", type=int, default=20); o.add_argument("--seed", type=int, default=1); o.add_argument("--release", action="store_true"); o.add_argument("--rt"); o.add_argument("--show", type=int); a = o.parse_args()
    if a.show is not None: print(Gen(a.show).program()); sys.exit()
    bad = refused = looks = 0
    for s in range(a.seed, a.seed + a.n):
        with tempfile.TemporaryDirectory() as d:
            f = d + "/main.zepto"; open(f, "w").write(Gen(s).program(a.release)); x = run(os.path.abspath(a.package), f, a)
            if ": error: " in x: refused += 1; print("seed", s, "refused", x[:600]) if refused < 3 else None; continue
            m = re.search(r"looks (\d+) wrong (\d+)", x)
            if not m or m[2] != "0": bad += 1; print("seed", s, "WRONG", [l for l in x.split("\n") if "WRONG" in l][:3] or x[-500:])
            else: looks += int(m[1])
            for name, y in ([("old", run(os.path.abspath(a.old), f, a, old=True))] if a.old else []) + ([("stress", run(os.path.abspath(a.package), f, a, True))] if a.rt else []):
                if y != x: bad += 1; i = next((i for i, (p, q) in enumerate(zip(x.split("\n"), y.split("\n"))) if p != q), 0); print("seed", s, "differs from", name, x.split("\n")[i][:200], "|", y.split("\n")[i][:200])
    print(f"{a.n - refused} programs, {looks} looks, {refused} refused, {bad} wrong"); sys.exit(1 if bad or not looks else 0)
