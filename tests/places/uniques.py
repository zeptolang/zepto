"""`unique` on random types, as a column and as unique(a, b), and sets and maps with such keys, against a list that is searched with ==.
usage: uniques.py PACKAGE [--n 40] [--seed 1] [--release] [--show SEED]     ZEPTO_RT and STRESS as in frames.py
The program holds the answer itself: `==` compares values and knows no hashes. Floats: 0.0 == -0.0, and nan is equal to nothing."""
import argparse, os, random, subprocess, sys, tempfile
class Make:
    def __init__(self, seed, nan=True): self.r = random.Random(seed); self.enums = []; self.nan = nan
    def type(self, d=2, key=False):
        r = self.r; k = r.choice((["int", "str", "bool", "float"] + ["tuple"] * (2 * (d > 0))) if key else ["int", "big", "str", "bool", "float", "big"] + ["opt", "tuple", "enum", "opt", "tuple"] * (d > 0))
        if k == "opt": t = self.type(d - 1, key); return t if t.endswith("?") else t + "?"
        if k == "tuple": return "(" + ", ".join(self.type(d - 1, key) for _ in range(r.choice([2, 2, 3]))) + ")"
        if k == "enum" and not key:
            n = f"E{len(self.enums)}"; self.enums.append(None); i = int(n[1:]); vs = [("A" + n, [])]
            for v in "BCD"[:r.choice([1, 2, 3])]: vs.append((v + n, [self.type(d - 1) if r.random() < .8 else r.choice(["[int]", "{str: int}", "{int}"]) for _ in range(r.choice([1, 1, 2]))]))
            if r.random() < .3: vs.append(("R" + n, [n + "?"]))
            self.enums[i] = vs; return n
        return "int" if k == "enum" else k
    def value(self, t, d=3):
        """The same value may be written in more than one way."""
        r = self.r
        if t.endswith("?"): return "none" if r.random() < .35 else self.value(t[:-1], d)
        if t == "int": return r.choice(["0", "1", "-1", "2", "(1 + 1)", "9223372036854775807", "(-9223372036854775807 - 1)"])
        if t == "bool": return r.choice(["true", "false", "(1 > 0)"])
        if t == "float": return r.choice(["0.0", "(-0.0)", "1.5", "(3.0 / 2.0)"] + ["nan()", "inf()"] * self.nan)
        if t == "str": return r.choice(['""', '"a"', '"ab"', '("a" + "b")', '"a long text of more than sixteen"', '("a long text of " + "more than sixteen")', '"A".lower()'])
        if t == "big": return r.choice(["big(0)", "(-big(0))", "big(5)", "big(-5)", "(big(2) ** 64)", "(big(18446744073709551615 // 1) + 1)" if False else "(big(4294967296) * big(4294967296))", "(big(2) ** 63)", "-(big(2) ** 64)", "(big(2) ** 200 + 1)", "(big(2) ** 200)", "(big(2) ** 200 - big(2) ** 200)", "(big(7) - big(2))"])
        if t[0] == "(": return "(" + ", ".join(self.value(x, d) for x in split(t[1:-1])) + ")"
        if t[0] == "E":
            v, ps = r.choice(self.enums[int(t[1:])] if d else self.enums[int(t[1:])][:1]); return v + ("(" + ", ".join(self.value(p, d - 1) for p in ps).replace("nan()", "inf()") + ")" if ps else "")  # e == e is true for an enum with a nan: the same value in memory
        if t == "[int]": return r.choice(["[]", "[1]", "[1, 2]", "([1] + [2])"])
        if t == "{str: int}": return r.choice(["{}", '{"a": 1}', '{"a": 1, "b": 2}', '{"b": 2, "a": 1}'])
        if t == "{int}": return r.choice(["{1}", "{1, 2}", "{2, 1}"])
        raise KeyError(t)
def split(s):
    out, d, b = [], 0, ""
    for c in s:
        d += c in "([{"; d -= c in ")]}"
        if c == "," and d == 0: out.append(b.strip()); b = ""
        else: b += c
    return out + [b.strip()]
def program(seed):
    m = Make(seed); a, b, p, q, k = m.type(), m.type(), m.type(1), m.type(), m.type(2, True)
    vals = lambda t, n: "[" + ", ".join(m.value(t) for _ in range(n)) + "]"; z = []
    names = "a b p q".split(); ts = [a, b, p, q]
    for i, vs in enumerate(m.enums): z.append(f"enum E{i} {{ " + ", ".join(v + ("(" + ", ".join(f"x{j}: {t}" for j, t in enumerate(ps)) + ")" if ps else "") for v, ps in vs) + " }")
    z.append(f"table T {{ a: {a} unique, note: int = 0 }}\ntable P {{ p: {p}, q: {q}, note: int = 0, unique(p, q) }}\ntable B {{ b: {b} unique, big: big unique }}")
    z.append(f"""fn nan() -> float {{ return inf() - inf() }}
fn inf() -> float {{ return 1e308 * 10.0 }}
fn as() -> [{a}] {{ return {vals(a, 22)} }}
fn bs() -> [{b}] {{ return {vals(b, 14)} }}
fn ps() -> [{p}] {{ return {vals(p, 9)} }}
fn qs() -> [{q}] {{ return {vals(q, 9)} }}
fn ks() -> [{k}] {{ return {vals(k, 24)} }}
fn ok(f: fn()) -> bool {{ try {{ f() }} catch e {{
        if "already taken" not in e {{ print("ANOTHER ERROR", e) }}
        return false }}
    return true }}
fn same(what: str, want: bool, got: bool) {{ if want != got {{ print("WRONG", what, "should be", want) }} }}
fn as_bigs(i: int) -> big {{ return big(2) ** (i % 5 * 40) }}
test "one column" {{
    let has: {{int: {a}}} = {{}}
    let l = as()
    let more = as()
    for round in range(6) {{
        for i in range(len(l)) {{
            let v = if i % 2 == 0 {{ l[i] }} else {{ more[i] }}
            let free = not any([v == x for x in has.values()])
            let n = (i * 7 + round * 5) % 11
            if n < 5 {{
                let id = 0
                same(f"add {{v}} {{round}}", free, ok(() => {{ id = T.add(a=v).id }}))
                if id > 0 {{ has[id] = v }}
            }} elif n < 8 and len(has) > 0 {{
                let id = has.keys()[(i + round) % len(has)]
                let others = not any([v == has[x] for x in has.keys() if x != id])
                same(f"set {{id}} {{v}} {{round}}", others, ok(() => {{ T.get(id)!.a = v }}))
                if others {{ has[id] = v }}
                same("another column", true, ok(() => {{ T.get(id)!.note += 1 }}))
                same("the same again", true, ok(() => {{
                    let r = T.get(id)!
                    r.a = r.a
                }}))
            }} elif n < 10 and len(has) > 3 {{
                let id = has.keys()[(i + round) % len(has)]
                T.get(id)!.delete()
                has.remove(id)
            }} else {{
                same("half a change", true, ok(() => {{
                    for r in T.all()[:1] {{ r.note = 0 - r.note }}
                }}))
            }}
        }}
    }}
    same("rows", true, len(T) == len(has) and all([str(T.get(i)!.a) == str(has[i]) for i in has.keys()]))
}}
test "two columns" {{
    let has: [({p}, {q})] = []
    let ids: [int] = []
    for i, p in enumerate(ps()) {{
        for j, q in enumerate(qs()) {{
            let free = not any([p == x[0] and q == x[1] for x in has])
            if (i + j) % 3 > 0 or len(ids) == 0 {{
                let id = 0
                same(f"add {{p}} {{q}}", free, ok(() => {{ id = P.add(p=p, q=q).id }}))
                if id > 0 {{
                    has.append((p, q))
                    ids.append(id)
                }}
            }} else {{
                let k = (i * 5 + j) % len(ids)
                let was = has[k][1]  # two changes: the row between them counts too
                let others = not any([p == x[0] and (q == x[1] or was == x[1]) for n, x in enumerate(has) if n != k])
                same(f"set {{p}} {{q}}", others, ok(() => {{
                    let r = P.get(ids[k])!
                    r.note += 1
                    r.p = p
                    r.q = q
                }}))
                let r = P.get(ids[k])!
                has[k] = (r.p, r.q)
            }}
        }}
    }}
}}
test "two unique columns" {{
    let has: [({b}, big)] = []
    for i, b in enumerate(bs()) {{
        let n = as_bigs(i)
        let free = not any([b == x[0] or n == x[1] for x in has])
        same(f"add {{b}} {{n}}", free, ok(() => {{ B.add(b=b, big=n) }}))
        if free {{ has.append((b, n)) }}
    }}
}}
test "keys" {{
    let m: {{{k}: int}} = {{}}
    let s: {{{k}}} = set()
    let l: [({k}, int)] = []
    for i, x in enumerate(ks()) {{
        let at = -1
        for j, y in enumerate(l) {{ if y[0] == x {{ at = j }} }}
        same(f"in a map {{x}}", at >= 0, x in m)
        same(f"in a set {{x}}", at >= 0, x in s)
        same(f"value {{x}}", true, (m.get(x) ?? -1) == (if at < 0 {{ -1 }} else {{ l[at][1] }}))
        if i % 5 == 4 and at >= 0 {{
            m.remove(x)
            s.remove(x)
            l.pop(at)
        }} else {{
            m[x] = i
            s.add(x)
            if at < 0 {{ l.append((x, i)) }} else {{ l[at] = (x, i) }}
        }}
        same("sizes", true, len(m) == len(l) and len(s) == len(l))
    }}
}}
fn main() {{}}
""")
    return "\n".join(z)
if __name__ == "__main__":
    o = argparse.ArgumentParser(); o.add_argument("package"); o.add_argument("--n", type=int, default=40); o.add_argument("--seed", type=int, default=1); o.add_argument("--release", action="store_true"); o.add_argument("--show", type=int); o.add_argument("-v", action="store_true"); a = o.parse_args()
    if a.show is not None: print(program(a.show)); sys.exit()
    d = tempfile.mkdtemp(); good = bad = refused = 0
    for s in range(a.seed, a.seed + a.n):
        f = f"{d}/u{s}.zepto"; z = program(s)
        if a.release:  # `zepto test` has no --release: the tests as functions
            for i, t in enumerate(("one column", "two columns", "two unique columns", "keys")): z = z.replace(f'test "{t}" {{', f"fn test{i}() {{")
            z = z.replace("fn main() {}", 'fn main() {\n    test0()\n    test1()\n    test2()\n    test3()\n    print("4 tests")\n}')
        open(f, "w").write(z); r = subprocess.run([a.package + "/bin/zepto"] + (["build", "--release", f, "-o", f[:-6]] if a.release else ["test", f]), capture_output=True, text=True)
        if a.release and r.returncode == 0: r = subprocess.run([f[:-6]], capture_output=True, text=True)
        out = r.stdout + r.stderr
        if ": error: " in out: refused += 1; print(f"seed {s} REFUSED: {out.strip()[:400]}") if refused < 4 or a.v else None
        elif r.returncode or "WRONG" in out or "ANOTHER" in out or "4 tests" not in out: bad += 1; print(f"seed {s} BAD: " + " | ".join([x.strip() for x in out.split(chr(10)) if "WRONG" in x or "ANOTHER" in x or "FAIL" in x or "error" in x][:4])[:600] or out[-300:])
        else: good += 1
    print(f"{os.path.basename(a.package)} seeds {a.seed}..{a.seed + a.n - 1}: {good} right, {bad} bad, {refused} refused by the compiler"); sys.exit(bad > 0)
