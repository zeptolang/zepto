#!/usr/bin/env python3
"""Loops that call own functions and make lists longer, with the same list under two names: a release build with fast copies
must print what one without them prints, fail in the same line, and find no wrong proof (ZEPTO_LOOPS=check).
usage: loop_calls.py PACKAGE [--n 20] [--seed 1] [--jobs 2] [--fns 40] [--own] [--show SEED] [--old PACKAGE2]"""
import argparse, concurrent.futures, os, random, re, subprocess, sys, tempfile

HEAD = """struct Q { ys: [int] = [], k: int = 0 }
struct P { xs: [int] = [], s: str = "", n: int = 0, q: Q = Q(), rows: [[int]] = [], names: [str] = [] }
let gl: [int] = []
let gs = ""
let gn = 0
let gp = P()
let gg: [[int]] = []
fn sig(xs: [int]) -> str {
    let h = 7
    for x in xs { h = (h * 31 + x) % 1000003 }
    return f"{len(xs)}:{h}"
}
"""

class Gen:
    def __init__(s, seed, fns):
        s.r = random.Random(seed); s.fns = fns; s.helpers = []; s.calm = s.r.random() < 0.55  # nothing gets shorter or is replaced
        s.k = 0; s.replace_field = not s.calm and s.r.random() < 0.5  # then p.xs does not lie in its struct
        s.short = "" if s.calm else s.r.choice(["pop", "clear", "swap", "row", "global", "cut", "all"])

    def name(s, p): s.k += 1; return f"{p}{s.k}"
    def pick(s, *xs): return s.r.choice(xs)

    # --- helpers ---
    def list_(s): return s.pick("a", "b", "p.xs", "p.q.ys", "gl", "gp.xs", "g[0]", "g[k % len(g)]", "p.rows[0]")
    def small(s, d=0):
        r = s.r; x = r.random(); L = s.list_()
        if x < 0.2: return [f"{L}.append(k)"]
        if x < 0.25: return [f"{L}.extend([k, 2])"]
        if x < 0.32: return [s.pick("p.n += 1", "p.n = k % 5", "p.q.k += 1", "p.n = -p.n")]
        if x < 0.38: return [s.pick("gn += 1", "gn = k % 7", "gn -= 1")]
        if x < 0.43: return [s.pick("g.append([k, k + 1])", "p.rows.append([k])", "gg.append([k])")]
        if x < 0.5: return [f"if len({L}) > 1 {{ {L}[k % 2] = k }}"]
        if x < 0.55: return [s.pick('p.s += "x"', 'gs += "y"', 'p.names.append(f"n{k}")', 'if len(p.names) > 0 { p.names[0] += "z" }')]
        if x < 0.6: z = s.name("z"); return [f"let {z} = [k, 1]", f"{z}.append(2)", s.pick(f"{z}.pop()", f"{z}.clear()", f"t += {z}[0]", f"t += sum([w * 2 for w in {z}])")]
        if x < 0.65: return [f"for w in {L} {{ t += w % 3 }}"]
        if x < 0.68: return [f"for i in range(len({L})) {{ {L}[i] = {L}[i] + 1 }}"]
        if x < 0.72: return [s.pick('t += len(f"{k} {t}")', f"t += sorted({L} + [1])[0]", f"t += {{1: k}}.get(k % 3, 5)", f"t += len({L}[:3])", 't += len(",".join(p.names))')]
        if x < 0.76 and d < 1: return ["if k % 3 == 1 {"] + ["    " + q for q in s.small(d + 1)] + ["}"]
        if x < 0.79: v = s.name("o"); return [f"let {v} = if k % 2 == 0 {{ P(xs=[k]) }} else {{ p }}", s.pick(f"{v}.n = k % 4", f"{v}.xs.append(k)", f"{v}.q.k = 3", f"{v}.s = \"q\"")]
        if s.helpers and x < 0.92: return [s.call("k")]
        if s.calm: return ["t += k"]
        return s.shorter("k")

    def shorter(s, k):
        L = s.list_().replace("k %", f"({k}) %"); w = s.short if s.short != "all" else s.pick("pop", "clear", "swap", "row", "global", "cut")
        if w == "pop": return [f"if len({L}) > 3 {{ {L}.pop({s.pick('', '0', '-1')}) }}"]
        if w == "clear": return [f"if ({k}) % 5 == 3 {{ {L}.clear() }}"]
        if w == "swap": return ["if len(g) > 1 { g[0], g[1] = g[1], g[0] }"]
        if w == "row": return [s.pick(f"g[({k}) % len(g)] = [{k}]", f"p.rows[0] = [{k}, 1]", f"p.q = Q(ys=[{k}])", "g[0] = g[0][:2]")]
        if w == "global": return [s.pick(f"gl = [{k}]", "gl = gl[:4]", f"gp = P(xs=[{k}], rows=[[1]])", 'gs = "s"', 'gs = gs[1:]')]
        return [f"p.xs = [{k}, 3]" if s.replace_field else f"if len(p.names) > 0 {{ p.names[0] = \"\" }}"]

    def call(s, k):
        h = s.r.choice(s.helpers); a = s.pick("a", "a", "b", "p.xs", "gl", "g[0]", "[1, 2]"); b = s.pick("b", "b", "a", "p.q.ys", "gp.xs", "g[0][:]")
        return f"t += {h}({a}, {b}, {s.pick('p', 'p', 'p', 'gp', 'P(rows=[[1]])')}, {s.pick('g', 'g', 'gg', 'p.rows')}, {k})"

    def helper(s):
        h = s.name("h"); rec = s.r.random() < 0.25; body = ["let t = 0"]
        for _ in range(s.r.randint(1, 3)): body += s.small()
        if rec: body += [f"if k > 0 {{ t += {h}({s.pick('a, b', 'b, a', 'a, a')}, p, g, {s.pick('k - 1', 'k // 2', 'min(k - 1, 3)')}) }}"]
        s.helpers.append(h)
        return f"fn {h}(a: [int], b: [int], p: P, g: [[int]], k: int) -> int {{\n" + "\n".join("    " + q for q in body) + "\n    return t % 1000\n}\n"

    # --- the loops ---
    def L(s, c): return s.r.choice(c["lists"])
    def limit(s, c):
        L = s.L(c); x = s.r.random()
        if x < 0.4: return f"len({L})"
        if x < 0.5: return f"len({L}) - {s.pick(1, 2)}"
        if x < 0.62: return "n"
        if x < 0.7: return f"min(n, len({L}))"
        if x < 0.78: return s.pick("p.n", "gn", "p.q.k", "gp.n")
        if x < 0.84: return f"n + len({L})"
        if x < 0.9: return f"len({s.pick('gs', 'p.s')})"
        if c["lens"]: return s.r.choice(c["lens"])
        return f"{s.r.randint(0, 9)}"

    def index(s, c, L):
        i = s.r.choice(c["ivs"]) if c["ivs"] else "0"; x = s.r.random()
        if c["lens"] and s.r.random() < 0.3:  # lengths of two times
            m = s.r.choice(c["lens"]); K = s.pick(L, L, s.L(c)); return s.pick(f"{i} + len({K}) - {m}", f"{i} + {m} - len({K})", f"len({K}) - {m}", f"{m} - len({K})", f"{m} - 1 - {i}", f"len({K}) - 1 - {m}", f"{m}", f"{m} + {i} - len({K}) + 1")
        if x < 0.45: return i
        if x < 0.53: return f"{i} + {s.pick(1, 1, 2, 'n')}"
        if x < 0.6: return f"{i} - {s.pick(1, 1, 2)}"
        if x < 0.68: return f"len({L}) - 1 - {i}"
        if x < 0.72: return f"len({L}) - 1"
        if x < 0.75: return "-1"
        if x < 0.78: return "0"
        if x < 0.82: return f"{i} * 2"
        if x < 0.85: return "n"
        if x < 0.9 and len(c["ivs"]) > 1: return f"{c['ivs'][0]} * {s.pick('n', '2', '3')} + {c['ivs'][-1]}"
        if x < 0.95 and c["lens"]: return f"{s.r.choice(c['lens'])} - 1"
        return f"{i} % {s.pick(3, 5)}"

    def elem(s, c):
        if s.r.random() < 0.12:
            t = s.pick("gs", "p.s"); return f"ord({t}[{s.index(c, t)}])"
        L = s.L(c); return f"{L}[{s.index(c, L)}]"

    def cond(s, c):
        i = s.r.choice(c["ivs"]) if c["ivs"] else "n"; x = s.r.random(); L = s.L(c)
        if x < 0.35: return f"{i} < len({L})"
        if x < 0.42: return f"{i} + 1 < len({L})"
        if x < 0.5: return f"{i} > 0"
        if x < 0.55: return f"0 < {i} and {i} < len({L})"
        if x < 0.6: return f"{i} >= len({L}) or {i} == 2"
        if x < 0.7 and c["lens"]: return f"{i} < {s.r.choice(c['lens'])}"
        if x < 0.8: return f"t % {s.pick(2, 3)} == 1"
        if x < 0.9: return f"{i} % 2 == 0"
        return f"{i} < n"

    def block(s, c, n, d):
        c = {**c, "lens": list(c["lens"]), "lists": list(c["lists"])}; out = []
        for _ in range(n): out += s.stmt(c, d)
        return out

    def stmt(s, c, d):
        x = s.r.random(); r = s.r
        if x < 0.27: return [f"t = (t * 31 + {s.elem(c)}) % 1000003"]
        if x < 0.32: L = s.L(c); return [f"{L}[{s.index(c, L)}] {s.pick('=', '+=')} t % 9"]
        if x < 0.44: L = s.L(c); return [f"{L}.append({s.pick('t % 7', s.r.choice(c['ivs'] or ['n']), 'n')})"]
        if x < 0.47: L = s.L(c); return [f"{L}.extend({s.pick('[1, t % 5]', f'{s.L(c)}[:2]')})"]
        if x < 0.61: return [s.call(r.choice((c["ivs"] or ["n"]) + ["n", "t % 6"]))]
        if x < 0.65: m = s.name("m"); L = s.L(c); c["lens"].append(m); return [f"let {m} = len({L})", s.pick(f"{L}.append(t % 7)", f"if {s.cond(c)} {{ {L}.append(3) }}", s.call("n")), f"t += {s.elem({**c, 'lists': [L, L, s.L(c)], 'lens': [m]})}"]
        if x < 0.68: m = s.name("m"); L = s.L(c); q = f"let {m} = len({L})"; c["lens"].append(m); return [q]
        if x < 0.7: m = s.name("e"); L = s.pick("g[0]", "p.rows[0]", "p.xs", "gl", "g[-1]"); c["lists"].append(m); return [f"let {m} = {L}"]
        if x < 0.73: return [s.pick("p.n += 1", "gn += 1", "gn = t % 5", "p.q.k = n", 'gs += "k"', 'p.s += "v"', 'p.names.append(f"{t}")')]
        if x < 0.75 and c["loop"]: return [f"if {s.cond(c)} {{ {s.pick('break', 'continue') if c['loop'] == 'for' else 'break'} }}"]
        if x < 0.77 and not s.calm: return s.shorter("t")
        if x < 0.8 and d < 3: return ["try {"] + ["    " + q for q in s.block(c, 1, d + 1)] + ["} catch e {", "    t += len(e)", "}"]
        if x < 0.93 and d < 3:
            out = [f"if {s.cond(c)} {{"] + ["    " + q for q in s.block(c, r.randint(1, 3), d + 1)]
            if r.random() < 0.35: out += ["} else {"] + ["    " + q for q in s.block(c, r.randint(1, 2), d + 1)]
            return out + ["}"]
        if d < 2 and len(c["ivs"]) < 3: return s.loop(c, d + 1)
        return [f"t += {s.elem(c)}"]

    def loop(s, c, d):
        i = s.name("i"); x = s.r.random(); n = s.r.randint(1, 5); c2 = {**c, "ivs": c["ivs"] + [i]}
        if x < 0.45:
            a = s.limit(c); y = s.r.random(); lo = s.pick("0", "1", "2", "n - 2", "p.n")
            rng = f"range({a})" if y < 0.6 else f"range({lo}, {a})" if y < 0.8 else f"range({lo}, {a}, {s.pick(2, 3)})" if y < 0.9 else f"range({a} - 1, -1, -1)"
            return [f"for {i} in {rng} {{"] + ["    steps += 1", "    if steps > 400 { break }"] + ["    " + q for q in s.block({**c2, "loop": "for"}, n, d)] + ["}"]
        if x < 0.55:
            v = s.name("v"); return [f"for {i}, {v} in enumerate({s.L(c)}) {{"] + [f"    t += {v} % 5", "    steps += 1", "    if steps > 400 { break }"] + ["    " + q for q in s.block({**c2, "loop": "for"}, n, d)] + ["}"]
        down = s.r.random() < 0.2
        head = f"let {i} = {s.limit(c)} - 1" if down else f"let {i} = {s.pick('0', '0', '0', '1', 'n')}"
        test = f"{i} >= 0" if down else f"{i} < {s.limit(c)}"
        if s.r.random() < 0.2: test += f" and {s.cond(c2)}"
        guard = ["    steps += 1", "    if steps > 400 { break }"] if s.r.random() < 0.5 else []
        if not guard: test = f"steps < 400 and {test}"; guard = ["    steps += 1"]
        return [head, f"while {test} {{"] + guard + ["    " + q for q in s.block({**c2, "loop": "while"}, n, d)] + [f"    {i} {'-=' if down else '+='} {s.pick(1, 1, 1, 2)}", "}"]

    def test(s):
        f = s.name("f"); c = {"lists": ["a", "b", "p.xs", "p.q.ys", "gl", "gp.xs", "g[0]"], "ivs": [], "lens": [], "loop": ""}
        c["lists"] = s.r.sample(c["lists"], s.r.randint(1, 4)); body = ["let t = 0", "let steps = 0"]
        if s.r.random() < 0.4: body.append(f"let c = {s.pick('a', 'p.xs', 'g[0]', 'gl', 'p.q.ys')}"); c["lists"].append("c")
        if s.r.random() < 0.3: body.append(f"let m = len({s.L(c)})"); c["lens"].append("m")
        for _ in range(s.r.randint(1, 2)): body += s.loop(c, 0)
        return f, f"fn {f}(a: [int], b: [int], p: P, g: [[int]], n: int) -> int {{\n" + "\n".join("    " + q for q in body) + "\n    return t\n}\n"

    def program(s):
        out = [HEAD] + [s.helper() for _ in range(s.r.randint(3, 8))]; names = []
        for _ in range(s.fns):
            f, text = s.test(); names.append(f); out.append(text)
        out.append("""fn world(way: int) -> (P, [[int]], [int], [int]) {
    let p = P(xs=range(way % 4 * 3), s="field"[:way % 6], n=way % 5, q=Q(ys=[4, 5, 6, 7], k=way % 3), rows=[[1, 2, 3], [9]], names=["a"])
    gl = [x * 2 for x in range(way % 5 + 2)]
    gs = "global text"[:way * 3 % 12]
    gn = way % 6
    gp = if way % 3 == 1 { p } else { P(xs=[1, 2, 3, 4, 5], n=3, rows=[[5, 6]]) }
    let a = range(way * 5 % 13)
    let b = if way % 4 == 2 { a } elif way % 4 == 3 { p.xs } else { [3, 1, 2, 5] }
    let g = if way % 5 == 1 { [a, b] } else { [[8, 7, 6, 5], [1]] }
    gg = if way % 2 == 0 { g } else { [[2, 3]] }
    return (p, g, a, b)
}
fn show(what: str, p: P, g: [[int]], a: [int], b: [int]) {
    print(what, sig(a), sig(b), sig(p.xs), sig(p.q.ys), sig(gl), sig(gp.xs), [sig(x) for x in g[:4]], [sig(x) for x in p.rows[:3]], len(p.s), len(gs), p.n, gn, p.q.k, p.names[:2])
}
""")
        out.append("fn main() {")
        for f in names:
            out.append(f"    for way in range(7) {{\n        let p, g, a, b = world(way)\n        try {{ show(f\"{f} {{{f}(a, b, p, g, way * 2 % 9)}}\", p, g, a, b) }} catch e {{ show(f\"{f} failed {{e}}\", p, g, a, b) }}\n    }}")
        f = s.r.choice(names); out.append(f"    let p, g, a, b = world({s.r.randint(0, 9)})\n    print({f}(a, b, p, g, {s.pick(3, 7, 12, 50)}))\n}}\n")  # its failure is not caught: the line counts
        return "\n".join(out)

def copies(pkg, src, d):
    n = []
    for how in "0", "":
        subprocess.run([pkg + "/lib/zepto/zc", "build", "--release", src, "-o", d + "/t.ll", "--rt", pkg + "/lib/zepto/rt_arm64.elf"], env={**os.environ, "ZEPTO_LOOPS": how}, capture_output=True)
        c, f = {}, None
        for l in open(d + "/t.ll"):
            m = re.match(r'define .*@"?z\.f_(f\d+)"?\(', l)
            if m: f = m[1]; c[f] = 0
            elif l.startswith("define"): f = None
            elif f: c[f] += 1
        n.append(c)
    return sum(n[0][k] != n[1].get(k) for k in n[0]), len(n[0])

def one(seed, a):
    with tempfile.TemporaryDirectory(prefix="loopc-") as d:
        src = f"{d}/p{seed}.zepto"; open(src, "w").write(Gen(seed, a.fns).program()); got = {}
        ways = [("0", a.package, ["--release"]), ("", a.package, ["--release"]), ("check", a.package, ["--release"])]
        if a.own: ways += [("", a.package, []), ("check", a.package, [])]
        if a.old: ways.append(("", a.old, []))
        for how, pkg, flags in ways:
            key = f"{'old' if pkg == a.old else 'new'} LOOPS={how} {' '.join(flags)}"
            b = subprocess.run([pkg + "/bin/zepto", "build", *flags, src, "-o", d + "/x"], env={**os.environ, "ZEPTO_LOOPS": how}, capture_output=True, text=True)
            if b.returncode: return seed, "REFUSED " + key + (b.stdout + b.stderr).replace(d, "")[:300], 0, 0, 0
            try: r = subprocess.run([d + "/x"], capture_output=True, text=True, timeout=60, env={**os.environ, "ZEPTO_MEMORY": "300M"})
            except subprocess.TimeoutExpired: return seed, "SLOW " + key, 0, 0, 0
            got[key] = f"{r.stdout}exit {r.returncode} {r.stderr.replace(d, '')[:600]}"
        want = got["new LOOPS=0 --release"]; c, of = copies(a.package, src, d)
        for k, g in got.items():
            if g != want:
                x = next(((x, y) for x, y in zip(want.split("\n"), g.split("\n")) if x != y), ("?", "?"))
                return seed, f"OTHER {k}: right {x[0][:200]!r} but {x[1][:200]!r}", want.count("\n"), c, of
        return seed, "same", want.count("\n"), c, of

def main():
    a = argparse.ArgumentParser(); a.add_argument("package", nargs="?"); a.add_argument("--n", type=int, default=20); a.add_argument("--seed", type=int, default=1); a.add_argument("--jobs", type=int, default=2)
    a.add_argument("--fns", type=int, default=40); a.add_argument("--own", action="store_true"); a.add_argument("--show", type=int); a.add_argument("--old"); a = a.parse_args()
    if a.show is not None: print(Gen(a.show, a.fns).program()); return
    a.package = os.path.abspath(a.package); a.old = a.old and os.path.abspath(a.old); bad = same = slow = lines = c = of = 0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        for seed, what, n, x, y in ex.map(lambda s: one(s, a), range(a.seed, a.seed + a.n)):
            lines += n; c += x; of += y
            if what == "same": same += 1
            elif what.startswith("SLOW new LOOPS=0"): slow += 1  # the program itself: helpers that call each other and make the lists longer
            else: bad += 1; print(f"seed {seed}: {what}", flush=True)
    print(f"seeds {a.seed}..{a.seed + a.n - 1}: same {same}, other {bad}, too long {slow}, {lines} lines, {c} of {of} functions with a fast copy"); sys.exit(bad > 0)

if __name__ == "__main__": main()
