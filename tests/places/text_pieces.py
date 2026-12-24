"""Pieces of large texts, held in many ways, against a version without the step (0.2.8): every piece is read again later. usage: text_pieces.py PACKAGE OLD N SEED [RT] [deep]
deep: the functions call themselves, with pieces, maps and lists that live across the call (little room in the frame: ESC_DEEP_MAX)
flat: as deep, and pieces lie in pairs and structs, side by side in lists; also with ZEPTO_FLAT=0 and all"""
import os, random, subprocess, sys, tempfile
pk, old, n, seed0 = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); DEEP = sys.argv[-1] in ("deep", "flat"); FLAT = sys.argv[-1] == "flat"; rt = sys.argv[5] if len(sys.argv) > 5 + DEEP else ""
HEAD = '''struct K { s: str = "", t: str? = none, xs: [str] = [] }
let kept: [str] = []
let last = ""
fn big(k: int) -> str { return f"{k}:" + "abcdefghij" * (k % 3 * 9000 + 3) }
fn id_(s: str) -> str { return s }
fn cut(s: str, k: int) -> str { return s[k % 5:k % 5 + 40] }
fn keep(s: str) -> int { kept.append(s)
    return len(s) }
fn pick(a: str, b: str, k: int) -> str { return if k % 2 == 0 { a } else { b } }
fn boom(k: int) -> int { if k % 3 == 0 { fail(f"boom {k}") }
    return k }
fn churn(k: int) -> int { let x: [str] = []
    for i in range(20) { x.append(f"{i} churn {k}") }
    return len(x) }
'''
class G:
    def __init__(s, r): s.r = r; s.k = 0
    def t(s, vs):  # a text
        r = s.r; v = r.choice(vs); a, b = r.randrange(0, 6), r.randrange(6, 60)
        return r.choice([v, f"{v}[{a}:{b}]", f"{v}[{a}:]", f"{v}[:{b}]", f"{v}[-{b}:]", f"cut({v}, {a})", f"id_({v}[{a}:{b}])", f"pick({v}[{a}:], {r.choice(vs)}[:{b}], k)", f"{v}[{a}:{b}].strip()", f'{v}[{a}:{b}] + "x"', f'f"{{{v}[{a}:{b}]}}|{{{r.choice(vs)}[:9]}}"', f"big(k + {a})", f"str(k)", f'{v}.split("c")[0]', f"{v}[{a}:{b}].upper()"])
    def stmts(s, vs, d, loop):
        r = s.r; out = []
        for _ in range(r.randint(1, 4)):
            x = r.random()
            if DEEP and r.random() < .25: out.append(r.choice([f"if d > 0 {{ n += len(f{s.i}({s.t(vs)}, k + 1, d - 1)) }}", f"if d > 0 {{ {r.choice(vs)} = f{s.i}({s.t(vs)}, k + 1, d - 1) }}", f"m[n % 4] = len({r.choice(vs)})", f"l.append(len({r.choice(vs)}) + k)"] + FLAT * 2 * [f"w.append((n, {s.t(vs)}))", f"o.append(P({s.t(vs)}, k))", f"if len(w) > 1 {{ {r.choice(vs)} = w.pop({r.choice(['', '0'])}).1 }}", f"if len(o) > 0 {{ n += len(o[-1].s) + len(o) }}", f"if len(w) > 0 {{ w[0] = (k, {s.t(vs)}) }}", f"for (y, z) in w {{ n += len(z) + y % 3 }}", f"if len(o) > 0 {{ o[0].s = {s.t(vs)} }}"]))
            elif x < .3: s.k += 1; v = f"v{s.k}"; out.append(f"let {v} = {s.t(vs)}"); vs = vs + [v]
            elif x < .45: out.append(f"{r.choice(vs)} = {s.t(vs)}")
            elif x < .55: out.append(f"n += keep({s.t(vs)})" if r.random() < .5 else f"last = {s.t(vs)}")
            elif x < .63: out.append(r.choice([f"q.s = {s.t(vs)}", f"q.t = {s.t(vs)}", f"q.xs.append({s.t(vs)})"]))
            elif x < .72: out.append(f'print({s.t(vs)}[:50], len({r.choice(vs)}), {r.choice(vs)}[-9:])')
            elif x < .77: out.append(f"n += churn(k) + len({r.choice(vs)})")
            elif x < .8: out.append(f'print({r.choice(vs)}); print({r.choice(vs)}[:30])'.split("; ")[0]) if not loop else out.append(f"n += len({s.t(vs)})")
            elif x < .86 and d: out += ["try {"] + ["    " + z for z in s.stmts(vs, d - 1, loop)] + ["    n += boom(k + n)", "} catch e {", f"    print(e[:40], {r.choice(vs)}[:20])", "}"]
            elif x < .93 and d: out += [f"if n % 2 == {r.randrange(2)} {{"] + ["    " + z for z in s.stmts(vs, d - 1, loop)] + ["} else {"] + ["    " + z for z in s.stmts(vs, d - 1, loop)] + ["}"]
            elif d: s.k += 1; j = s.k; out += [f"for i{j} in range({r.randint(2, 4)}) {{"] + ["    " + z for z in s.stmts(vs, d - 1, True)] + ([r.choice([f"    if n % 5 == i{j} {{ break }}", f"    if n % 3 == 1 {{ continue }}"])] if r.random() < .4 else []) + [f"    n += len({r.choice(vs)}) % 7", "}"]
        return out + [f'n += len({r.choice(vs)})']
    def fn(s, i):
        s.i = i; b = (["let m: {int: int} = {k: 1}", "let l = [k, 2]"] if DEEP else []) + (["let w: [(int, str)] = [(k, p[2:30])]", "let o: [P] = []"] if FLAT else []) + ["let n = 0", "let q = K()", "let a = big(k)", f"let b = {s.t(['p', 'a'])}"] + s.stmts(["p", "a", "b"], 2, False) + ["churn(k)"] + (["print(sum(list(m.values())), l)"] if DEEP else []) + (["print([(y, z[:9], len(z)) for (y, z) in w][:4], [len(y.s) for y in o])"] if FLAT else []) + ['print(n, a[:20], b[:20], p[-20:], q.s[:20], (q.t ?? "none")[:20], [x[:9] for x in q.xs])', f"return {s.t(['a', 'b'])}"]
        return f"fn f{i}(p: str, k: int{', d: int' if DEEP else ''}) -> str {{\n" + "\n".join("    " + x for x in b) + "\n}\n"
def text(seed):
    g = G(random.Random(seed)); m = 14
    return HEAD + "struct P { s: str, n: int }\n" * FLAT + "".join(g.fn(i) for i in range(m)) + "fn main() {\n    let s = big(4)\n" + "".join(f'    for k in range(4) {{ try {{ let r = f{i}(s, k{", 2" if DEEP else ""})\n        churn(k)\n        print("f{i}", k, len(r), r[:30], r[-30:])\n        if len(r) > 20 {{ s = r }} }} catch e {{ print("f{i} failed", e[:50]) }} }}\n' for i in range(m)) + '    for x in kept { print(x[:20], len(x), x[-20:]) }\n    print(last[:40])\n}\n'
if __name__ == "__main__":
    bad = lines = refused = side = 0
    with tempfile.TemporaryDirectory() as d:
        for seed in range(seed0, seed0 + n):
            open(d + "/p.zepto", "w").write(text(seed)); got = {}
            for name, p, flags, env in [("old", old, [], {}), ("new", pk, [], {}), ("check", pk, [], {"ZEPTO_ESCAPE": "check"}), ("release", pk, ["--release"], {})] + ([("flat 0", pk, [], {"ZEPTO_FLAT": "0"}), ("flat all", pk, [], {"ZEPTO_FLAT": "all"}), ("flat all, check", pk, [], {"ZEPTO_FLAT": "all", "ZEPTO_ESCAPE": "check"}), ("release, flat all", pk, ["--release"], {"ZEPTO_FLAT": "all"})] if FLAT else []) + ([("stress", pk, [], {"ZEPTO_RT": rt, "STRESS": "5"})] if rt else []) + ([("stress, flat all", pk, [], {"ZEPTO_RT": rt, "STRESS": "5", "ZEPTO_FLAT": "all"})] if rt and FLAT else []):
                e = {**os.environ, **env}; b = subprocess.run([p + "/bin/zepto", "build", *flags, d + "/p.zepto", "-o", d + "/x"], capture_output=True, text=True, env=e)
                if b.returncode: refused += 1; print(f"seed {seed} {name}: {(b.stdout + b.stderr)[:300]}"); break
                r = subprocess.run([d + "/x"], capture_output=True, env=e, timeout=100); got[name] = (r.returncode, r.stdout, r.stderr[:200])
            if FLAT: x = subprocess.run([pk + "/bin/zepto", "build", d + "/p.zepto", "-o", d + "/x"], capture_output=True, text=True, env={**os.environ, "ZEPTO_FLAT": "say"}); side += sum(l.startswith("flat ") for l in (x.stdout + x.stderr).split("\n"))
            for k, v in got.items():
                if v != got["old"]:
                    bad += 1; x = next((z for z in zip(got["old"][1].split(b"\n"), v[1].split(b"\n")) if z[0] != z[1]), (got["old"][2], v[2])); print(f"seed {seed} {k}: right {x[0][:160]!r} but {x[1][:160]!r}", flush=True)
            lines += got.get("old", (0, b""))[1].count(b"\n")
    print(f"seeds {seed0}..{seed0 + n - 1}: {n - refused} programs, {refused} refused, {bad} wrong, {lines} lines" + (f", {side} types side by side" if FLAT else "")); sys.exit(bad > 0 or refused > 0)
