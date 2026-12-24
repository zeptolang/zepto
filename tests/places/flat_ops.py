"""Long sequences of all operations on lists whose elements lie side by side: three lists for each type, a tape of random operations, sizes from 0 to some thousands and back
(queues, heaps, sorting by keys that are pairs themselves, slices with steps, room that grows in place), and after each operation a check sum over all elements. Values with
-0.0, nan and elements that are equal but do not look the same, so that the order of equal elements counts, too. Judges: ZEPTO_FLAT=0 and OLD.
usage: flat_ops.py PACKAGE OLD STEPS SEED [--rt RT] [--release]"""
import argparse, os, re, subprocess, sys, tempfile
TYPES = [("T0", "(int, int)", "(rnd(40), rnd(9) - 4)", "p.0 * 7 + p.1", 2), ("T1", "(float, float)", "(fl(), fl())", "bits(p.0) * 3 + bits(p.1)", 2), ("T2", "(str, int)", '(f"s{rnd(30)}", rnd(5))', "len(p.0) * 100 + p.1 + ord(p.0[-1])", 2), ("T3", "(int, str, float)", '(rnd(6), "x" * rnd(3), fl())', "p.0 * 9 + len(p.1) + bits(p.2)", 2),
         ("T4", "(float, str, int, bool)", '(fl(), "y" * rnd(3), rnd(4), rnd(2) == 0)', "bits(p.0) + len(p.1) * 5 + p.2 + (if p.3 { 1 } else { 0 })", 2), ("T5", "(int, int, int)", "(rnd(4), rnd(4), rnd(400))", "p.0 + p.1 * 11 + p.2 * 101", 2), ("T6", "(bool, int)", "(rnd(2) == 0, rnd(50))", "p.1 * 2 + (if p.0 { 1 } else { 0 })", 2),
         ("T7", "S7", 'S7(rnd(50), f"q{rnd(99)}")', "p.a * 3 + len(p.b)", 1), ("T8", "S8", "S8(rnd(50), fl(), rnd(7))", "p.a * 3 + bits(p.b) + p.c", 1), ("T9", "S9", "S9(rnd(50), none, fl(), rnd(7))", "p.a * 3 + bits(p.f) + p.c + (p.o ?? 77)", 1), ("T10", "[int]", "[rnd(9)]", "len(p) * 5 + sum(p)", 0), ("T11", "[str]", '[f"z{rnd(9)}"]', "len(p) * 5 + (if len(p) > 0 { len(p[0]) } else { 1 })", 0)]
HEAD = """struct S7 { a: int
    b: str }
struct S8 { a: int
    b: float
    c: int }
struct S9 { a: int
    o: int?
    f: float
    c: int }
let state = SEED
fn rnd(n: int) -> int {
    state = (state * 1103515245 + 12345) % 2147483648
    return state // 65536 % n
}
fn fl() -> float { return [0.0, -0.0, 1.5, -2.25, 0.0 / one(), float(rnd(5)), nan_()][rnd(7)] }
fn one() -> float { return 1.0 }
fn nan_() -> float { return float("nan") }
fn bits(f: float) -> int { return if f != f { 5 } elif f == 0.0 { len(str(f)) } else { int(f * 4.0) } }
"""
def part(n, T, new, val, level):  # level 2: a pair, all operations; 1: a struct; 0: a list
    key = "len(p)" if level == 0 else "p.a" if level == 1 else "p.0"; order = level == 2; ops = []; o = ops.append
    o((9, f"xs.append({new})")); o((3, f"for q in range(rnd(60)) {{ xs.append({new}) }}")); o((1, f"for q in range(rnd(1500)) {{ xs.append({new}) }}")); o((6, "if len(xs) > 0 { let p = xs.pop()\n        h += VAL }")); o((6, "if len(xs) > 0 { let p = xs.pop(0)\n        h += VAL }")); o((2, "for q in range(rnd(len(xs) + 1)) { let p = xs.pop(0)\n        h = (h * 3 + VAL) % 1000003 }"))
    o((2, "while len(xs) > 40 { xs.pop() }")); o((2, "xs.reverse()")); o((1, "xs.clear()")); o((3, f"xs.sort(key=p => {key} % 3)" if n != "T1" and n != "T2" and n != "T4" and n != "T6" else f"xs.sort(key=p => VAL % 5)")); o((3, "xs.sort(key=p => (VAL % 3, VAL % 7))")); o((2, "xs.sort(key=p => VAL, reverse=true)")); o((4, f"if len(xs) > 0 {{ xs[rnd(len(xs))] = {new} }}"))
    o((3, f"xs.insert(rnd(len(xs) + 1), {new})")); o((3, "if len(xs) > 0 { let p = xs.pop(rnd(len(xs)))\n        h += VAL }")); o((2, "if len(xs) > 1 { let p = min(xs, key=p => VAL)\n        h += VAL }")); o((2, "if len(xs) > 1 { let p = max(xs, key=p => VAL)\n        h += VAL }")); o((1, f"xs = []")); o((1, f"xs = [{new} for q in range(rnd(20))]"))
    o((2, f"for q in range(300) {{ xs.append({new})\n        if len(xs) > 9 {{ let p = xs.pop(0)\n            h = (h * 3 + VAL) % 1000003 }} }}")); o((1, "h += len(str(xs)) + len(to_json(xs[:0]))" if order else "h += len(str(xs))")); o((2, "for i, p in enumerate(xs) { h = (h + VAL * (i + 1)) % 1000003 }"))
    if level == 1: o((3, "if len(xs) > 0 { let p = xs[rnd(len(xs))]\n        p.a += 3\n        h += xs.index(p) * 3 + xs.count(p) }")); o((2, "if len(xs) > 2 { let p = xs[1]\n        xs.remove(p) }")); o((2, "for p in xs { p.a = (p.a * 5 + 1) % 60 }"))
    if level == 0: o((3, f"if len(xs) > 0 {{ xs[rnd(len(xs))].append({new}[0]) }}")); o((2, f"for p in xs {{ if len(p) > 2 {{ p.clear() }} }}")); o((2, "xs.append([])"))
    if order: o((3, "xs.sort()")); o((1, "xs.sort(reverse=true)")); o((3, "heapify(xs)\n    for q in range(rnd(30)) { heappush(xs, NEW) }\n    for q in range(rnd(30)) { if len(xs) > 0 { let p = heappop(xs)\n        h = (h * 3 + VAL) % 1000003 } }".replace("NEW", new))); o((2, "ys = xs[rnd(5):]")); o((2, "ys = xs[::-1]")); o((2, "ys = xs[1:rnd(50) + 1:rnd(3) + 1]")); o((2, "if len(xs) < 3000 { xs += ys }")); o((1, "if len(xs) < 3000 { xs += xs }")); o((1, "if len(xs) < 1000 { xs = xs * rnd(4) }")); o((2, "ys = xs.copy()")); o((1, "ys = sorted(xs)")); o((1, "ys = list(reversed(xs))")); o((1, "if len(xs) < 3000 { ys = xs + ys[:20] }")); o((2, "if len(xs) > 0 { let p = xs[rnd(len(xs))]\n        h += xs.index(p) + xs.count(p) }\n        if len(xs) > 0 { try { xs.remove(NEW) } catch _ { h += 1 } }".replace("NEW", new) if n not in ("T1", "T3", "T4") else "h += len(xs)")); o((2, "if len(xs) > 1 { xs[0] = xs[-1] }")); o((1, "h += (if xs == ys { 1 } else { 2 })")); o((1, "if len(xs) > 0 { h += (if min(xs) <= max(xs) { 1 } else { 2 }) }"))
    tot = sum(w for w, _ in ops); s = 0; body = []
    if order: o((3, f"heapify(xs)\n        push{n}(xs, rnd(12))\n        h += drain{n}(xs, rnd(12))"))
    o((3, f"put{n}(xs, rnd(7))")); tot += 3 + 3 * order  # short functions of their own: a text lies in the frame there, in the large one below there is no room
    if order: o((3, "let t = xs\n        xs = ys\n        ys = t")); tot += 3
    for w, x in ops: s += w; body.append(f"        {'if' if not body else '} elif'} r < {s} {{\n            " + x.replace("VAL", "(" + val + ")").replace("xs = []", "xs = ys\n        ys = []").replace("\n", "\n    "))
    short = f"""fn put{n}(xs: [{T}], k: int) {{
    for q in range(k) {{ xs.insert(rnd(len(xs) + 1), {new}) }}
    for q in range(k) {{ xs.append({new}) }}
    for q in range(k) {{ if len(xs) > 0 {{ xs[rnd(len(xs))] = {new} }} }}
}}
""" + (f"""fn push{n}(xs: [{T}], k: int) {{
    for q in range(k) {{ heappush(xs, {new}) }}
}}
fn drain{n}(xs: [{T}], k: int) -> int {{
    let h = 0
    for q in range(k) {{ if len(xs) > 0 {{ let p = heappop(xs)
        h = (h * 3 + {val}) % 1000003 }} }}
    return h
}}
""" if order else "")
    # several short lists that stay in the frame, from none to nine elements: each must keep to its own place
    short += f"""fn few{n}(k: int) -> int {{
    let xs: [{T}] = []
    let ys: [{T}] = []
    let zs: [{T}] = []
    for q in range(k) {{
        xs.append({new})
        ys.append({new})
        zs.append({new})
    }}
    let h = k
    for p in xs {{ h = (h * 31 + {val}) % 1000003 }}
    for p in ys {{ h = (h * 31 + {val}) % 1000003 }}
    for p in zs {{ h = (h * 31 + {val}) % 1000003 }}
    return h
}}
"""
    return short + f"""fn sum{n}(xs: [{T}]) -> int {{
    let h = len(xs)
    for p in xs {{ h = (h * 31 + {val}) % 1000003 }}
    return h
}}
fn run{n}(steps: int) {{
    let xs: [{T}] = []
    let ys: [{T}] = []
    let all = 0
    for i in range(steps) {{
        let h = 0
        let r = rnd({tot})
""" + "\n".join(body) + f"""
        }}
        if i % 3 == 0 {{ h += few{n}(rnd(10)) }}
        all = (all * 31 + h + sum{n}(xs) + 7 * sum{n}(ys)) % 1000000007
        if i % EVERY == 0 {{ print("{n}", i, len(xs), len(ys), h, all) }}
    }}
    print("{n} end", all, len(ys))
}}"""
def program(seed, steps): return HEAD.replace("SEED", str(seed)) + "\n".join(part(*t) for t in TYPES).replace("EVERY", str(max(steps // 12, 1))) + "\nfn main() {\n" + "\n".join(f"    run{t[0]}({steps})" for t in TYPES) + "\n}\n"
if __name__ == "__main__":
    o = argparse.ArgumentParser(); o.add_argument("package"); o.add_argument("old"); o.add_argument("steps", type=int); o.add_argument("seed", type=int); o.add_argument("--rt"); o.add_argument("--release", action="store_true"); o.add_argument("--show", action="store_true"); a = o.parse_args(); src = program(a.seed, a.steps)
    if a.show: print(src); sys.exit()
    with tempfile.TemporaryDirectory() as d:
        f = d + "/p.zepto"; open(f, "w").write(src); q = subprocess.run([a.package + "/bin/zepto", "check", f], capture_output=True, text=True)
        if q.returncode: print((q.stdout + q.stderr)[:3000]); sys.exit(2)
        s = subprocess.run([a.package + "/bin/zepto", "build", f, "-o", d + "/s"], capture_output=True, text=True, env={**os.environ, "ZEPTO_FLAT": "say"}); s = s.stdout + s.stderr; print("as it is:", len(re.findall("^flat ", s, re.M)), "flat;", "; ".join(x[9:120] for x in s.split("\n") if x.startswith("not flat")))
        P, O = a.package, a.old; modes = [("0", {"ZEPTO_FLAT": "0"}, [], P), ("1", {}, [], P), ("all", {"ZEPTO_FLAT": "all"}, [], P), ("check", {"ZEPTO_FLAT": "check"}, [], P), ("old", {}, [], O)] + ([("release", {}, ["--release"], P), ("release all", {"ZEPTO_FLAT": "all"}, ["--release"], P)] if a.release else []) + ([("rt all", {"ZEPTO_FLAT": "all", "ZEPTO_RT": os.path.abspath(a.rt), "STRESS": "29"}, [], P)] if a.rt else [])
        first = None; bad = 0
        for n, e, fl, pk in modes:
            env = {**os.environ, **e}; b = subprocess.run([pk + "/bin/zepto", "build", *fl, f, "-o", d + "/x"], capture_output=True, text=True, env=env)
            if b.returncode: print(n, "not built", (b.stdout + b.stderr)[:400]); bad += 1; continue
            r = subprocess.run([d + "/x"], capture_output=True, text=True, env=env); got = (r.returncode, r.stdout)
            if first is None: first = got; print(f"0: exit {got[0]}, {len(got[1].splitlines())} lines", r.stderr[:300])
            elif got != first:
                bad += 1; x, y = first[1].split("\n"), got[1].split("\n"); j = next((j for j in range(min(len(x), len(y))) if x[j] != y[j]), -1); print(f"{n}: exit {got[0]}, line {j}\n   0: {x[j][:200]}\n   {n}: {y[j][:200]} {r.stderr[:200]}")
        print("OPS", "wrong" if bad else "OK", a.seed); sys.exit(1 if bad else 0)
