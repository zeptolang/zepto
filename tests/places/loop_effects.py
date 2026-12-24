#!/usr/bin/env python3
"""Every way a call can change what a loop reads: each reading (15) with each change (about 60) in three forms of loop. A release build
with fast copies must print what one without them prints, and find no wrong proof (ZEPTO_LOOPS=check).
--eras: lists that grow in the loop, with an index made of lengths of two times (about 600 loops).
usage: loop_effects.py PACKAGE [--eras] [--part K/N] [--only TEXT] [--jobs 2] [--own]        --own: the ordinary build too"""
import argparse, concurrent.futures, itertools, os, re, subprocess, sys, tempfile

HEAD = """struct P { s: str = "ab", xs: [int] = [], n: int = 0, k: int = 0, q: Q = Q() }
struct Q { ys: [int] = [1, 2, 3], t: str = "abc" }
let gs = "global text"
let gl: [int] = []
let gn = 5
let gp = P()
let gt: [str] = []
let gg: [[int]] = []
fn add_text(ns: [str]) { ns[0] += "x" }
fn set_text(ns: [str]) { ns[0] = "z" }
fn swap_text(ns: [str]) { ns[0], ns[1] = ns[1], ns[0] }
fn add_row(rs: [[int]]) { rs[0] += [7] }
fn mul_row(rs: [[int]]) { rs[0] = rs[0] + [1] }
fn cut_row(rs: [[int]]) { rs[0] = rs[0][:1] }
fn swap_row(rs: [[int]]) { rs[0], rs[1] = rs[1], rs[0] }
fn push_row(rs: [[int]]) { rs.append([3, 4]) }
fn field_text(p: P) { p.s = p.s[:1] }
fn field_q(p: P) { p.q = Q(ys=[9]) }
fn field_n(p: P) { p.n += 3 }
fn less_n(p: P) { p.n -= 2 }
fn both(p: P) { p.n, p.k = p.k, p.n }
fn glob_text() { gs = "g" }
fn glob_list() { gl = [1] }
fn glob_n() { gn += 1 }
fn glob_p() { gp = P(xs=[4]) }
fn map_text(m: {str: P}) { m["a"].s = "" }
fn map_row(m: {str: [int]}) { m["a"] = [3] }
fn push(xs: [int]) { xs.append(100) }
fn push_all(xs: [int]) { xs.extend(xs[:2]) }
fn pop_(xs: [int]) { if len(xs) > 0 { xs.pop() } }
fn pop_first(xs: [int]) { if len(xs) > 0 { xs.pop(0) } }
fn clear_(xs: [int]) { xs.clear() }
fn insert_(xs: [int]) { xs.insert(0, 50) }
fn remove_(xs: [int]) { if len(xs) > 0 { xs.remove(xs[0]) } }
fn sort_(xs: [int]) { xs.sort(reverse=true) }
fn turn(xs: [int]) { xs.reverse() }
fn set_(xs: [int]) { if len(xs) > 0 { xs[-1] = 70 } }
fn pop_row(rs: [[int]]) { if len(rs) > 1 { rs.pop(0) } }
fn two(p: P) { pop_(p.xs) }
fn three(p: P) { two(p) }
fn n_two(p: P) { less_n(p) }
fn n_three(p: P) { n_two(p) }
fn n_four(p: P) { n_three(p) }
fn g_two() { glob_less() }
fn g_three() { g_two() }
fn glob_less() { gn -= 2 }
fn t_two(ns: [str]) { set_text(ns) }
fn t_three(ns: [str]) { t_two(ns) }
fn r_two(rs: [[int]]) { cut_row(rs) }
fn r_three(rs: [[int]]) { r_two(rs) }
fn chain(p: P, d: int) { if d == 0 { p.xs.clear() } else { chain(p, d - 1) } }
fn grow_chain(xs: [int], d: int) { if d == 0 { push(xs) } else { grow_chain(xs, d - 1) } }
fn even(xs: [int], d: int) { if d > 0 { odd(xs, d - 1) } }
fn odd(xs: [int], d: int) { if d > 0 { even(xs, d - 1) } else { pop_(xs) } }
fn own(k: int) -> int { let z = [k, 2, 3]
    z.append(4)
    return len(z) + z[0] }
fn own_pop(k: int) -> int { let z = [k, 2, 3]
    z.pop()
    return len(z) }
fn by_name(p: P) { let q = if p.k > 100 { P() } else { p }
    q.n = 1
    q.s = "" }
fn through(f: fn([int]), xs: [int]) { f(xs) }
fn none_() { }
"""
SETUP = """    let ns = ["hello world", "other"]
    let rs = [[1, 2, 3, 4, 5, 6], [10, 20]]
    let p = P(s="field text", xs=[1, 2, 3, 4, 5, 6, 7], n=7, k=2)
    let m = {"a": p}
    let mr = {"a": [1, 2, 3, 4]}
    let ws = range(12)
    gs = "global text"
    gl = range(9)
    gn = 5
    gp = P(xs=range(6))
    gt = ["global", "b"]
    gg = [[1, 2, 3, 4, 5], [6]]
"""
READ = [("len(ns[0])", "ord(ns[0][i])"), ("len(rs[0])", "rs[0][i]"), ("len(p.s)", "ord(p.s[i])"), ("len(p.xs)", "p.xs[i]"), ("len(p.q.ys)", "p.q.ys[i]"), ("len(p.q.t)", "ord(p.q.t[i])"),
        ("len(gs)", "ord(gs[i])"), ("len(gl)", "gl[i]"), ("len(gp.xs)", "gp.xs[i]"), ("p.n", "ws[i]"), ("gn", "ws[i]"), ("len(gt[0])", "ord(gt[0][i])"), ("len(gg[0])", "gg[0][i]"), ('len(m["a"].xs)', 'm["a"].xs[i]'), ("len(ws)", "ws[i] + len(p.s) + p.n")]
LISTS = ["p.xs", "rs[0]", "gl", "gp.xs", "ws", "gg[0]", "p.q.ys"]
CALL = ["add_text(ns)", "set_text(ns)", "swap_text(ns)", "add_row(rs)", "mul_row(rs)", "cut_row(rs)", "swap_row(rs)", "push_row(rs)", "field_text(p)", "field_q(p)", "field_n(p)", "less_n(p)", "both(p)", "glob_text()", "glob_list()", "glob_n()", "glob_p()",
        "map_text(m)", "map_row(mr)", "add_text(gt)", "set_text(gt)", "add_row(gg)", "cut_row(gg)", "swap_row(gg)", "pop_row(rs)", "pop_row(gg)", "two(p)", "three(p)", "n_two(p)", "n_three(p)", "n_four(p)", "g_two()", "g_three()", "t_two(ns)", "t_three(ns)", "t_three(gt)", "r_two(rs)", "r_three(rs)", "r_three(gg)", "chain(p, 3)", "grow_chain(p.xs, 2)", "even(p.xs, 3)", "even(gl, 3)", "t += own(i)", "t += own_pop(i)",
        "by_name(p)", "through(pop_, p.xs)", "none_()", 'ns[0] = "q"', 'ns[0] += "q"', "rs[0] = [9]", "rs[0] += [9]", "p.q = Q(ys=[2])", "p.xs.append(5)", "p.xs.pop()", "gl.clear()", "gl = []"] + [f"{f}({x})" for f in ("push", "pop_", "clear_", "remove_") for x in LISTS] + [f"{f}({x})" for f in ("push_all", "pop_first", "insert_", "sort_", "turn", "set_") for x in LISTS[:3]]
SHAPE = ["    for i in range({n}) {{\n        if i == at {{ {c} }}\n        t += {e}\n    }}", "    let i = 0\n    while i < {n} {{\n        t += {e}\n        if i == at {{ {c} }}\n        i += 1\n    }}",
         "    let i = 0\n    while i < {n} and i < 90 {{\n        if t % 3 != 5 {{ t += {e} }}\n        if i >= at {{ {c} }}\n        if i < {n} {{ t += {e} }}\n        i += 1\n    }}"]
ALL = list(itertools.product(READ, CALL, range(len(SHAPE)))); SIZE = 200
# lengths of two times: m before and k after the list X has grown in one of these ways, and an index made of both
GROW = ["X.append(i)", "if i % 2 == at % 2 { X.append(i) }", "if i % 2 == at % 2 { t += 1 } else { X.append(i) }", "if i % 3 == at % 3 { X.append(i) } else { X.extend([1, 2]) }", "if i % 2 == at % 2 { t += 1 } elif i % 3 == 0 { t += 2 } else { push(X) }",
        "if i % 3 == 0 { if i % 2 == 0 { push(X) } else { t += 1 } } else { t += 2 }", "grow_chain(X, 2)", "same.append(i)", "if i % 2 == 1 { t += 1 } else { same.append(1) }", "X.append(1)\n        let o = len(X)\n        X.append(o)\n        t += ws[o - m]"]
INDEX = ["ws[k - m]", "ws[m - k]", "ws[i + k - m]", "ws[i - k + m]", "xs[k - 1]", "xs[m - 1]", "xs[m]", "xs[i + m - k]", "ws[k - m - 1]", "ws[1 - k + m]", "xs[m + i - k + 1]", "xs[2 * m - k]", "xs[2 * k - m - 4]", "if i < k { t += ws[i % 6 + k - m] + xs[i] } t += ws[0]", "if i < m { t += xs[i] + ws[m - 1 - i] } t += ws[1]", "if i < k { t += xs[i + m - k] + 1 } t += ws[1]"]
FORM = ["    for i in range(at) {{\n        let m = len(xs)\n        {g}\n        let k = len(xs)\n        t += {e}\n    }}", "    let i = 0\n    while i < len(xs) and i < at {{\n        let m = len(xs)\n        t += xs[i]\n        {g}\n        let k = len(xs)\n        t += {e}\n        i += 1\n    }}"]
ERAS = [(g.replace("X", x), e, f) for g in GROW for e in INDEX for f in range(len(FORM)) for x in (("xs",) if "X" not in g else ("xs", "p.xs"))]
ERA_SETUP = "    let p = P(xs=[1, 2, 3, 4])\n    let xs = p.xs\n    let same = xs\n    let ws = range(12)\n"

def one(a, start):
    part = ALL[start:start + SIZE]; fns = []; main = []
    if a.eras:
        for k, (g, e, f) in enumerate(part, start):
            body = FORM[f].format(g=g, e=e) if not e.startswith("if") else FORM[f].replace("t += {e}", "{e}").format(g=g, e=e.replace("} t +=", "}\n        t +="))
            fns.append(f"fn f{k}(at: int) -> int {{\n{ERA_SETUP}    let t = 0\n{body}\n    return t\n}}"); main.append(f"    for at in [1, 4, 9] {{ try {{ print({k}, f{k}(at)) }} catch e {{ print({k}, e) }} }}")
        part_of = []
    else: part_of = part
    for k, ((n, e), c, s) in enumerate(part_of, start):
        fns.append(f"fn f{k}(at: int) -> int {{\n{SETUP}    let t = 0\n{SHAPE[s].format(n=n, e=e, c=c)}\n    return t\n}}"); main.append(f"    for at in [0, 2, 50] {{ try {{ print({k}, f{k}(at)) }} catch e {{ print({k}, e) }} }}")
    with tempfile.TemporaryDirectory(prefix="loope-") as d:
        src = d + "/p.zepto"; open(src, "w").write(HEAD + "\n".join(fns) + "\nfn main() {\n" + "\n".join(main) + "\n}\n"); got = {}; bad = []
        for how, flags in [("0", ["--release"]), ("", ["--release"]), ("check", ["--release"])] + ([("", []), ("check", [])] if a.own else []):
            b = subprocess.run([a.package + "/bin/zepto", "build", *flags, src, "-o", d + "/x"], env={**os.environ, "ZEPTO_LOOPS": how}, capture_output=True, text=True)
            if b.returncode: return [f"{start}: LOOPS={how} {flags} refused: {(b.stdout + b.stderr)[:300]}"], 0, 0
            got[f"LOOPS={how} {' '.join(flags)}"] = subprocess.run([d + "/x"], capture_output=True, text=True, timeout=100).stdout.split("\n")
        want = got["LOOPS=0 --release"]
        if len(want) != 3 * len(part) + 1: bad.append(f"{start}: {len(want)} lines")
        for w, g in got.items():
            for x, y in zip(want, g + [""] * len(want)):
                if x != y: bad.append(f"{w}: right {x!r} but {y!r}: {ALL[int(x.split()[0])]}"); 
        size = []
        for how in "0", "":
            subprocess.run([a.package + "/lib/zepto/zc", "build", "--release", src, "-o", d + "/t.ll", "--rt", a.package + "/lib/zepto/rt_arm64.elf"], env={**os.environ, "ZEPTO_LOOPS": how}, capture_output=True); c = {}; f = None
            for l in open(d + "/t.ll"):
                m = re.match(r'define .*@"?z\.f_(f\d+)"?\(', l)
                if m: f = m[1]; c[f] = 0
                elif l.startswith("define"): f = None
                elif f: c[f] += 1
            size.append(c)
        return bad, len(part), sum(size[0][k] != size[1].get(k) for k in size[0])

def main():
    a = argparse.ArgumentParser(); a.add_argument("package"); a.add_argument("--part", default="1/1"); a.add_argument("--jobs", type=int, default=2); a.add_argument("--own", action="store_true"); a.add_argument("--eras", action="store_true", help="lengths of two times instead"); a.add_argument("--only", help="changes that contain this"); a = a.parse_args(); a.package = os.path.abspath(a.package)
    if a.eras: ALL[:] = ERAS
    if a.only: ALL[:] = [x for x in ALL if a.only in x[1]]
    k, n = map(int, a.part.split("/")); starts = list(range(0, len(ALL), SIZE))[k - 1::n]; bad = loops = copies = 0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        for b, m, c in ex.map(lambda s: one(a, s), starts):
            loops += m; copies += c; bad += len(b)
            for x in b[:3]: print(x[:300], flush=True)
    print(f"{loops} loops, {copies} with a fast copy, {bad} wrong"); sys.exit(bad > 0)

if __name__ == "__main__": main()
