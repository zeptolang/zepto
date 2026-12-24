#!/usr/bin/env python3
"""Fast copies of loops (compiler/ir/loops.zepto) over lists whose elements lie side by side (compiler/ir/flat.zepto): each reading of an element with each
change or call, in three forms of loop. Every loop has types of its own, so that one that the rule refuses does not take the others with it.
The judge is OLD; builds: ZEPTO_FLAT=1 and all with ZEPTO_LOOPS=0, 1 and check, --release (and the ordinary build with --own).
usage: loop_flat.py PACKAGE OLD [--part K/N] [--only TEXT,TEXT] [--own] [--rt STRESS] [--show N]"""
import argparse, collections, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
# S: a struct, T: a tuple, L: a list as element. # stands for the number of the loop, k does not change in the loop, i is its counter
NEW = {"S": 'S#({n}, f"ab{{n}}ab", {n} % 3)', "T": '({n}, f"ab{{n}}ab", U#({n} % 3))', "L": "[U#({n}), U#({n} + 1), U#(2)]"}
TYPE = {"S": "S#", "T": "(int, str, U#)", "L": "[U#]"}
READ = {"S": {"field": "t += xs[k].a", "text": 'if xs[k].s[i % 3] == "b" { t += 1 }', "char": 'if i < len(xs[k].s) { if xs[k].s[i] == "b" { t += xs[k].b } }', "index": "t += zs[i + xs[k].b]", "each": "t += xs[i % len(xs)].a", "own": "t += xs[i].a + len(xs[i].s)",
              "held": "t += x.a + len(x.s)", "bare": 'if xs[k].s[3] == "b" { t += 1 }', "bareA": 'if xs[k].s[3] == "b" { t += xs[k].a }', "map": "t += zs[i + len(m)] + xs[k].a", "two": "t += xs[k].a * 3 + xs[k + 1].b", "last": "t += xs[-1].a"},
        "T": {"field": "t += xs[k].0", "text": 'if xs[k].1[i % 3] == "b" { t += 1 }', "char": 'if i < len(xs[k].1) { if xs[k].1[i] == "b" { t += xs[k].0 } }', "index": "t += zs[i + xs[k].2.u]", "each": "t += xs[i % len(xs)].0", "own": "t += xs[i].0 + len(xs[i].1)",
              "held": "t += x.0 + len(x.1)", "bare": 'if xs[k].1[3] == "b" { t += 1 }', "last": "t += xs[-1].0"},
        "L": {"first": "t += xs[k][0].u", "bare": "t += xs[k][2].u", "bare2": "t += xs[k][i].u", "next": "t += xs[k][2].u * xs[k + 1][1].u", "inner": "if i < len(xs[k]) { t += xs[k][i].u }", "len": "t += len(xs[k])", "sum": "for z in xs[k] { t += z.u }", "own": "t += xs[i][0].u + len(xs[i])", "held": "if i < len(x) { t += x[i].u }", "held2": "t += x[0].u + len(x)",
              "both": "if i < len(xs[k]) and i < len(xs[k + 1]) { t += xs[k][i].u * xs[k + 1][i].u }"}}
CALL = {"none": "", "text": 't += len(f"{i} and {t}")', "other": "ws.append(i)", "map": "t += mk#(i)", "maps": "t += mk2#(i, m)", "append": "xs.append(NEW)", "extend": "xs += ys", "grow": "grow#(xs, i)", "grown": "t += len(grown#(xs, i))", "grow_g": "gx#.append(NEW)",
        "set": "xs[j] = NEW", "put": "put#(xs, j, i)", "pop": "if len(xs) > n + 3 { xs.pop() }", "popf": "if len(xs) > n + 3 { xs.pop(0) }", "swap": "xs[j], xs[k] = xs[k], xs[j]", "rev": "xs.reverse()", "sort": "xs.sort(key=q => -KEY)", "copy": "t += len(xs[:3])", "insert": "xs.insert(0, NEW)",
        "recur": "if n > 6 and i == 3 { t += loop#(xs, ys, 0, 4) }", "clear": "if i == n - 1 { xs.clear() }", "mapc": "if len(m) > 2 { m.clear() }", "mapf": "m[i] = 1; m[i + 50] = 2; clear#(m)", "popall": "if len(xs) > 0 { xs.pop() }", "popfn": "shrink#(xs)",
        "addset": "xs.append(NEW); xs[k] = NEW", "growset": "grow#(xs, i); put#(xs, k, i)", "extset": "xs += ys; xs[k] = NEW", "popset": "xs.pop(0); xs.append(NEW); xs[k] = NEW"}
MORE = {"S": {"field": "xs[j].a += i", "fieldf": "set#(xs[j], i)", "str": 'xs[k].s += "b"', "strf": "str#(xs[k])", "small": "xs[k].b = (xs[k].b + 1) % 4", "less": 'xs[k].s = "b"', "addfield": 'xs.append(NEW); xs[k].a += 1; xs[k].s = f"b{i}"', "adda": "xs.append(NEW); xs[k].a += 1", "growfield": 'grow#(xs, i); set#(xs[k], i); str#(xs[k])'}, "T": {},
        "L": {"row": "xs[j].append(U#(i))", "rowk": "xs[k].append(U#(i))", "rowf": "row#(xs[k], i)", "rowx": "xs[k] += [U#(i)]", "rownew": "xs[k] = [U#(i)]", "rowcat": "xs[k] = xs[k] + [U#(1)]", "rowpop": "if len(xs[k]) > 1 { xs[k].pop() }", "elem": "xs[k][0].u += 1", "elem2": "xs[j][0] = U#(i)", "cut": "xs[k] = xs[k][:1]", "addrow": "xs.append(NEW); xs[k].append(U#(i))", "addcut": "xs.append(NEW); xs[k] = xs[k][:1]", "growrow": "grow#(xs, i); row#(xs[k], i)", "rowclear": "xs[k].clear()", "addboth": "xs.append([U#(i)]); xs[k].append(U#(i)); xs[k][1] = U#(i * 3)"}}
LOOP = {"range": "for i in range(n) {", "cond": "for i in range(n) {", "while": "let i = 0\n    while i < n {"}
KEY = {"S": "q.a", "T": "q.0", "L": "len(q)"}
def cell(n, kd, rd, ch, lp):
    new = lambda e: NEW[kd].replace("{n}", e).replace("{{" + e + "}}", "{" + e + "}")
    call = {**CALL, **MORE[kd]}[ch].replace("NEW", new("i")).replace("KEY", KEY[kd]); read = READ[kd][rd]; T = TYPE[kd]
    call = call.replace("; ", "\n        ") if lp != "cond" else call.replace("; ", "\n            "); body = [read, call] if n % 2 else [call, read]
    if lp == "cond" and call: body = [f"if i % 3 == 1 {{ {call} }}" if b is call else b for b in body]
    if lp == "while": body.append("i += 1")
    if "continue" in call: return None
    o = [f"struct U# {{ u: int }}", "struct S# { a: int, s: str, b: int }" if kd == "S" else "", f"let gx#: [{T}] = []",
         f"fn grow#(xs: [{T}], i: int) {{ xs.append({new('i')}) }}", f"fn grown#(xs: [{T}], i: int) -> [{T}] {{ xs.append({new('i')})\n    return xs }}", "fn clear#(m: {int: int}) { if len(m) > 9 { m.clear() } }", f"fn shrink#(xs: [{T}]) {{ if len(xs) > 0 {{ xs.pop() }} }}", f"fn put#(xs: [{T}], j: int, i: int) {{ xs[j] = {new('i')} }}",
         "fn mk#(i: int) -> int { let m: {int: int} = {}\n    m[i] = i\n    m[i + 1] = 2\n    return len(m) + m[i] }", "fn mk2#(i: int, m: {int: int}) -> int { m[i] = i\n    return len(m) }"]
    if kd == "S": o += ["fn set#(x: S#, i: int) { x.a = i }", 'fn str#(x: S#) { x.s += "b" }']
    if kd == "L": o += ["fn row#(x: [U#], i: int) { x.append(U#(i)) }"]
    o += [f"fn loop#(xs: [{T}], ys: [{T}], k: int, n: int) -> int {{", "    let t = 0\n    let j = k + 1\n    let zs = [q * 3 for q in range(n + 5)]\n    let ws = [0]\n    let m: {int: int} = {}"] + (["    let x = xs[k]"] if "x." in read or "x[" in read.replace("xs[", "") or "(x)" in read else [])
    o += ["    " + LOOP[lp]] + ["        " + b for b in body if b] + ["    }", "    return t * 7 + len(ws) + len(m)", "}"]
    o += ["fn main#() {", "    for n in [2, 6, 23] {", f"        let xs = [{new('q')} for q in range(n + 4)]", f"        let ys = [{new('q')} for q in range(3)]", f"        gx# = xs", f"        print(#, n, loop#(xs, ys, 1, n), len(xs))"]
    o += [f"        let h = 0", f"        for q in xs {{ h = (h * 5 + {KEY[kd]}) % 1000003 }}", "        print(h)", "    }", "}"]
    return "\n".join(x for x in o if x).replace("#", str(n))
def cells(a):
    out = []; n = 0
    for kd in "STL":
        for rd in READ[kd]:
            for ch in {**CALL, **MORE[kd]}:
                for lp in LOOP:
                    n += 1; name = f"{kd} | {rd} | {ch} | {lp}"
                    if a.only and not any(o in name for o in a.only.split(",")): continue
                    out.append((n, name, cell(n, kd, rd, ch, lp)))
    k, m = map(int, a.part.split("/")); return out[k - 1::m]
def whole(cs): return "\n".join(c[2] for c in cs) + "\nfn main() {\n" + "\n".join(f"    try {{ main{c[0]}() }} catch e {{ print({c[0]}, str(e)[:60]) }}" for c in cs) + "\n}\n"
def group(j):
    a, d, g, cs = j; f = f"{d}/g{g}.zepto"; lost = 0; wrong = []
    while cs:  # loops that the language refuses
        open(f, "w").write(whole(cs)); q = subprocess.run([a.package + "/bin/zepto", "check", f], capture_output=True, text=True)
        if not q.returncode: break
        at = {int(x) for x in re.findall(r"\.zepto:(\d+)", q.stdout + q.stderr)}; line = 1; keep = []
        for c in cs:
            end = line + c[2].count("\n") + 1
            if not any(line <= x < end for x in at): keep.append(c)
            line = end
        if len(keep) == len(cs): return 0, 0, [("not understood", (q.stdout + q.stderr)[:300])], 0, 0
        lost += len(cs) - len(keep); cs = keep
    first = None; flat = side = 0
    say = subprocess.run([a.package + "/bin/zepto", "build", f, "-o", f + ".x"], capture_output=True, text=True, env={**os.environ, "ZEPTO_FLAT": "say"}); flat = len(re.findall(r"^flat ", say.stdout + say.stderr, re.M)); side = len(re.findall(r"^not flat .*does not pay", say.stdout + say.stderr, re.M))
    modes = [("old", a.old, [], {})] + [(f"flat {fl}, loops {lo}{' own' if own else ''}{' stress' if rt else ''}", a.package, [] if own else ["--release"], {"ZEPTO_FLAT": fl, "ZEPTO_LOOPS": lo, **({"ZEPTO_RT": a.rt, "STRESS": "3"} if rt else {})})
             for own in ([False, True] if a.own or a.rt else [False]) for rt in ([False] if not own else [False] * a.own + [True] * bool(a.rt)) for fl in ("1", "all", "check") for lo in ("0", "1", "check") if not (fl == "check" and lo == "0") if not (own and lo == "0")]
    for name, pk, fl, env in modes:
        e = {**os.environ, **env}; b = subprocess.run([pk + "/bin/zepto", "build", *fl, f, "-o", f + ".x"], capture_output=True, text=True, env=e)
        if b.returncode: wrong.append((name, "not built: " + (b.stdout + b.stderr)[-300:])); continue
        try: q = subprocess.run([f + ".x"], capture_output=True, text=True, timeout=100, env=e)
        except subprocess.TimeoutExpired: wrong.append((name, "too long")); continue
        r = collections.defaultdict(list); now = 0
        for l in q.stdout.split("\n"):
            m = re.match(r"(\d+) \S", l); now = int(m[1]) if m else now; r[now].append(l)
        if first is None: first = r; continue
        for c in cs:
            if r[c[0]] != first[c[0]]: wrong.append((name, f"{c[0]} {c[1]}: right {first[c[0]][:3]} but {r[c[0]][:3]}"))
        if q.returncode: wrong.append((name, f"exit {q.returncode} {q.stderr[:200]}"))
    return len(cs), lost, wrong, flat, side
if __name__ == "__main__":
    o = argparse.ArgumentParser(); o.add_argument("package"); o.add_argument("old"); o.add_argument("--part", default="1/1"); o.add_argument("--only"); o.add_argument("--own", action="store_true"); o.add_argument("--rt"); o.add_argument("--jobs", type=int, default=2); o.add_argument("--show", type=int); a = o.parse_args()
    a.package, a.old = os.path.abspath(a.package), os.path.abspath(a.old); a.rt = a.rt and os.path.abspath(a.rt); cs = cells(a)
    if a.show: print(whole([c for c in cs if c[0] == a.show])); sys.exit()
    tot = [0, 0, 0, 0]; bad = 0
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(a.jobs) as ex:
        for n, lost, wrong, flat, side in ex.map(group, [(a, d, g, cs[g:g + 40]) for g in range(0, len(cs), 40)]):
            tot = [x + y for x, y in zip(tot, (n, lost, flat, side))]; bad += len(wrong)
            for w in wrong[:6]: print(*w, sep=": ", flush=True)
    print(f"{tot[0]} loops, {tot[1]} refused by the language, {tot[2]} types side by side, {tot[3]} more with ZEPTO_FLAT=all, {bad} wrong"); sys.exit(1 if bad or not tot[2] else 0)
