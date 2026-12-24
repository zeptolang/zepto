"""Lists whose elements lie side by side (compiler/ir/flat.zepto): every way to get at an element, times every thing that happens to the list or to the element
in between, times every way to look afterwards. The list lives in a variable, a parameter, a field, a map, a global variable, a list of lists, a closure.
Each cell has a type of its own, so that one that the compiler refuses to lay flat does not switch the others off. An element has two names in nearly every cell:
if it was copied where it must not be, one of them shows the old value. The judge is the same compiler with ZEPTO_FLAT=0 (and OLD, if given).
usage: flat_cells.py PACKAGE [OLD] [--kind struct|tuple|list] [--part K/N] [--only TEXT] [--rt RT] [--release] [--per 40] [--jobs 2] [--show K]"""
import argparse, collections, itertools, json, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
STRUCTS = [(["a: int = 0", 's: str = ""'], lambda k: f'{k}, "s{k}"'), (["a: int = 0", "b: int = 0"], lambda k: f"{k}, {k * 10}"), (["a: int = 0", 's: str = ""', "o: int? = none"], lambda k: f'{k}, "s{k}", {k if k % 2 else "none"}'),
           (["a: int = 0", "f: float = 0.0", 's: str = ""', 't: str = "t"'], lambda k: f'{k}, {k}.5, f"x{{{k} * 3}}"')]
TUPLES = [("(int, str)", lambda k: f'({k}, "s{k}")'), ("(int, int)", lambda k: f"({k}, {k * 7})"), ("(int, float)", lambda k: f"({k}, {k}.25)"), ("(int, bool)", lambda k: f"({k}, {'true' if k % 2 else 'false'})"), ("(int, str, int)", lambda k: f'({k}, f"t{{{k}}}", {k + 1})'),
          ("(int, str, str)", lambda k: f'({k}, "u{k}", "v")'), ("(int, int, int)", lambda k: f"({k}, 1, {k})"), ("(int, (int, int))", lambda k: f"({k}, ({k}, 2))"), ("(int, [int])", lambda k: f"({k}, [{k}])"), ("(int, str?)", lambda k: f'({k}, {"none" if k % 2 else chr(34) + "w" + chr(34)})'),
          ("(int, float, str)", lambda k: f'({k}, 0.5, "y{k}")'), ("(int, bool, int, int)", lambda k: f"({k}, true, {k}, 4)")]
LISTS = [("[int]", lambda k: f"[{k}, 5]"), ("[float]", lambda k: f"[{k}.5]"), ("[(int, int)]", lambda k: f"[({k}, 1)]"), ("[bool]", lambda k: f"[{'true' if k % 2 else 'false'}, true]"), ("[str]", lambda k: f'["s{k}"]'), ("[int?]", lambda k: f"[{k}, none]")]
GET = {"index": "let x = XS[1]", "last": "let x = XS[-1]", "min": "let x = min(XS, key=p => KEY(p))", "max": "let x = max(XS, key=p => KEY(p))", "least": "let x = min(XS)", "most": "let x = max(XS)", "leastor": "let x = min(XS, default=NEW(1))", "function": "let x = getI(XS, 1)", "option": "let x = findI(XS, 1)!", "pop": "let x = XS.pop()", "pop0": "let x = XS.pop(0)", "popat": "let x = XS.pop(1)", "poptwo": "let x = XS.pop()\nlet z = x\nx = XS.pop(0)\nn += KEY(z) * 100 + KEY(x)", "swapped": "let x = XS.pop()\nlet z = XS.pop()\nif c { x, z = z, x }\nn += KEY(z) * 100",
       "if": "let x = if c { XS[0] } else { XS[1] }", "again": "let x = XS[0]\nx = XS[1]", "best": "let x = XS[0]\nfor y in XS { if KEY(y) > KEY(x) { x = y } }", "same": "let x = sameI(XS[1])", "filter": "let x = [y for y in XS if KEY(y) > 1][0]", "field": "h.cur = XS[1]\nlet x = h.cur!",
       "closure": "let f = () => XS[1]\nlet x = f()", "two": "let (x, z) = (XS[1], XS[0])", "alias": "let zs = XS\nlet x = zs[1]", "new": "let x = NEW(8)\nXS.append(x)", "newset": "let x = NEW(8)\nXS[1] = x", "slice": "let x = XS[1:][0]", "sorted": "let x = sorted(XS, key=p => KEY(p))[0]",
       "copy": "let x = XS.copy()[1]", "for": "for x in XS {", "forrev": "for x in reversed(XS) {", "enum": "for j, x in enumerate(XS) {", "range": "for j in range(len(XS)) {\nlet x = XS[j]", "while": "let j = 0\nwhile j < len(XS) and j < 3 {\nlet x = XS[j]\nj += 1"}
DO = {"nothing": "", "append": "for q in range(9) { XS.append(NEW(q + 20)) }", "appendx": "XS.append(x)", "set": "XS[1] = NEW(30)", "setself": "XS[0] = XS[1]", "setx": "XS[0] = x", "pop0": "if len(XS) > 1 { XS.pop(0) }", "pop": "if len(XS) > 1 { XS.pop() }", "insert": "XS.insert(0, NEW(31))",
      "insertx": "XS.insert(0, x)", "clear": "XS.clear()\nXS.append(NEW(32))\nXS.append(NEW(33))", "sort": "XS.sort(key=p => -KEY(p))", "reverse": "XS.reverse()", "remove": "if len(XS) > 1 { XS.remove(x) }", "swap": "XS[0], XS[1] = XS[1], XS[0]", "grow": "growI(XS)", "caught": "try {\nXS.append(NEW(41))\nn += int(\"no\")\n} catch e {\nn += KEY(x)\n}", "caughtpop": "try {\nlet w = XS.pop(0)\nXS.append(NEW(42))\nn += int(\"no\") + KEY(w)\n} catch e {\nn += KEY(x)\n}", "late": "n += lateI(x, XS)", "rounds": "n += roundsI(x, XS)", "growval": "let u = growI\nu(XS)",
      "fresh": "XS = [NEW(34), NEW(35)]", "fail": 'try {\nXS.append(NEW(36))\nXS[99] = x\n} catch _ { XS.append(NEW(37)) }', "garbage": 'let w = [f"{q}" for q in range(300)]\nn += len(w)', "other": "let ys = [x]\nMUT(ys[0], 50)", "otherapp": "let ys = [NEW(3)]\nys.append(XS[0])\nMUT(ys[1], 50)", "map": "let d = {1: x}\nMUT(d[1], 51)",
      "fieldset": "h.cur = x\nMUT(h.cur!, 52)", "plus": "XS += [NEW(38)]", "double": "XS += XS", "times": "XS = XS * 2", "concat": "XS = XS + [x]", "tuple": "let t = (x, 1)\nMUT(t.0, 53)", "capture": "let v = () => {\nMUT(x, 54)\n}\nv()", "mutx": "MUT(x, 55)", "mutl": "MUT(XS[0], 56)\nMUT(XS[-1], 57)",
      "mutfn": "mutI(x)", "mutloop": "for y in XS { MUT(y, 58) }", "heap": "heappush(XS, NEW(2))", "refill": "for q in range(40) {\nXS.append(NEW(q))\nif len(XS) > 5 { XS.pop(0) }\n}", "twice": "XS.append(NEW(39))\nXS.append(XS[0])\nMUT(XS[-1], 59)", "field2": "h.xs = XS\nMUT(h.xs[0], 60)", "opt": "let o = findI(XS, 1)\nif o != none { MUT(o, 61) }"}
SEE = {"print": "print(x, XS)", "mutx": "MUT(x, 100)\nprint(XS, x)", "mutl": "for y in XS { MUT(y, 200) }\nprint(x)", "equal": "print(x == XS[0], x in XS, XS.count(x), x == XS[-1])", "later": 'XS.append(NEW(70))\nlet w = [f"{q}" for q in range(200)]\nprint(x, len(w), to_json(XS))', "never": "print(n)", "first": "let v = KEY(x)\nprint(v)", "alone": "let ys = [NEW(60), NEW(61), NEW(62)]\nn += len(ys)\nprint(x, n)"}
WHERE = {"parameter": ("xs", ""), "local": ("ls", "let ls = [NEW(2), NEW(1), NEW(4)]\n"), "field": ("h.xs", ""), "map": ('m["k"]', 'let m: {str: [T]} = {"k": xs}\n'), "global": ("gI", "gI = xs\n"), "grid": ("grid[1]", "let grid = [[NEW(9)], xs]\n"), "compr": ("ls", "let ls = [NEW(q) for q in range(1, 5)]\n"), "made": ("ls", "let ls = makeI()\n"), "built": ("ls", "let ls: [T] = []\nfor q in range(3) { ls.append(NEW(q)) }\n")}
def cell(i, kind, g, do, see, wh):
    if kind == "struct": f, new = STRUCTS[i % len(STRUCTS)]; T = f"S{i}"; decl = f"struct {T} {{ " + "\n    ".join(f) + " }\n"; N = lambda e: f"{T}(a={e}, " + (f's=f"n{{{e}}}")' if any("s: str" in x for x in f) else f"b=3)"); lit = lambda k: f"{T}({new(k)})"; key = lambda e: f"{e}.a"; mut = lambda e, v: f"{e}.a += {v}"
    elif kind == "tuple": T, new = TUPLES[i % len(TUPLES)]; decl = ""; lit = new; key = lambda e: f"{e}.0"; mut = None; N = lambda e: re.sub(r"\b7000\b", str(e), new(7000)) if re.fullmatch(r"\d+", str(e)) else "makerI(" + str(e) + ")"
    else: T, new = LISTS[i % len(LISTS)]; decl = ""; lit = new; key = lambda e: f"len({e})"; el = {"[int]": "V", "[float]": "V.5", "[(int, int)]": "(V, V)", "[bool]": "false", "[str]": 'f"{V}"', "[int?]": "V"}[T]; mut = lambda e, v: f"{e}.append({el.replace('V', str(v))})"; N = lambda e: "[" + el.replace("V", str(e)) + "]"
    body = GET[g] + "\n" + DO[do] + "\n" + SEE[see]
    if mut is None and "MUT" in body: return None
    var, init = WHERE[wh]; loop = GET[g].startswith("for") or "while" in GET[g]
    if loop: body += "\nn += 1\nif n > 4 { break }\n}"
    if see != "alone": body += "\nprint(XS, n)"  # else nobody needs the list any more, and its place in the frame gets another one
    both = init + "let n = 0\n" + body
    helpers = {"getI": "fn getI(xs: [T], j: int) -> T { return xs[j] }", "findI": "fn findI(xs: [T], k: int) -> T? {\nfor x in xs { if KEY(x) >= k { return x } }\nreturn none\n}", "sameI": "fn sameI(x: T) -> T { return x }", "growI": "fn growI(xs: [T]) { for q in range(9) { xs.append(NEW(q + 40)) } }", "lateI": "fn lateI(x: T, xs: [T]) -> int {\nxs.append(NEW(41))\nlet v = KEY(x)\nreturn v\n}", "roundsI": "fn roundsI(x: T, xs: [T]) -> int {\nlet v = 0\nfor q in range(9) {\nv += KEY(x)\nxs.append(NEW(q))\n}\nreturn v\n}", "mutI": "fn mutI(x: T) { MUT(x, 62) }",
               "makeI": "fn makeI() -> [T] { return [NEW(3), NEW(1), NEW(2)] }", "gI": "let gI: [T] = []"}
    t = decl + f"struct HI {{ xs: [T] = []\n    cur: T? = none }}\n" + "".join(v + "\n" for k, v in helpers.items() if re.search(rf"\b{k}\b", both))
    if kind == "tuple" and "makerI" in N("q"): t += "fn makerI(q: int) -> T { return " + re.sub(r'"([^"]*)7000([^"]*)"', r'f"\1{q}\2"', new(7000)).replace("7000.25", "float(q)").replace("7007", "(q + 7)").replace("49000", "(q * 7)").replace("7001", "(q + 1)").replace("7000", "q") + " }\n"
    t += "fn cellI(xs: [T], h: HI, c: bool) {\n" + both + "\n}\n"
    def sub(name, f):
        nonlocal t
        while (m := re.search(rf"\b{name}\(", t)):
            d, j = 1, m.end()
            while d: d += {"(": 1, ")": -1, "[": 1, "]": -1}.get(t[j], 0); j += 1
            t = t[:m.start()] + f(t[m.end():j - 1]) + t[j:]
    t = re.sub(r"\bXS\b", lambda m: var, t); sub("NEW", N)
    if mut: sub("MUT", lambda a: mut(*a.rsplit(", ", 1)))
    sub("KEY", key); t = re.sub(r"\bT\b", lambda m: T, t); t = re.sub(r"\b(get|find|same|grow|mut|make|maker|cell|late|rounds|g|H)I\b", rf"\g<1>{i}", t)
    call = f"    for c in [true, false] {{ try {{ let xs = [{lit(3)}, {lit(1)}, {lit(2)}]\n        cell{i}(xs, H{i}(xs=xs), c)\n        print(xs) }} catch e {{ print(e[:90]) }} }}\n"
    return t, f'    print("== {i} {g} | {do} | {see} | {wh}")\n' + call
def program(cells): return "".join(c[1][0] for c in cells) + "fn main() {\n" + "".join(f"    main{c[0]}()\n" for c in cells) + "}\n" + "".join(f"fn main{c[0]}() {{\n{c[1][1]}}}\n" for c in cells)
def work(a, k, cells, d):
    n0 = len(cells); f = f"{d}/p{k}.zepto"; refused = []
    while cells:  # what the language does not take goes
        t = program(cells); open(f, "w").write(t); r = subprocess.run([a.package + "/bin/zepto", "check", "--json", f], capture_output=True, text=True); at = {e["line"] for e in json.loads(r.stdout or "[]") if e["severity"] == "error"}
        if not at: break
        own = {}; cur = None
        for j, l in enumerate(t.split("\n"), 1):
            m = re.search(r"\b(?:cell|main|H|S|g|get|find|same|grow|mut|make|maker|late|rounds)(\d+)\b", l) if re.match(r"(fn|struct|let) ", l) else None
            if m: cur = int(m[1])
            own[j] = cur
        bad = {own.get(x) for x in at} - {None}
        if not bad: return f"program {k}: {r.stdout[:300]}", 1, 0, 0, n0, {}
        refused += [c for c in cells if c[0] in bad]; cells = [c for c in cells if c[0] not in bad]
    if not cells: return "", 0, 0, 0, n0, {}
    say = subprocess.run([a.package + "/bin/zepto", "build", f, "-o", f + ".say"], capture_output=True, text=True, env={**os.environ, "ZEPTO_FLAT": "say"}); flat = len(re.findall(r"^flat ", say.stdout + say.stderr, re.M)); out = {}; why = collections.Counter(re.sub(r"\d+", "N", x.split(": ", 1)[-1].split(" (")[0]) for x in (say.stdout + say.stderr).split("\n") if x.startswith("not flat"))
    modes = [("0", {"ZEPTO_FLAT": "0"}, [], a.package), ("1", {}, [], a.package), ("all", {"ZEPTO_FLAT": "all"}, [], a.package), ("check", {"ZEPTO_FLAT": "check"}, [], a.package)]
    if a.release: modes += [("release", {}, ["--release"], a.package), ("release all", {"ZEPTO_FLAT": "all"}, ["--release"], a.package)]
    if a.rt: modes += [("stress", {"ZEPTO_RT": a.rt, "STRESS": "3"}, [], a.package), ("stress all", {"ZEPTO_RT": a.rt, "STRESS": "3", "ZEPTO_FLAT": "all"}, [], a.package)]
    if a.old: modes += [("old", {}, [], a.old)]
    msg = ""; wrong = 0
    for name, env, fl, pk in modes:
        e = {**os.environ, **env}; b = subprocess.run([pk + "/bin/zepto", "build", *fl, f, "-o", f + ".x"], capture_output=True, text=True, env=e)
        if b.returncode: msg += f"program {k} {name}: not built: {(b.stdout + b.stderr)[:300]}\n"; wrong += 1; continue
        try: q = subprocess.run([f + ".x"], capture_output=True, text=True, timeout=120, env=e)
        except subprocess.TimeoutExpired: msg += f"program {k} {name}: too long\n"; wrong += 1; continue
        out[name] = {x.split("\n")[0]: x for x in q.stdout.split("== ")[1:]}
        if q.returncode: msg += f"program {k} {name}: exit {q.returncode} {q.stderr[:200]}\n"; wrong += 1
        for h, x in out["0"].items():
            if out[name].get(h) != x: wrong += 1; msg += f"{name}: {h}\n   0: {x.split(chr(10), 1)[1][:260]!r}\n   {name}: {str(out[name].get(h)).split(chr(10), 1)[-1][:260]!r}\n"
    return msg, wrong, len(cells), flat, len(refused), why
if __name__ == "__main__":
    o = argparse.ArgumentParser(); o.add_argument("package"); o.add_argument("old", nargs="?"); o.add_argument("--kind", default="struct"); o.add_argument("--part", default="1/1"); o.add_argument("--only", default=""); o.add_argument("--rt"); o.add_argument("--release", action="store_true"); o.add_argument("--per", type=int); o.add_argument("--jobs", type=int, default=2); o.add_argument("--show", type=int); o.add_argument("--where"); a = o.parse_args()
    a.package = os.path.abspath(a.package); a.old = a.old and os.path.abspath(a.old); per = a.per or {"struct": 40, "tuple": len(TUPLES), "list": len(LISTS)}[a.kind]; K, N = map(int, a.part.split("/")); ws = a.where.split(",") if a.where else list(WHERE)
    combos = [c for c in itertools.product(GET, DO, SEE) if a.only in " | ".join(c)]; cells = []
    for n, (g, do, see) in enumerate(combos):
        i = n * 7919 % 100003; c = cell(n, a.kind, g, do, see, ws[i % len(ws)])
        if c: cells.append((n, c))
    if a.kind != "struct":  # one cell for each shape in a program
        by = collections.defaultdict(list); [by[c[0] % per].append(c) for c in cells]; progs = [list(filter(None, p)) for p in itertools.zip_longest(*by.values())]
    else: progs = [cells[j:j + per] for j in range(0, len(cells), per)]
    progs = [(k, p) for k, p in enumerate(progs) if k % N == K - 1]
    if a.show is not None: print(program(dict(progs)[a.show])); sys.exit()
    tot = collections.Counter(); why = collections.Counter()
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(a.jobs) as ex:
        for msg, wrong, n, flat, ref, w in ex.map(lambda p: work(a, p[0], p[1], d), progs):
            if msg: print(msg, end="", flush=True)
            tot.update(wrong=wrong, cells=n, flat=flat, refused=ref); why.update(w)
    print(", ".join(f"{n} {k}" for k, n in why.most_common(6))); print(f"{a.kind} {a.part}: {tot['cells']} cells, {tot['flat']} types flat, {tot['refused']} cells refused by the language, {tot['wrong']} wrong"); sys.exit(1 if tot["wrong"] or not tot["flat"] else 0)
