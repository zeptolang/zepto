"""Lists whose elements lie side by side, and an operation that fails in the middle (an index that is not there, an empty list, a key function or a new element that
changes the list or fails): message and list afterwards must be the same with ZEPTO_FLAT=0, all and check and in OLD. One program for each case.
usage: flat_errors.py PACKAGE OLD"""
import json, os, re, subprocess, sys, tempfile
P, O = map(os.path.abspath, sys.argv[1:3]); D = tempfile.TemporaryDirectory(); wrong = 0
types = [("P", "P(1, 2)", "p.a"), ("(int, int)", "(1, 2)", "p.0"), ("(str, int)", '("a", 2)', "p.1"), ("[int]", "[1, 2]", "len(p)"), ("(int, float, str)", '(1, 0.5, "x")', "p.0")]
ops = ["xs.pop()", "xs.pop(0)", "xs.pop(1)", "xs.pop(5)", "xs.pop(-1)", "print(xs[7])", "print(xs[-3])", "xs[7] = V", "xs[-9] = V", "xs.remove(V)", "print(xs.index(V))", "print(min(xs))", "print(max(xs, key=p => K))", "print(heappop(xs))", "xs.insert(9, V)", "xs.insert(-9, V)", "xs.insert(-1, V)", "xs.sort(key=p => 7 // (K - K))", "xs.sort(key=p => (K, 7 // (K - K)))", "xs.sort(key=p => grow(xs, K))", "print(min(xs, key=p => grow(xs, K)))", "for p in xs { grow(xs, 1)\n        if len(xs) > 40 { break } }", "xs.append(fail(xs))", "xs[0] = fail(xs)", "let x = xs[0]\n        xs.append(V)\n        print(x)", "xs *= 0", "xs *= -1", "xs *= 2", "print(xs[2:1], xs[-5:], xs[::-1])", "print(xs[::0])", "xs.reverse()", "heapify(xs)", "let (n, m) = (xs.pop(), xs.pop())\n        print(n, m)"]
src = "struct P { a: int, b: int }\n"; main = "fn main() {\n"; n = 0; cells = []
for T, V, K in types:
    for op in ops:
        for init in ("[]", "[V]", "[V, V, V]"):
            body = op.replace("V", V).replace("K", K.replace("p.", "p.")).replace("grow(", f"grow{n}(").replace("fail(", f"fail{n}(")
            c = f"fn grow{n}(xs: [{T}], k: int) -> int {{\n    xs.append({V})\n    return k\n}}\nfn fail{n}(xs: [{T}]) -> {T} {{\n    xs.append({V})\n    if len(xs) > 2 {{ let z = int(\"no\") }}\n    return {V}\n}}\nfn t{n}() {{\n    let xs: [{T}] = {init.replace('V', V)}\n    try {{\n        {body}\n    }} catch e {{ print(e) }}\n    print(xs, len(xs))\n}}\n"
            cells.append((n, c, f"{T} {init} {op}")); n += 1
Z = P + "/bin/zepto"; f = D.name + "/err.zepto"
while True:
    t = "struct P { a: int, b: int }\n"; own = {}
    for k, c, _ in cells:
        a = t.count("\n") + 1; t += c
        for l in range(a, t.count("\n") + 1): own[l] = k
    t += "fn main() {\n" + "".join(f'    print("== {k}")\n    t{k}()\n' for k, _, _ in cells) + "}\n"; open(f, "w").write(t)
    r = subprocess.run([Z, "check", "--json", f], capture_output=True, text=True); bad = {own.get(e["line"]) for e in json.loads(r.stdout or "[]") if e["severity"] == "error"}
    if not bad: break
    if None in bad: print(r.stdout[:500]); raise SystemExit(1)
    cells = [c for c in cells if c[0] not in bad]
print(len(cells), "cells of", n); names = {k: x for k, _, x in cells}; out = {}
# one type at a time would switch others off: each cell alone, for the types that are pairs
def run(pk, env, fl=()):
    b = subprocess.run([pk + "/bin/zepto", "build", *fl, f, "-o", f + ".x"], capture_output=True, text=True, env={**os.environ, **env})
    if b.returncode: print(b.stdout[:300]); return {}
    q = subprocess.run([f + ".x"], capture_output=True, text=True); return {int(x.split("\n")[0]): x for x in q.stdout.split("== ")[1:]}
def solo(cs):
    global f, wrong
    res = []
    for k, c, name in cs:
        f = D.name + "/err1.zepto"; open(f, "w").write("struct P { a: int, b: int }\n" + c + f'fn main() {{\n    print("== {k}")\n    t{k}()\n}}\n')
        a = [run(P, {"ZEPTO_FLAT": m}) for m in ("0", "all", "check")] + [run(O, {})]
        say = subprocess.run([Z, "build", f, "-o", f + ".x"], capture_output=True, text=True, env={**os.environ, "ZEPTO_FLAT": "say"}).stderr
        res.append("\nflat" in "\n" + say)
        for m, x in zip(("all", "check", "old"), a[1:]):
            if x != a[0]: wrong += 1; print("DIFFERS", m, name, "\n  0:", str(a[0].get(k))[:200].replace("\n", " | "), f"\n  {m}:", str(x.get(k))[:200].replace("\n", " | "))
    print(f"{len(res)} cases, {sum(res)} flat as it is, {wrong} wrong")
    return sum(res)
sys.exit(1 if solo(cells) == 0 or wrong else 0)
