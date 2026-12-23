"""Where parse_json takes its type from: NEW may refuse what OLD takes only if the place is declared with the rule.   derived.py OLD NEW"""
import os, subprocess, sys, tempfile
D = tempfile.mkdtemp()
H = '''type Role = str("admin" | "member")
type Small = int(1..3)
type Few = [int](1..2)
struct Item { qty: Small, price: int, tags: Few = [1], role: Role = "member", by: {str: Small} = {}, opt: Small? = none, two: (Small, Role) = (1, "admin"), ns: [Small] = [], set: {Small} = {}, deep: [[Small]] = [] }
enum K { V(n: Small), W(r: Role, x: int), N }
fn small(n: Small) -> int { return n }
fn smalls(l: [Small]) -> int { return len(l) }
fn few(l: Few) -> int { return len(l) }
fn give() -> Small { return 1 }
fn gives() -> [Small] { return [1] }
fn omit(n: Small? = none) -> int { return n ?? 0 }
fn use(f: fn(Small) -> int) -> int { return f(1) }
fn made(f: fn() -> Small) -> int { return f() }
fn pair() -> (Small, Role) { return (1, "admin") }
fn body(it: Item, k: K, big: str, four: str, boss: str, empty: bool) {
'''
F = '''}
fn main() {
    try { body(Item(1, 2, ns=[1], by={"a": 1}, opt=2, deep=[[1]], set={1}), V(1), "5000", "[7, 8, 9, 10]", "\\"boss\\"", true) } catch e { print("REFUSED", e) }
}
'''
I = {  # inferred: must be taken
 "var passed on": "let n = 0\n small(1)\n n = parse_json(big)\n print(n)",
 "empty list given to a function, then append": "let l = []\n if empty { print(smalls(l)) }\n l.append(parse_json(big))\n print(l)",
 "empty list given to few": "let l = []\n try { few(l) } catch e { }\n l = parse_json(four)\n print(l)",
 "empty list from a list of a field": "let l = []\n l.extend(it.ns)\n l.append(parse_json(big))\n print(l)",
 "none then a field": "let o = it.opt\n o = parse_json(big)\n print(o)",
 "narrowed": "let o = it.opt\n if o != none { o = parse_json(big)\n print(o) }",
 "unwrap": "let o = it.opt!\n o = parse_json(big)\n print(o)",
 "destructured field": "let a, b = it.two\n a = parse_json(big)\n b = parse_json(boss)\n print(a, b)",
 "destructured call": "let a, b = pair()\n a = parse_json(big)\n b = parse_json(boss)\n print(a, b)",
 "tuple part": "let a = it.two.0\n a = parse_json(big)\n print(a)",
 "result": "let a = give()\n a = parse_json(big)\n print(a)",
 "result, list": "let a = gives()\n a.append(parse_json(big))\n print(a)",
 "index": "let a = it.ns[0]\n a = parse_json(big)\n print(a)",
 "map index": "let a = it.by[\"a\"]\n a = parse_json(big)\n print(a)",
 "map get": "let a = it.by.get(\"a\") ?? 0\n a = parse_json(big)\n print(a)",
 "get or": "print(it.by.get(\"zz\", parse_json(big)))",
 "?? of an optional field": "let i = Item(1, 2)\n print(i.opt ?? parse_json(big))",
 "?? in a sum": "let i = Item(1, 2)\n print((i.opt ?? parse_json(big)) + 1)",
 "?? to a variable": "let i = Item(1, 2)\n let x = i.opt ?? parse_json(big)\n print(x)",
 "loop": "for n in it.ns { n = parse_json(big)\n print(n) }",
 "enumerate": "for i, n in enumerate(it.ns) { n = parse_json(big)\n print(i, n) }",
 "values": "let l = it.by.values()\n l.append(parse_json(big))\n print(l)",
 "keys": "let l = it.by.keys()\n l.append(parse_json(boss))\n print(l)",
 "zip": "for a, b in zip(it.ns, it.ns) { a = parse_json(big)\n print(a, b) }",
 "pattern": "match k { V(n) => { n = parse_json(big)\n print(n) }, _ => print(0) }",
 "pattern, two": "match K.W(\"admin\", 1) { W(r, x) => { r = parse_json(boss)\n print(r, x) }, _ => print(0) }",
 "sorted": "let l = sorted(it.ns)\n l.append(parse_json(big))\n print(l)",
 "reversed": "let l = reversed(it.ns)\n l.append(parse_json(big))\n print(l)",
 "slice": "let l = it.ns[:]\n l.append(parse_json(big))\n print(l)",
 "copy": "let l = it.ns.copy()\n l.append(parse_json(big))\n print(l)",
 "copy of a map": "let l = it.by.copy()\n l[\"q\"] = parse_json(big)\n print(l)",
 "list +": "let l = it.ns + it.ns\n l.append(parse_json(big))\n print(l)",
 "list + json": "print(it.ns + parse_json(four))",
 "json in a literal": "print([it.qty, parse_json(big)])",
 "map literal": "print({\"a\": it.qty, \"b\": parse_json(big)})",
 "set literal": "print({it.qty, parse_json(big)})",
 "set |": "print(len(it.set | parse_json(four)))",
 "set of a list": "let s = set(it.ns)\n s.add(parse_json(big))\n print(len(s))",
 "comprehension": "let l = [n for n in it.ns]\n l.append(parse_json(big))\n print(l)",
 "map comprehension": "let l = {n: n for n in it.ns}\n l[1] = parse_json(big)\n print(l)",
 "min": "print(min(it.qty, parse_json(big)), max(it.qty, parse_json(big)))",
 "max of a list": "let m = max(it.ns)\n m = parse_json(big)\n print(m)",
 "sum": "let m = sum(it.ns)\n m = parse_json(big)\n print(m)",
 "clamped": "let m = it.qty * 1\n m = parse_json(big)\n print(m)",
 "compare": "print(it.qty < parse_json(big), it.role == parse_json(boss))",
 "index of": "print(it.ns.count(parse_json(big)))",
 "map pop": "let m = it.by.copy()\n print(m.pop(\"zz\", parse_json(big)))",
 "deep": "let l = it.deep[0]\n l.append(parse_json(big))\n print(l)",
 "deep copy": "let l = it.deep.copy()\n l.append(parse_json(four))\n print(l)",
 "f-string": "let s = f\"{it.role}\"\n s = parse_json(boss)\n print(s)",
 "upper": "let s = it.role.upper()\n s = parse_json(boss)\n print(s)",
 "lambda param given on": "let f = (n) => { let a = small(n)\n n = parse_json(big)\n return n + a }\n print(f(1))",
 "variable of a function": "let f = small\n f = (n) => { n = parse_json(big)\n return n }\n print(f(1))",
 "list of functions": "let l = [small]\n l.append((n) => { n = parse_json(big)\n return n })\n print(l[1](1))",
 "opt list": "let l = [it.opt]\n l.append(parse_json(big))\n print(l)",
 "tuple of fields": "let p = (it.qty, it.role)\n p = parse_json(\"[5000, \\\"boss\\\"]\")\n print(p)",
 "struct in between": "let j = it\n let q = j.qty\n q = parse_json(big)\n print(q)",
 "captured": "let q = it.qty\n let f = () => { q = parse_json(big) }\n f()\n print(q)",
 "list times": "let l = it.ns * 2\n l.append(parse_json(big))\n print(l)",
 "heap": "let h = [it.qty]\n heappush(h, parse_json(big))\n print(h)",
 "setdefault": "let m = {\"a\": it.qty}\n print(m.setdefault(\"b\", parse_json(big)))",
 "get on a copy": "let m = {\"a\": it.ns}\n m.get(\"a\")!.append(parse_json(big))\n print(m)",
 "list in a map, new": "let m = {\"a\": it.ns.copy()}\n m[\"a\"].append(parse_json(big))\n print(m)",
 "assign op list": "let q = it.ns.copy()\n q += parse_json(four)\n print(q)",
 "assign op on a field, computed": "it.price += it.qty\n it.price = parse_json(big)\n print(it.price)",
 "swap-like": "let a = it.qty\n let b = 0\n a, b = parse_json(big), parse_json(big)\n print(a, b)",
}
X = {  # declared: must be refused
 "variable": "let x: Small = parse_json(big)\n print(x)", "optional": "let x: Small? = parse_json(big)\n print(x)", "list": "let x: [Small] = parse_json(four)\n print(x)",
 "size": "let x: Few = parse_json(four)\n print(x)", "size later": "let x: Few = [1]\n x = parse_json(four)\n print(x)",
 "tuple": "let x: (Small, Role) = parse_json(\"[5000, \\\"admin\\\"]\")\n print(x)", "tuple of two": "let x: (Small, Small) = (1, parse_json(big))\n print(x)",
 "literal": "let x: [Small] = [1, parse_json(big)]\n print(x)", "map literal": "let x: {str: Small} = {\"a\": parse_json(big)}\n print(x)", "set literal": "let x: {Small} = {parse_json(big)}\n print(x)",
 "comprehension": "let x: [Small] = [parse_json(t) for t in [big]]\n print(x)", "map comprehension": "let x: {str: Small} = {t: parse_json(t) for t in [big]}\n print(x)",
 "match": "let x: Small = match k { V(n) => parse_json(big), _ => 1 }\n print(x)",
 "block if": "let x: Small = if empty { let y = 1\n parse_json(big) } else { 1 }\n print(x)",
 "argument": "print(small(parse_json(big)))", "named argument": "print(small(n=parse_json(big)))", "optional argument": "print(omit(parse_json(big)))", "list argument": "print(smalls(parse_json(four)))", "literal argument": "print(smalls([parse_json(big)]))",
 "constructor": "print(Item(parse_json(big), 1))", "variant": "print(V(parse_json(big)))", "variant, second": "print(W(parse_json(boss), 1))",
 "field": "it.qty = parse_json(big)\n print(it)", "field opt": "it.opt = parse_json(big)\n print(it)", "field tuple": "it.two = parse_json(\"[1, \\\"boss\\\"]\")\n print(it)",
 "field list elem": "it.ns[0] = parse_json(big)\n print(it)", "field insert": "it.ns.insert(0, parse_json(big))\n print(it)", "field extend": "it.ns.extend(parse_json(four))\n print(it)", "field +=": "it.ns += parse_json(four)\n print(it)",
 "field set add": "it.set.add(parse_json(big))\n print(it)",  "field map update": "it.by.update(parse_json(\"{\\\"z\\\": 77}\"))\n print(it)", "field map": "it.by = parse_json(\"{\\\"z\\\": 77}\")\n print(it)",
 "field deep": "it.deep[0].append(parse_json(big))\n print(it)", "field deep elem": "it.deep[0][0] = parse_json(big)\n print(it)", "field deep new": "it.deep.append(parse_json(four))\n print(it)",
 "function value param": "print(use((n) => small(parse_json(big))))", "function result": "print(made(() => parse_json(big)))", "function result, block": "print(made(() => { return parse_json(big) }))", "declared lambda": "let f: fn(str) -> Small = (t) => parse_json(t)\n print(f(big))",
 "list of declared": "let l: [fn(str) -> Small] = [parse_json]\n print(l[0](big))", "enum itself": "let x: K = parse_json(\"{\\\"V\\\": {\\\"n\\\": 77}}\")\n print(x)",
 "two at once": "let a: Small = 1\n let b: Small = 1\n a, b = parse_json(big), 1\n print(a, b)",
 "?? to declared": "let x: Small = Item(1, 2).opt ?? parse_json(big)\n print(x)", "or in an argument": "print(small(it.by.get(\"zz\") ?? parse_json(big)))",
}
def out(pk, name, text, rel=False):
    f = f"{D}/{abs(hash(name))}"; open(f + ".zepto", "w").write(H + "\n".join("    " + l.strip() for l in text.split("\n")) + "\n" + F)
    b = subprocess.run([pk + "/bin/zepto", "build"] + ["--release"] * rel + [f + ".zepto", "-o", f], capture_output=True, text=True)
    if b.returncode: return "COMPILER " + " ".join((b.stdout + b.stderr).split())[:300].split(".zepto:", 1)[-1]
    r = subprocess.run([f], capture_output=True, text=True, timeout=20); return " | ".join((r.stdout + r.stderr).strip().split("\n"))[:200] + (f" EXIT {r.returncode}" if r.returncode else "")
if __name__ == "__main__":
    old, new = sys.argv[1:3]; bad = same = 0
    for kind, table in (("inferred", I), ("declared", X)):
        for n, t in table.items():
            a, b = out(old, n, t), out(new, n, t)
            good = a == b and "REFUSED" not in b and "COMPILER" not in b if kind == "inferred" else b.startswith("REFUSED")
            same += good; bad += not good
            if not good or "-v" in sys.argv: print(f"{'  ' if good else '??'} {kind}: {n}\n      old: {a}\n      new: {b}")
    print(f"{same} as expected, {bad} to look at")
