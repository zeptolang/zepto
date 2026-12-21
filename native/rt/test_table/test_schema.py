"""schema.c against the Go build: changes of tables on folders of data (see schema_twin.py for how two builds are compared).

    test_schema.py cases                       the cases of this file
    test_schema.py mix [pairs=3000] [seed=1]   programs of the cases on the files of other cases
    test_schema.py cross [seeds=1] [first=1]   random programs on the data of one another: every program on every file
    test_schema.py kills [random moments=200]  a kill at every point and at any moment
    test_schema.py order                       (Linux) what is on the disk when a file gets its name
    test_schema.py large [rows=1000000]        ids far apart; many rows: time and memory

The harness is $HARNESS or $TWIN/harness. Ends with SCHEMA OK or SCHEMA FAILED.
"""
import concurrent.futures, json, os, random, re, shutil, signal, subprocess, sys, tempfile, time
from pathlib import Path
import schema_twin as twin

bad, counts = [], {}
WORK = tempfile.tempdir = tempfile.mkdtemp(prefix="schema-") # everything is in there
JOBS = max(2, (os.cpu_count() or 4) - 3)
MAIN = '\nroute GET "/health" () -> str { return "ok" }\nfn main() { serve(port=int(args()[0]), data=args()[1]) }\n'


def count(what, n=1): counts[what] = counts.get(what, 0) + n


def wrong(name, x):
    bad.append(name)
    if len(bad) <= int(os.environ.get("SHOW", 6)): print(f"DIFFERS: {name}:", x if isinstance(x, str) else json.dumps(x, indent=1, ensure_ascii=False)[:6000], flush=True)


def finish():
    shutil.rmtree(WORK, ignore_errors=True)
    print(", ".join(f"{v} {k}" for k, v in counts.items()))
    print("SCHEMA OK" if not bad else f"SCHEMA FAILED: {len(bad)} differences")
    sys.exit(1 if bad else 0)


def data(*lines):
    """A folder with these lines: bytes, text or a value for JSON."""
    d = tempfile.mkdtemp(dir=WORK)
    if lines: Path(d, "tables.jsonl").write_bytes(b"".join(l if isinstance(l, bytes) else ((l if isinstance(l, str) else json.dumps(l, ensure_ascii=False)) + "\n").encode() for l in lines))
    return d


def rows(table, *rs): return [[[table, {"id": i + 1, **r} if "id" not in r else r]] for i, r in enumerate(rs)]


def parallel(f, xs):
    with concurrent.futures.ThreadPoolExecutor(JOBS) as ex: return list(ex.map(f, xs))


def classify(go):
    """What the Go build did, for the numbers at the end."""
    code, _, err = go[:3]
    if code == 0: return "started, rows changed" if "kept as" in err else "started"
    return "refused" if err.endswith("the data was not changed.\n") else f"ended with {code}"


def check_pair(name, program, folder):
    x = twin.compare(program, folder)
    count("comparisons")
    if x: wrong(name, {"program": str(program), "source": (program / "src/p.zepto").read_text(), "data": Path(folder, "tables.jsonl").read_text(errors="replace")[:1500] if Path(folder, "tables.jsonl").exists() else None, **x})


# --- cases: (name, data, program, ...): each program starts on what the one before left, and a refusal leaves it ---

T = "table T { a: int, b: str }\n"
R = rows("T", {"a": 1, "b": "x"}, {"a": 2, "b": "y"})
HEAD = '["zepto-data", %s, {"file": "0123456789abcdef", "tables": {%s}, "types": {%s}, "migrated": [%s]}]'
TH = '"T": [["id", "int"], ["a", "int"], ["b", "str"]]'


def cases():
    c = []
    def add(name, d, *programs): c.append((name, d, [p if "fn main" in p else p + MAIN for p in programs]))
    add("nothing changes", data(*R), T, T)
    add("a new folder", data(), T + 'migrate "x" (row: T) { row.a = 1 }\n', T + 'migrate "x" (row: T) { row.a = 2 }\n')
    add("empty file", data(b""), T + 'migrate "x" { print("no") }\n')
    add("blank lines", data("", "  ", *R, ""), T)
    add("only blank lines", data("", " "), T + 'migrate "x" { print("no") }\n')
    add("only deleted rows", data([["T", 5]]), T + 'migrate "x" { print("no") }\n', T + "table N { x: int }\n")
    # tables that move
    two = data(*rows("A", {"x": 1}), *rows("B", {"x": 2}))
    AB = "table A { x: int }\ntable B { x: int }\n"
    add("two tables onto one", two, AB, "table A was B { x: int }\n", "table C was B { x: int }\n", "table C was B { x: int }\ndrop A\n", "table C was B { x: int }\n")
    add("two tables onto one, and columns that differ", two, AB, "table A was B { y: str }\n")
    add("two tables onto one, two times", data(*rows("A", {"x": 1}), *rows("B", {"x": 2}, {"x": 3}), *rows("C", {"x": 1}), *rows("D", {"x": 2})), "table A was B { x: int }\ntable C was D { x: int }\n", "table E { y: int }\n")
    add("was, and the new table has no rows", data(*rows("B", {"x": 2}), [["A", {"id": 4, "x": 2}]], [["A", 4]]), "table A was B { x: int }\n", "table A was B { x: int }\n")
    add("was, and the old table has no rows", data(*rows("A", {"x": 2}), [["B", {"id": 4, "x": 2}]], [["B", 4]]), AB, "table A was B { x: int }\n")
    add("was, and neither has rows", data([["A", 3]], [["B", 9]]), AB, "table A was B { x: int, y: str }\n", "table A { x: int, y: str }\n")
    add("was names nothing", data(*R), "table T was Old { a: int, b: str }\n")
    add("one orphan, one new table", data(*rows("A", {"x": 1}), *rows("B", {"x": 2})), AB, "table A { x: int }\ntable N { x: int }\n", "table A { x: int }\ntable N { x: int }\ntable M { x: int }\n", "table A { x: int }\ntable N was Z { x: int }\n", "table A { x: int }\n", "table A { x: int }\ndrop B\n")
    add("two orphans, one new table", two, AB, "table N { x: int }\n", "table N { x: int }\ndrop A\n", "table N { x: int }\ndrop A\ndrop B\n")
    add("tables change places", two, AB, "table B { x: int }\ntable A { x: int }\n", "table A { x: int }\ntable N { y: str }\ntable B { x: int }\n")
    add("a renamed table with other columns", data(*R), T, 'table U was T { c: int was a, b: str, d: float = 2.5 }\n', 'table V was U { c: float, b: str?, d: float = 2.5 }\n')
    # columns
    add("a new column with each default", data(*R), T, 'table T { a: int, b: str, c: int = 5, d: float = 0.5, e: str = "é\\"", f: bool = true, g: [int] = [1, 2], h: {str: int} = {"k": 1}, i: int?, j: {str} = {"q"}, k: big = 7 }\n')
    add("new columns without a default", data(*R), T, 'struct Addr { c: str }\nenum Kind { A, B }\ntable T { a: int, b: str, c: int, d: float, e: str, f: bool, g: [int], h: {str: int}, i: (int, str), j: {str}, k: big, l: Addr, m: Kind }\n')
    add("new columns that a migrate fills in part", data(*R), T, 'table T { a: int, b: str, c: int, d: str }\nmigrate "m" (row: T) { row.c = 5 }\n', 'table T { a: int, b: str, c: int, d: str }\nmigrate "m" (row: T) { row.c = 5 }\nmigrate "n" (row: T) { row.d = f"{row.c}{row.d}" }\n')
    add("empty values until they are assigned", data(*R), T, 'struct Addr { c: str, n: int, z: str = "z" }\nenum Kind { A, B }\nenum W { C(x: int, y: str), D }\nenum V { E(int, [str]) }\ntable T { a: int, b: str, c: int, d: float, e: str, f: bool, g: [int], h: {str: int}, i: (int, str), j: {str}, k: big, l: Addr, m: Kind, n: W, o: V, p: int?, q: Json }\n'
        'migrate "m" {\n    for t in T {\n        t.c = 1\n        t.d = 1.5\n        t.e = t.e + "e"\n        t.f = true\n        if t.id == 1 { t.g = [7] } else { t.g.append(1) }\n        if t.id == 1 { t.h = {"a": 1} }\n        if t.id == 1 { t.i = (1, "i") }\n        if t.id == 1 { t.j = {"a"} }\n        if t.id == 1 { t.k = big(4) }\n        if t.id == 1 { t.l = Addr("x", 1) }\n        if t.id == 1 { t.m = Kind.B }\n        if t.id == 1 { t.n = W.D }\n        if t.id == 1 { t.o = V.E(1, ["y"]) }\n        if t.id == 1 { t.q = Json.JInt(1) }\n    }\n}\n')
    add("renamed, and the old name is new", data(*R), T, 'table T { old: int was a, a: str = "n", b: str }\n', 'table T { old: int was a, a: str = "n", b: str }\n', 'table T { a: str, b: str, c: int was old }\n')
    add("renamed, and the old name is new with the same type", data(*R), T, 'table T { a: int = 9, old: int was a, b: str }\n', 'table T { a: int = 9, old: int was a, b: str }\n')
    add("renamed and another type", data(*R), T, 'table T { c: str was a, b: str }\n', 'struct O { a: int }\ntable T { c: str was a, b: str }\nmigrate "m" (row: T, old: O) { row.c = f"<{old.a}>" }\n')
    add("renamed and wider", data(*R), T, "table T { c: float was a, b: str }\n", "table T { c: float?, d: str? was b }\n")
    add("both the old and the new name are stored", data(*R), T, "table T { b: str was a }\n", "table T { a: int was b }\n", "table T { b: str was a }\ndrop T.a\n" if False else "table T { b: str }\ndrop T.a\n")
    add("one lost column, several new ones", data(*rows("T", {"a": 1, "b": "x", "c": "y"})), "table T { a: int, b: str unique, c: str }\n", "table T { a: int, d: str, c: str }\n", "table T { a: int, d: str, e: str, c: str }\n", "table T { a: int, d: int, e: int, c: str }\n", "table T { a: int, d: str? }\n", "table T { a: int, d: str?, e: int, f: float }\n", "table T { a: int }\ndrop T.b\n", "table T { a: int }\ndrop T.b\ndrop T.c\n")
    add("unique comes and goes", data(*R), T, "table T { a: int, b: str unique }\n", "table T { a: int unique, b: str }\n", "table T { c: int unique was a, b: str }\n", "table T { d: int was c, b: str }\n")
    add("the order of columns", data(*R), T, "table T { b: str, a: int }\n")
    # wider and narrower types
    wide = [("int", "float"), ("int", "big"), ("int", "int?"), ("int", "float?"), ("float", "int"), ("big", "int"), ("big", "float"), ("int?", "int"), ("str", "str?"), ("[int]", "[float]"), ("[int]", "[int?]"), ("[int]", "{int}"), ("{int}", "[int]"), ("{int}", "{float}"),
            ("{str: int}", "{str: float}"), ("{int: int}", "{int: big}"), ("{int: str}", "{str: str}"), ("(int, str)", "(float, str)"), ("(int, str)", "(int, str, int)"), ("(int, int)", "(float, big)"), ("bool", "int"), ("int", "bool"), ("str", "[str]"), ("[[int]]", "[[float]?]")]
    value = {"int": 3, "float": 2.5, "big": 10**30, "int?": None, "str": "s", "[int]": [1, 2], "{int}": [3, 4], "{str: int}": {"k": 1}, "{int: int}": {"5": 6}, "{int: str}": {"5": "v"}, "(int, str)": [1, "t"], "(int, int)": [1, 2], "bool": True, "[[int]]": [[1], []]}
    for a, b in wide: add(f"{a} to {b}", data(*rows("T", {"v": value[a]})), f"table T {{ v: {a} }}\n", f"table T {{ v: {b} }}\n")
    S = "table T { v: %s }\n%s\n"
    for name, t, v, defs in [
        ("a struct with more fields", "A", {"x": 1}, ["struct A { x: int }", "struct A { x: int, y: str = \"d\" }", "struct A { x: float, y: str = \"d\" }", "struct A { y: str, x: float }", "struct A { x: float }"]),
        ("a struct with another name", "A", {"x": 1}, ["struct A { x: int }", "struct A { z: int }", "struct A { x: int, z: int }"]),
        ("an enum with more variants", "A", {"P": {"n": 1}}, ["enum A { P(n: int), Q }", "enum A { Z, Q, P(n: int) }", "enum A { P(n: float), Q, Z }", "enum A { P(n: float, m: int), Q, Z }", "enum A { Q, Z }", "enum A { P(float), Q, Z }"]),
        ("variants without names", "A", {"P": [1, "s"]}, ["enum A { P(int, str), Q }", "enum A { P(float, str), Q }", "enum A { P(float, str, int), Q }", "enum A { P(a: float, b: str), Q }"]),
        ("an enum or a struct", "A", "Q", ["enum A { Q }", "struct A { q: int }", "struct A { q: int = 0 }"]),
        ("a type that holds itself", "A", {"x": 1, "l": [{"x": 2, "l": []}]}, ["struct A { x: int, l: [A] }", "struct A { x: float, l: [A] }", "struct A { x: str, l: [A] }"]),
        ("types in types", "[A]", [{"b": {"c": 1}}], ["struct A { b: B }\nstruct B { c: int }", "struct A { b: B }\nstruct B { c: float }", "struct A { b: B? }\nstruct B { c: float, d: [A] = [] }", "struct A { b: B? }\nstruct B { c: int }"]),
    ]: add(name, data(*rows("T", {"v": v})), *[S % (t, d) for d in defs])
    add("the same type under another name", data(*rows("T", {"v": {"x": 1}})), S % ("A", "struct A { x: int }"), S % ("B", "struct B { x: int }"), S % ("C?", "struct C { x: float }"))
    add("one type becomes two", data(*rows("T", {"v": [{"x": 1}, {"x": 2}]})), S % ("(A, A)", "struct A { x: int }"), S % ("(A, B)", "struct A { x: int }\nstruct B { z: int }"), S % ("(A, B)", "struct A { x: int }\nstruct B { x: float }"))
    add("Json", data(*rows("T", {"v": [1, {"a": None}]})), S % ("Json", ""), S % ("Json?", ""), S % ("[Json]", ""), S % ("A", "struct A { x: int = 1 }"))
    # an int that no float is
    B = 2**60 + 1
    for t, u, v, defs in [("int", "float", B, ("", "")), ("int?", "float?", B, ("", "")), ("[int?]", "[float?]", [1, None, B], ("", "")), ("{int}", "{float}", [B], ("", "")), ("{str: [int]}", "{str: [float]}", {"k": [1, -B]}, ("", "")), ("(str, int)", "(str, float)", ["s", B], ("", "")),
                          ("A", "A", {"s": 1, "n": B}, ("struct A { s: int, n: int }", "struct A { s: int, n: float }")), ("{str: A}", "{str: A}", {"k": {"P": [1, B]}}, ("enum A { P(int, int), Q }", "enum A { P(float, float), Q }")), ("A", "A", {"P": {"n": B}}, ("enum A { P(n: int) }", "enum A { P(n: float) }"))]:
        add(f"too large for a float in {t}", data(*rows("T", {"v": v})), S % (t, defs[0]), S % (u, defs[1]))
    add("too large for a float, deep inside", data(*rows("T", {"v": [[[[{"k": [1, B]}]]]]})), S % ("[[[[{str: [int]}]]]]", ""), S % ("[[[[{str: [float]}]]]]", ""))
    for n in (2**53, 2**53 + 1, -2**53, -2**53 - 1, 2**53 + 2, 2**62, 2**63 - 1, -2**63, 9200000000000000000, 9199999999999999999, 9199999999999998976, -9200000000000000000):
        add(f"{n} as a float", data(*rows("T", {"v": n})), S % ("int", ""), S % ("float", ""))
    add("too large, but the migrate reads it", data(*rows("T", {"v": B})), S % ("int", ""), "struct O { v: int }\n" + S % ("float", "") + 'migrate "m" (row: T, old: O) { row.v = float(old.v) }\n', "struct O { v: int }\n" + S % ("str", "") + 'migrate "m" (row: T, old: O) { row.v = str(old.v) }\n')
    add("too large, but the row was deleted", data(*rows("T", {"v": B}, {"v": 1}), [["T", 1]]), S % ("float", ""))
    add("too large, but changed since", data(*rows("T", {"v": B}), *rows("T", {"v": 4})), S % ("float", ""))
    # migrates
    M = 'table T { a: int, b: str }\n%s\n'
    add("hidden behind ones that ran", data(*R), M % 'migrate "m" (row: T) { row.a += 1 }', M % 'migrate "m" (row: T) { row.a += 1 }\nmigrate "n" (row: T) { row.a *= 10 }', M % 'migrate "n" (row: T) { row.a *= 10 }', M % "")
    add("in the order of the source", data(*R), M % 'migrate "z" (row: T) { row.a += 1 }\nmigrate "y" { for t in T { t.a *= 10 } }\nmigrate "x" (row: T) { row.a += 3 }')
    add("names that need quotes", data(*R), M % 'migrate "a \\"b\\" \\\\ é 漢" (row: T) { row.a += 1 }', M % 'migrate "a \\"b\\" \\\\ é 漢" (row: T) { row.a += 2 }', M % 'migrate "a \\"b\\" \\\\ é 漢" (row: T) { fail("no") }\nmigrate "new é" (row: T) { fail("é \\"") }')
    for what, body in [("index", "let l = [1]\n    row.a = l[row.id + 3]"), ("none", "row.a = T.get(99)!.a"), ("fail", 'fail("stop it")'), ("status", 'fail(418, "teapot")'), ("division", "row.a = 5 // (row.id - 2)"), ("overflow", "row.a = row.a * 9223372036854775807 * 3"), ("int", 'row.a = int("x1")'), ("in a function", "row.a = deep(row.id)")]:
        add(f"a migrate that fails: {what}", data(*R), M % "", M % f'fn deep(n: int) -> int {{\n    if n > 1 {{ fail("too deep") }}\n    return n\n}}\nmigrate "m" (row: T) {{\n    if row.id == 1 {{ row.a = 77 }}\n    {body}\n}}', M % f'fn deep(n: int) -> int {{\n    if n > 1 {{ fail("too deep") }}\n    return n\n}}\nmigrate "m" {{\n    let row = T.get(2)!\n    {body}\n}}')
    add("a failure that is caught", data(*R), M % 'migrate "m" (row: T) {\n    try { row.a = 5 // (row.id - 1) } catch e { row.b = e }\n}')
    add("names that begin alike", data(*R), T, 'table T { a: int, b: str, c: int, cc: int }\nmigrate "m" (row: T) { row.cc = 5 }\n', 'struct O { a: int }\ntable T { aa: int, b: str }\ndrop T.aaa\nmigrate "m" (row: T, old: O) { row.aa = old.a }\n')
    add("a migrate that exits", data(*R), M % 'migrate "m" (row: T) {\n    print("bye")\n    exit(3)\n}')
    add("a migrate that prints", data(*R), M % 'migrate "m" (row: T) { print(row.id, row.b) }\nmigrate "n" { print("once", len(T)) }')
    add("rows that are deleted", data(*R), M % 'migrate "m" (row: T) { if row.id == 1 { row.delete() } }\nmigrate "n" (row: T) { row.a = 100 + row.id }')
    add("a row that deletes the next", data(*R), M % 'migrate "m" (row: T) {\n    row.a += 1\n    if T.get(row.id + 1) != none { T.get(row.id + 1)!.delete() }\n}')
    add("rows that are added", data(*R), M % 'migrate "m" (row: T) { T.add(a=row.a * 5, b="new") }\nmigrate "n" (row: T) { row.a += 1000 }', M % "")
    add("all rows are deleted", data(*R), M % 'migrate "m" { for t in T { t.delete() } }', "table N { z: int }\n")
    old = "struct O { a: int, b: str }\n"
    add("in the order of the ids", data(*[[["T", {"id": i, "a": 0, "b": "x"}]] for i in (3, 900000, -5, 100000, 1, 5 * 10**11, 2, -70000)]), M % 'migrate "m" (row: T) {\n    row.a = len(T.all(b="seen"))\n    row.b = "seen"\n}')
    add("old sees what is stored, row what was done", data(*R), T, old + 'table T { a: int, b: str, n: int = 0 }\nmigrate "m" (row: T) { row.a = row.a + 50 }\nmigrate "n" (row: T, old: O) { row.n = old.a * 1000 + row.a }\n')
    add("old with a wider type", data(*R), T, 'struct O { a: float, b: str? }\ntable T { a: int, b: str }\nmigrate "m" (row: T, old: O) { row.b = f"{old.a} {old.b}" }\n')
    add("old with another type", data(*R), T, 'struct O { a: str, b: int, c: int = 3, d: int }\ntable T { a: int, b: str }\nmigrate "m" (row: T, old: O) { print(old.a) }\nmigrate "n" (row: T, old: O) { print(old.b) }\n')
    add("old is Json", data(*R), T, 'struct O { a: Json, b: Json }\ntable T { b: str }\nmigrate "m" (row: T, old: O) { row.b = "read" }\n')
    add("0.1: old is Json", data(*rows("T", {"a": 1, "b": "x"}, {"a": [1, None], "b": "x"})), 'struct O { a: Json }\ntable T { b: str }\nmigrate "m" (row: T, old: O) { row.b = "read" }\n')
    add("old with a rule", data(*R), T, 'struct O { a: int(0..1) }\ntable T { a: int, b: str }\nmigrate "m" (row: T, old: O) {\n    print(old.a)\n}\n')
    add("old after a rename of the table", data(*R), T, old + 'table U was T { b: str }\nmigrate "m" (row: U, old: O) { row.b = f"{old.a}{old.b}" }\n')
    add("old of a column that goes, with a second migrate", data(*R), T, 'struct O { a: int }\ntable T { b: str, c: int, d: int }\nmigrate "m" (row: T, old: O) { row.c = old.a }\nmigrate "n" (row: T) { row.d = row.c * 2 }\n')
    add("it assigns, but does not read", data(*R), T, 'table T { a: str, b: str }\nmigrate "m" (row: T) { row.a = "n" }\n', 'table T { a: str, b: str }\nmigrate "m" (row: T) { row.a = "n" }\nmigrate "k" { for t in T { t.b = "z" } }\n')
    add("one that ran cannot answer", data(*R), M % 'migrate "m" (row: T) { row.a += 1 }', 'table T { a: str, b: str, c: int }\nmigrate "m" (row: T) { row.a = "n" }\n', 'table T { b: str, c: int }\nmigrate "m" (row: T) { row.c = 4 }\n', 'table T { b: int was a, c: int }\nmigrate "m" (row: T) { row.c = 4 }\n')
    U = "table T { a: int unique, b: str }\n"
    add("unique after a migrate", data(*R), T, U + 'migrate "m" (row: T) { row.a = 5 }\n', U + 'migrate "m" { for t in T { t.a = 3 } }\n', U + 'migrate "m" (row: T) {\n    if row.id == 1 { row.a = 2 } else { row.a = 1 }\n}\n')
    add("unique, the second migrate would mend it", data(*R), T, U + 'migrate "m" (row: T) { row.a = 5 }\nmigrate "n" (row: T) { row.a = row.id }\n')
    add("a migrate breaks another table", data(*R, *rows("V", {"k": 1}, {"k": 2})), T + "table V { k: int unique }\n", T + 'table V { k: int unique }\nmigrate "m" { for v in V { v.k = 1 } }\n', T + 'table V { k: int unique }\nmigrate "m" (row: T) { for v in V { v.k = 1 } }\n')
    many = data(*rows("T", *[{"a": i % 5, "b": f"r{i % 7}\u00e9\""} for i in range(40)]))
    add("many rows with the same value", many, T, "table T { a: int, b: str unique }\n", "table T { a: int unique, b: str }\n", "table T { a: int, b: str, unique(a, b), unique(b) }\n" if False else "table T { a: int, b: str, unique(a, b) }\n")
    add("unique(a, b)", data(*rows("T", {"a": 1, "b": "x"}, {"a": 1, "b": "x"}, {"a": 1, "b": "y"})), T, "table T { a: int, b: str, unique(a, b) }\n", 'table T { a: int, b: str, unique(b, a) }\nmigrate "m" (row: T) { if row.id == 2 { row.b = "z" } }\n')
    add("unique(a, b) of other types", data(*rows("V", {"u": 1, "s": "L", "o": None, "w": 1.5}, {"u": 1, "s": "L", "o": 4, "w": 1.5}, {"u": 1, "s": "R", "o": 4, "w": 2}, {"u": 1, "s": "R", "o": 4, "w": 2})), *["enum S { L, R }\ntable V { u: int, s: S, o: int?, w: float%s }\n" % x for x in ("", ", unique(u, s)", ", unique(s, o)", ", unique(u, o)", ", unique(w, u)", ", unique(o, w), unique(u, s)")], 'enum S { L, R }\ntable V { u: int, s: S, o: int?, w: float, unique(u, o) }\nmigrate "m" (row: V) { if row.o != none { row.u = row.id % 3 } }\n')
    add("the row with id 0 breaks a rule", data([["T", {"id": 0, "a": 1, "b": "x"}]], *R), "table T { a: int(2..), b: str }\n")
    add("rules", data(*R), T, "table T { a: int(2..), b: str }\n", "table T { a: int, b: str(2..) }\n", "table T { a: int(..1), b: str(..5) }\n", 'table T { a: int(5..9), b: str(1..1) }\nmigrate "m" (row: T) { row.a = row.id + 4 }\n', 'table T { a: int(5..9)?, b: str(1..1) }\nmigrate "m2" (row: T) { row.a = 10 }\n')
    # references
    P = "table P { n: int }\ntable V { p: %s, k: int }\n%s"
    pv = data(*rows("P", {"n": 1}, {"n": 2}), *rows("V", {"p": 1, "k": 1}, {"p": 7, "k": 2}, {"p": 2, "k": 3}))
    add("a reference to nothing", pv, P % ("int", ""), P % ("P.id", ""), P % ("P.id?", ""), P % ("P.id cascade", 'migrate "no lost p" (row: V) { if P.get(row.p) == none { row.delete() } }\n'), P % ("P.id cascade", 'migrate "gone" { P.get(1)!.delete() }\n'))
    add("a migrate deletes what others refer to", data(*rows("P", {"n": 1}, {"n": 2}), *rows("V", {"p": 1, "k": 1}, {"p": 2, "k": 3})), P % ("P.id", ""), P % ("P.id", 'migrate "g" (row: P) { if row.id == 1 { row.delete() } }\n'), P % ("P.id", 'migrate "g" (row: P) { if row.id == 1 { row.delete() } }\nmigrate "h" (row: V) { if P.get(row.p) == none { row.delete() } }\n'))
    add("a tree that goes", data(*rows("N", {"up": None}, {"up": 1}, {"up": 2}, {"up": None})), "table N { up: int? }\n", 'table N { up: N.id? cascade }\nmigrate "g" (row: N) { if row.id == 1 { row.delete() } }\n')
    add("a reference that a migrate makes", data(*R), T, 'table G { name: str unique }\ntable T { a: int, g: G.id }\nstruct O { b: str }\nmigrate "groups" (row: T, old: O) {\n    let g = G.find(name=old.b)\n    if g == none { row.g = G.add(name=old.b).id } else { row.g = g!.id }\n}\n')
    # migrates that were edited
    E1 = "table T { a: int, b: str }\nmigrate \"m\" (row: T) { row.a += 1 }\n"
    for what, p in [("only the code", 'table T { a: int, b: str }\nmigrate "m" (row: T) { row.a += 2 }\n'), ("the changed column", 'table T { c: int was a, b: str }\nmigrate "m" (row: T) { row.c += 2 }\n'), ("another column", 'table T { c: int was a, b: str }\nmigrate "m" (row: T) { row.b = "x" }\n'),
                    ("a new column has the same name", 'table T { c: int was a, a: str = "", b: str }\nmigrate "m" (row: T) { row.a = "x" }\n'), ("a wider column", 'table T { a: float, b: str }\nmigrate "m" (row: T) { row.a = 2.0 }\n'), ("unique", 'table T { a: int, b: str unique }\nmigrate "m" (row: T) { row.b = "x" }\n'),
                    ("a new one does it", 'table T { c: int was a, b: str }\nmigrate "m" (row: T) { row.c += 2 }\nmigrate "n" (row: T) { row.c = 8 }\n'), ("rows for a new table", 'table T { c: int was a, b: str }\ntable N { x: int }\nmigrate "m" (row: T) { N.add(x=1) }\n'), ("rows for a table that was there", 'table T { c: int was a, b: str }\nmigrate "m" (row: T) { T.add(c=1, b="") }\n'),
                    ("rows for a new table, and a new one too", 'table T { c: int was a, b: str }\ntable N { x: int }\nmigrate "m" (row: T) { N.add(x=1) }\nmigrate "n" (row: T) { if row.id == 1 { N.add(x=2) } }\n'), ("all tables", 'table T { c: int was a, b: str }\nmigrate "m" { for t in T { t.c = 4 } }\n'),
                    ("it deletes rows", 'table T { c: int was a, b: str }\nmigrate "m" (row: T) { if row.id == 7 { row.delete() } }\n'), ("a renamed table", 'table U was T { a: int, b: str }\nmigrate "m" (row: U) { row.a += 3 }\n'), ("a tuple", 'table T { a: int, b: str, t: (int, int) = (1, 2) }\nmigrate "m" (row: T) { row.t = (3, 4) }\n'),
                    ("a lost column", 'table T { b: str }\ndrop T.a\nmigrate "m" (row: T) { row.b = "q" }\n')]:
        add(f"an edited migrate: {what}", data(*R), E1, p)
    add("an edited migrate and a struct", data(*rows("T", {"v": {"x": 1}, "w": 1})), 'struct A { x: int }\ntable T { v: A, w: int }\nmigrate "m" (row: T) { row.w = 2 }\n', 'struct A { x: int }\ntable T { v: A, z: int was w }\nmigrate "m" (row: T) { row.v = A(5) }\n', 'struct A { x: float }\ntable T { v: A, w: int }\nmigrate "m" (row: T) { row.v = A(5.0) }\n')
    add("two tables and an edited migrate", data(*R, *rows("V", {"k": 1})), T + 'table V { k: int }\nmigrate "m" { for t in T { t.a = 1 } }\n', 'table T { c: int was a, b: str }\ntable V { l: int was k }\nmigrate "m" {\n    for t in T { t.c = 1 }\n    for v in V { v.l = 1 }\n}\n')
    add("two tables, the edited migrate works on the other one", data(*R, *rows("V", {"k": 1})), T + 'table V { k: int }\nmigrate "m" (row: V) { row.k = 2 }\n', 'table T { c: int was a, b: str }\ntable V { k: int }\nmigrate "m" (row: V) { row.k = 3 }\n')
    add("an edited migrate and a table that is there under its old name", data(*R, *rows("V", {"k": 1})), T + 'table V { k: int }\nmigrate "m" (row: T) { row.a = 1 }\n', 'table T { c: int was a, b: str }\ntable W was V { k: int }\nmigrate "m" (row: T) { W.add(k=1) }\n')
    add("a migrate breaks unique(a, b)", data(*R), T, 'table T { a: int, b: str, unique(a, b) }\nmigrate "m" (row: T) {\n    row.a = 1\n    row.b = "é"\n}\n')
    for name, t, vs in [("a list", "[int]", [[1], "s", {"k": 1}, [1, "x"], None]), ("a map", "{str: int}", [{"k": 1}, [1], {"k": "v"}]), ("a tuple", "(int, str)", [[1, "a"], [1], ["a", 1], "s"]), ("a set", "{str}", [["a"], [1]]), ("a bool", "bool", [True, 1]), ("a big", "big", [1, 10**30, 1.5]), ("a float", "float", [1, 2.5, B, "s"]),
                        ("an optional", "int?", [None, 3, "s"]), ("an enum", "E", ["Q", {"P": {"n": 1}}, "X", {"P": {"n": "s"}}, "P", {"P": {}, "Q": {}}, 4]), ("a struct", "A", [{"x": 1}, {}, [1], {"x": 1, "z": 1}, {"x": "s"}]), ("an unnamed variant", "F", [{"P": [1, "s"]}, {"P": [1]}, {"P": {"n": 1}}, {"P": ["s", 1]}])]:
        for i, v in enumerate(vs[1:]): add(f"0.1: {name}, value {i + 2}", data(*rows("T", {"v": vs[0]}, {"v": v})), S % (t, "enum E { Q, P(n: int) }\nstruct A { x: int }\nenum F { Q, P(int, str) }"), S % ("Json", ""))
    # files of Zepto 0.1
    for name, lines in {
        "a column is missing in one row": rows("T", {"a": 1, "b": "x"}, {"b": "y"}), "a column is missing in all": rows("T", {"a": 1}, {"a": 2}), "a column too many": rows("T", {"a": 1, "b": "x", "z": 1.5}, {"a": 2, "b": "y", "z": 1}),
        "another type in one row": rows("T", {"a": 1, "b": "x"}, {"a": "2", "b": "y"}), "null": rows("T", {"a": None, "b": "x"}), "mixed": rows("T", {"a": 1, "b": "x", "z": 1}, {"a": 2, "b": "x", "z": "s"}, {"a": 2, "b": "x", "z": None}),
        "lists": rows("T", {"a": 1, "b": "x", "z": [], "y": [1, 2.5]}, {"a": 2, "b": "x", "z": [None], "y": [None, 10**20]}), "maps": rows("T", {"a": 1, "b": "x", "z": {}, "y": {"k": [1]}}, {"a": 2, "b": "x", "z": {"q": {}}, "y": {"k": ["s"]}}),
        "a big int": rows("T", {"a": 10**20, "b": "x"}), "a float for an int": rows("T", {"a": 2.5, "b": "x"}), "true": rows("T", {"a": True, "b": False}), "a dead row with other columns": [*rows("T", {"a": "s", "q": 1}), [["T", 1]], [["T", {"id": 2, "a": 3, "b": "x"}]]],
        "the same key twice": ['[["T", {"id": 1, "a": "x", "a": 4, "b": "s"}]]'], "a table that is gone": [*R, *rows("Gone", {"q": [1]})], "an id that is marked": [*R, [["T", 50]]], "a deleted table": [*R, [["Gone", 3]]],
        "no end of the last line": [*R, b'[["T", {"id": 3'], "a wrong line": [*R, "[x"], "only an id": rows("T", {}), "several in a line": [[["T", {"id": 1, "a": 1, "b": "x"}], ["T", {"id": 2, "a": 1, "b": "x"}], ["T", 1]]], "ids below one": rows("T", {"id": 0, "a": 1, "b": "z"}, {"id": -5, "a": 2, "b": "m"})}.items():
        add("0.1: " + name, data(*lines), T, "table T { a: int = 3, b: str }\n", "table T { a: int? }\n", 'table T { a: int, b: str }\nmigrate "m" (row: T) {\n    row.a = 4\n    row.b = row.b + "!"\n}\n', "table U was T { c: int was a, b: str = \"\", z: Json = Json.JNull }\n", "table T { a: float = 1.0, b: str? }\ndrop T.z\ndrop T.y\ndrop Gone\n")
    add("0.1: structs and enums", data(*rows("T", {"v": {"x": 1}, "e": "Q"}, {"v": {"x": 1, "y": 2}, "e": {"P": {"n": 1}}}, {"v": {}, "e": {"P": [1]}})), *["table T { v: A, e: E }\n" + d for d in ("struct A { x: int }\nenum E { Q, P(n: int) }\n", "struct A { x: int = 0, y: int = 0 }\nenum E { Q, P(int) }\n", "struct A { x: float? , y: float? }\nenum E { Q, P(n: float), R }\n")])
    add("0.1: one struct that fits", data(*rows("T", {"v": {"x": 1}, "e": "Q"}, {"v": {"x": 1, "y": 2}, "e": {"P": {"n": 1}}})), "table T { v: A, e: E }\nstruct A { x: int, y: int = 0 }\nenum E { Q, P(n: float) }\n")
    add("0.1: maps with numbers as keys", data(*rows("T", {"v": {"1": 2, "-5": 3}}, {"v": {"x": 1}})), "table T { v: {int: int} }\n", "table T { v: {str: int} }\n", "table T { v: {str: float} }\n")
    add("0.1: tuples and sets", data(*rows("T", {"v": [1, "a"], "s": [1, 1]})), "table T { v: (int, str), s: {int} }\n", "table T { v: (int, str, int), s: {str} }\n", "table T { v: [int], s: [int] }\n")
    add("0.1: renamed at once", data(*R), 'table U was T { x: int was a, y: str was b, z: int = 1 }\n', 'table U { x: int, y: str, z: int = 1 }\n')
    add("0.1: old", data(*rows("T", {"a": 1.5, "b": "x"}, {"b": "y", "a": 2})), 'struct O { a: float }\ntable T { a: int, b: str }\nmigrate "m" (row: T, old: O) { row.a = round(old.a * 10.0) }\n', T)
    add("0.1: old is missing in a row", data(*rows("T", {"a": 1, "b": "x"}, {"b": "y"})), 'struct O { a: int }\ntable T { a: int, b: str }\nmigrate "m" (row: T, old: O) { row.a = old.a }\n', 'struct O { a: int = 9 }\ntable T { a: int, b: str }\nmigrate "m" (row: T, old: O) { row.a = old.a }\n')
    # headers that are odd
    for name, h in {"another version": HEAD % (1, TH, "", ""), "a version below zero": HEAD % (-2, TH, "", ""), "version 0": HEAD % (0, TH, "", ""), "unknown types": HEAD % (2, '"T": [["id", "int"], ["a", "in t"], ["b", "str"]]', "", ""), "a type that is not there": HEAD % (2, '"T": [["id", "int"], ["a", "Nope"], ["b", "str"]]', "", ""),
                    "a definition that cannot be read": HEAD % (2, '"T": [["id", "int"], ["a", "A"], ["b", "str"]]', '"A": "struct{x"', ""), "no columns": HEAD % (2, '"T": []', "", ""), "columns twice": HEAD % (2, '"T": [["id", "int"], ["a", "int"], ["a", "str"], ["b", "str"]]', "", ""), "a migrate of somebody else": HEAD % (2, TH, "", '["m", "0"], ["q", "1"]'),
                    "a type that only the file has": HEAD % (2, TH, '"X": "struct{x: int}"', ""), "more tables": HEAD % (2, TH + ', "X": [["id", "int"]]', "", ""), "a migrate without a name": HEAD % (2, TH, "", '"00"')}.items():
        add("a header: " + name, data(h, *R), T, "table T { a: int, b: str, c: int }\n", "table T { a: str, b: str }\n", 'struct A { x: int }\ntable T { a: A, b: str }\n', 'table T { a: int, b: str }\nmigrate "m" (row: T) { row.a = 4 }\n')
    add("a row that lacks a column", data(HEAD % (2, TH, "", ""), [["T", {"id": 1, "a": 1}]]), "table T { a: int, b: str, c: int = 1 }\n", 'table T { a: int, b: str = "d", c: int = 1 }\n')
    add("a row with a column too many", data(HEAD % (2, TH, "", ""), [["T", {"id": 1, "a": 1, "b": "x", "q": 5}]]), "table T { a: int, b: str, c: int = 1 }\n")
    add("a row of another type", data(HEAD % (2, TH, "", ""), [["T", {"id": 1, "a": "s", "b": "x"}]]), "table T { a: int, b: str, c: int = 1 }\n", "table T { c: int was a, b: str }\n", 'struct O { a: int }\ntable T { b: str }\nmigrate "m" (row: T, old: O) {\n    row.b = str(old.a)\n}\n')
    add("kept files", kept_folder(), "table T { a: float, b: str }\n")
    return c


def kept_folder(): # an equal copy that is there already, and others
    d = data(*R); b = Path(d, "tables.jsonl").read_bytes()
    for n, x in (("1", b + b"x"), ("2", b[:-1] + b" "), ("3", b), ("4", b"")): Path(d, "tables.jsonl.before-" + n).write_bytes(x)
    for n in ("new", "keep"): Path(d, "tables.jsonl." + n).write_bytes(b"left")
    return d


def run_cases():
    cs = cases()
    if os.environ.get("BUILT"): # only with programs that are built already
        there = lambda p: (twin.TWIN / twin.key_of({"p.zepto": p}) / "decl.json").exists()
        cs = [(n, d, ps[:next((i for i, p in enumerate(ps) if not there(p)), len(ps))]) for n, d, ps in cs]
    built = twin.build_all([{"p.zepto": p} for _, _, ps in cs for p in ps])
    at, jobs = 0, []
    for name, d, ps in cs: jobs.append((name, d, built[at:at + len(ps)])); at += len(ps)
    def one(job):
        name, start, ps = job
        d = tempfile.mkdtemp(dir=WORK); shutil.copytree(start, d, dirs_exist_ok=True) # several cases may begin with the same data
        for i, p in enumerate(ps):
            check_pair(f"{name}, program {i + 1}", p, d)
            go = twin.run_go(p, d); count(classify(go))
            shutil.rmtree(d); shutil.copytree(go[4] + "/d", d); shutil.rmtree(go[4])
    parallel(one, jobs)
    count("cases", len(cs))
    # where the Go build is wrong: what each of the two says
    def expect(name, p, d, go, native):
        a, b = twin.run_go(p, d), twin.run([twin.harness(), p / "decl.json", "d"], d)
        for who, x, w in ((f"Go: {name}", a, go), (f"native: {name}", b, native)):
            if not re.search(w, x[2] + x[3]["tables.jsonl"].decode(), re.S): wrong(who, x[2] + x[3]["tables.jsonl"].decode())
        count("mistakes of the Go build that schema.c does not repeat")
    S1 = 'struct A { z: int(1..9) }\ntable T { a: int, b: str, v: A }\nmigrate "m" (row: T) { row.v = A(row.id) }\n' + MAIN
    S3 = "table T { a: int, b: str, c: int = 1 }\n" + MAIN
    S4 = 'enum E { N(E), Z }\ntable T { a: int, b: str, v: E }\nmigrate "m" (row: T) { row.v = E.Z }\n' + MAIN
    if os.environ.get("BUILT"): return
    S5 = 'struct O { a: int }\ntable T { c: str was a, b: str }\nmigrate "m" (row: T, old: O) { print(old.a) }\n' + MAIN
    p = twin.build_all([{"p.zepto": s} for s in (S1, S3, S4, S5)]); h = HEAD % (2, TH, "", "")
    far = [[["T", {"id": i, "a": i, "b": "x"}]] for i in (200000, 60000, 150000, 250000)]
    expect("a rule inside a new column", p[0], data(h, *R), r"line 2 \.v\.z must be from 1 to 9.*not changed", r'"v": \{"z": 1\}.*"v": \{"z": 2\}')
    expect("ids far apart", p[1], data(h, *far), r'^(?!.*"id": 200000).*"id": 250000', r'"id": 60000.*"id": 150000.*"id": 200000.*"id": 250000')
    expect("an enum that holds itself first", p[2], data(h, *R), "not changed", r'"v": "Z"')

    expect("a renamed column whose old values are read, but nobody assigns it", p[3], data(h, *R), r'kept as.*"c": "", "b": "x"', r"no value for the new column `c`.*not changed")
    # the disk refuses, and names that are taken
    wide = twin.build("table T { a: float, b: str }\n" + MAIN)
    for name, prepare in [("the folder cannot be written", lambda d: os.chmod(d, 0o555)), (".keep is a folder", lambda d: (os.makedirs(d + "/tables.jsonl.keep/x"))), (".new is a folder", lambda d: (os.makedirs(d + "/tables.jsonl.new/x"))),
                          ("a kept file cannot be read", lambda d: (Path(d, "tables.jsonl.before-1").write_bytes(b""), os.chmod(d + "/tables.jsonl.before-1", 0))), ("the file cannot be read", lambda d: os.chmod(d + "/tables.jsonl", 0)),
                          ("names that are taken", lambda d: [Path(d, f"tables.jsonl.before-{int(time.time()) + i}{x}").write_bytes(b"other") for i in range(20) for x in ("", "-2", "-4")])]:
        got = []
        for cmd in ([wide / "go", "99999", "d"], [twin.harness(), wide / "decl.json", "d"]):
            box = tempfile.mkdtemp(dir=WORK); d = box + "/d"; shutil.copytree(data(h, *R), d); prepare(d)
            r = subprocess.run([str(c) for c in cmd], cwd=box, capture_output=True, text=True); os.chmod(d, 0o755)
            names = sorted(re.sub(r"\d{6,}", "TIME", n) for n in os.listdir(d)) # Go says where in the program, the harness cannot
            got.append((re.sub(r"\d{6,}", "TIME", re.sub(r"runtime error: listen.*|    at .*\n", "", r.stderr, flags=re.S if "listen" in r.stderr else 0)), names))
        count("folders that refuse")
        if got[0] != got[1]: wrong(name, {"go": got[0], "native": got[1]})



def run_mix(n, seed): # programs of the cases on the files of other cases
    r = random.Random(seed); cs = cases(); programs = sorted({p for _, _, ps in cs for p in ps}); files = [(name, d) for name, d, _ in cs]
    if os.environ.get("BUILT"): programs = [p for p in programs if (twin.TWIN / twin.key_of({"p.zepto": p}) / "decl.json").exists()]
    built = twin.build_all([{"p.zepto": p} for p in programs])
    for name, d, ps in cs: # and on what the first program makes of them
        p = twin.TWIN / twin.key_of({"p.zepto": ps[0]})
        if (p / "decl.json").exists():
            x = twin.run_go(p, d)
            if x[0] == 0: files.append((name + ", after a start", x[4] + "/d"))
    kinds = parallel(lambda j: (check_pair(f"{files[j[1]][0]}, with {built[j[0]].name}", built[j[0]], files[j[1]][1]), classify(twin.run_go(built[j[0]], files[j[1]][1])))[1],
                     [(r.randrange(len(built)), r.randrange(len(files))) for _ in range(n)])
    for k in kinds: count(k)


# --- random programs ---

TYPES = ["int", "int", "float", "big", "bool", "str", "str", "int?", "float?", "str?", "[int]", "[float]", "{str: int}", "{str: float}", "{int}", "(int, str)", "(float, str)", "Addr", "Addr?", "[Addr]", "Kind", "Kind?", "Json"]
ADDR = ["struct Addr { city: str }", "struct Addr { city: str, zip: int = 7 }", 'struct Addr { city: str, zip: float = 1.5 }', "struct Addr { city: str, zip: int(0..99) = 3, tag: str? }", "struct Addr { zip: int }", "struct Addr { city: str, zip: int }"]
KIND = ["enum Kind { A, B }", "enum Kind { A, B(n: int) }", "enum Kind { B(n: float), A, C }", "enum Kind { B(int), A }", "enum Kind { A, B(n: int, a: Addr), C }"]
DEFAULT = {"int": "7", "float": "1.5", "big": "5", "bool": "true", "str": '"d"', "[int]": "[1, 2]", "[float]": "[0.5]", "{str: int}": '{"k": 1}', "{str: float}": '{"k": 1.5}', "{int}": "{4}", "(int, str)": '(1, "t")', "(float, str)": '(1.5, "t")', "[Addr]": "[]", "Kind": "Kind.A", "Json": 'Json.JStr("j")'}
COMPUTED = {"int": "row.id * 3", "float": "float(row.id) / 2.0", "big": "big(row.id)", "bool": "row.id % 2 == 0", "str": 'f"r{row.id}"', "[int]": "[row.id, 1]", "[float]": "[0.5]", "{str: int}": '{"id": row.id}', "{str: float}": '{"k": 2.5}', "{int}": "{row.id}", "(int, str)": '(row.id, "c")',
            "(float, str)": '(0.5, "c")', "[Addr]": "[]", "Kind": "Kind.A", "Json": "Json.JNull", "int?": "none", "float?": "none", "str?": "none", "Addr?": "none", "Kind?": "none"}


class Random:
    def __init__(self, seed): self.r = random.Random(seed)

    def program(self):
        r = self.r; tables, taken = [], []
        addr, kind = r.choice(ADDR), r.choice(KIND)
        names = r.sample(["Task", "Todo", "Log"], r.choice([1, 1, 2, 2, 3])); was = [n for n in ["Task", "Todo", "Log"] if n not in names]
        for t in names:
            cols = []
            for c in r.sample("abcde", r.randint(1, 4)): cols.append([c, r.choice(TYPES) if r.random() < .4 else {"a": "int", "b": "str", "c": "float", "d": "[int]", "e": "Addr"}[c], "", "", ""])
            free = [c for c in "abcde" if c not in [x[0] for x in cols]]
            for x in cols:
                if x[1] in ("int", "str", "int?", "bool") and r.random() < .12: x[2] = " unique"
                if free and r.random() < .25: x[3] = " was " + free.pop(r.randrange(len(free)))
                elif r.random() < .04: # its old name goes to a new one
                    o = [y for y in cols if y is not x and not any(z[3] == " was " + y[0] for z in cols) and not y[3]]
                    if o and not any(z[3] == " was " + x[0] for z in cols): x[3] = " was " + o[0][0]
                if x[1] in DEFAULT and r.random() < .35: x[4] = " = " + DEFAULT[x[1]]
                if x[1] == "Addr" and not x[4] and r.random() < .3: x[1] = "Addr?"
            old = was.pop() if was and r.random() < .3 else None
            extra = ", unique(%s, %s)" % tuple(x[0] for x in r.sample(cols, 2)) if len(cols) > 1 and r.random() < .08 else ""
            tables.append((t, old, cols, extra))
        src = [addr, kind]
        for t, old, cols, extra in tables: src.append(f"table {t}{' was ' + old if old else ''} {{ " + ", ".join(f"{n}: {ty}{u}{w}{d}" for n, ty, u, w, d in cols) + extra + " }")
        for t, old, cols, _ in tables:
            for c in "abcde":
                if r.random() < .2 and c not in [x[0] for x in cols] and " was " + c not in [x[3] for x in cols]: src.append(f"drop {t}.{c}")
        for n in ["Task", "Todo", "Log"]:
            if n not in names and n not in [t[1] for t in tables] and r.random() < .4: src.append("drop " + n)
        for i, m in enumerate(r.sample(["m1", "m2", "m3", "m4"], r.choice([0, 0, 1, 1, 2, 3]))):
            t, _, cols, _ = r.choice(tables); body = []; reads = None
            for x in r.sample(cols, r.randint(0, len(cols))):
                if x[1] in COMPUTED: body.append(f"row.{x[0]} = {COMPUTED[x[1]]}")
            if r.random() < .3: body.append("if row.id % 3 == 0 { row.delete() }")
            if r.random() < .2 and all(x[1] in COMPUTED for x in cols): body.append("if row.id == 2 { " + f"{t}.add(" + ", ".join(f"{x[0]}={COMPUTED[x[1]]}" for x in cols) + ") }")
            if r.random() < .1: body.append('if row.id == 4 { fail("four") }')
            r.shuffle(body)
            if r.random() < .45:
                c = r.choice("abcde"); ty = r.choice([x for x in TYPES if x != "Json"]) if r.random() < .3 else {"a": "int", "b": "str", "c": "float", "d": "[int]", "e": "Addr"}[c]; reads = (c, ty)
                into = [x for x in cols if x[1] == "str"]
                if into and ty in ("int", "str", "float"): body.append(f'row.{into[0][0]} = f"{{old.{c}}}"')
                if [c, ty] in [x[:2] for x in cols]: body.append(f"row.{c} = old.{c}")
            if reads: src.append(f"struct Old{i} {{ {reads[0]}: {reads[1]} }}")
            block = "{\n    " + "\n    ".join(body) + "\n}" if body else "{}"
            if not reads and r.random() < .3: src.append(f'migrate "{m}" {{\n    for row in {t} {block}\n}}')
            else: src.append(f'migrate "{m}" (row: {t}{f", old: Old{i}" if reads else ""}) {block}')
        return "\n".join(src) + MAIN

    def value(self, t, addr, kind):
        r = self.r
        if t.endswith("?"): return None if r.random() < .4 else self.value(t[:-1], addr, kind)
        if t == "Addr":
            v = {}
            if "city" in addr: v["city"] = r.choice(["Riga", "", "\u00d6rebro \"x\""])
            if "zip: int" in addr: v["zip"] = r.choice([0, 5, 99] + ([2**60 + 1] if "0..99" not in addr and r.random() < .1 else []))
            if "zip: float" in addr: v["zip"] = r.choice([0.5, 2, 1e300])
            if "tag" in addr: v["tag"] = r.choice([None, "t"])
            return v
        if t == "Kind":
            if r.random() < .5: return "A"
            if "B(n: int)" in kind: return {"B": {"n": r.randint(0, 9)}}
            if "B(n: float)" in kind: return {"B": {"n": r.choice([1, 2.5])}}
            if "B(int)" in kind: return {"B": [r.randint(0, 9)]}
            return "B" if "B }" in kind else {"B": {"n": 1, "a": self.value("Addr", addr, kind)}}
        if t == "Json": return r.choice([None, 1, 2.5, "s", [1, "x"], {"k": None}, True])
        if t[0] == "[": return [self.value(t[1:-1], addr, kind) for _ in range(r.randint(0, 3))]
        if t == "{int}": return r.sample(range(9), r.randint(0, 3))
        if t[0] == "{": return {k: self.value(t[6:-1], addr, kind) for k in r.sample("xyz", r.randint(0, 2))}
        if t[0] == "(": return [self.value(x, addr, kind) for x in t[1:-1].split(", ")]
        return {"int": lambda: r.choice([0, 1, -3, 5, 5, r.randint(-99, 99), 2**53 + 1 if r.random() < .1 else 8]), "float": lambda: r.choice([0.5, -0.25, 3, 1e21, 1e-7]), "big": lambda: r.choice([1, 10**25, -4]),
                "bool": lambda: r.random() < .5, "str": lambda: r.choice(["", "a", "b", "r1", "d\u00eda", 'q"q', "\u2028"])}[t]()

    def file(self, src, damage):
        """Rows for the tables of a program, as Zepto 0.1 wrote them (there is no header)."""
        r = self.r; addr, kind = src.split("\n")[:2]; out, ids = [], {}
        for t, body in re.findall(r"^table (\w+)(?: was \w+)? \{ (.*) \}$", src, re.M):
            cols = re.findall(r"([a-e]): ((?:\[\w+\]|\{[^}]*\}|\([^)]*\)|\w+)\??)", re.sub(r" = (?:\"[^\"]*\"|\[[^\]]*\]|\{[^}]*\}|\([^)]*\)|[\w.]+(?:\([^)]*\))?)", "", body)); seen = set()
            for i in range(1, r.choice([0, 1, 2, 3, 6]) + 1):
                row = {"id": i}
                for c, ty in cols:
                    v = self.value(ty, addr, kind)
                    if re.search(rf"\b{c}: [^,]* unique", body) or "unique(" in body:
                        for _ in range(9):
                            if (c, json.dumps(v)) not in seen: break
                            v = self.value(ty, addr, kind)
                        seen.add((c, json.dumps(v)))
                    row[c] = v
                if damage and r.random() < .3: row.pop(r.choice([c for c, _ in cols]), None)
                if damage and r.random() < .2: row[r.choice("abcde")] = self.value(r.choice(TYPES), addr, kind)
                out.append([t, row])
            if r.random() < .3: out.append([t, r.randint(1, 8)])
        if damage: r.shuffle(out)
        lines = []
        while out: n = r.randint(1, 3); lines.append(out[:n]); out = out[n:]
        return data(*lines)


def run_cross(seeds, first):
    for seed in range(first, first + seeds):
        g = Random(seed); srcs = []
        check = Path(WORK, "c.zepto")
        while len(srcs) < int(os.environ.get("PROGRAMS", 40)):
            s = g.program(); check.write_text(s)
            p = subprocess.run([str(twin.CHECKER), "check", str(check)], capture_output=True, text=True)
            if p.returncode == 0: srcs.append(s)
            else:
                count("random programs that do not compile")
                if os.environ.get("WHY"): print(p.stderr)
        built = twin.build_all([{"p.zepto": s} for s in srcs]); folders = []
        for p, s in zip(built, srcs):
            folders.append(g.file(s, True))
            d = g.file(s, False); go = twin.run_go(p, d)
            folders.append(go[4] + "/d"); count("data files" if go[0] == 0 else "data files without a header")
        def one(job):
            (i, p), (k, d) = job
            check_pair(f"seed {seed}, program {i} on file {k}", p, d)
        jobs = [(p, d) for p in enumerate(built) for d in enumerate(folders)]
        parallel(one, jobs)
        for i, _ in enumerate(built): count("programs")
        sample = random.Random(seed).sample(jobs, 150)
        for x in parallel(lambda j: twin.run_go(j[0][1], j[1][1]), sample): count("of 150 per seed: " + classify(x)); shutil.rmtree(x[4])
        for d in folders: shutil.rmtree(d, ignore_errors=True)


# --- kills ---

OLD = "table Todo { name: str, minutes: float, notes: str }\ntable Log { text: str }\n" + MAIN
NEW = ('table Log { text: str, n: int = 4 }\ntable Task was Todo {\n    title: str was name\n    seconds: int\n}\ntable Comment { task_id: int, text: str }\nstruct OldTask { minutes: float, notes: str }\n'
       'migrate "to tasks" (row: Task, old: OldTask) {\n    row.seconds = round(old.minutes * 60.0)\n    if old.notes != "" { Comment.add(task_id=row.id, text=old.notes) }\n    if row.id % 7 == 0 { row.delete() }\n}\nmigrate "once" { for l in Log { l.n = len(Task) } }\n' + MAIN)
POINTS = ["planned", "migrating", "half-written", "written", "kept", "renamed"]


def run_kills(moments):
    old, new = twin.build_all([{"p.zepto": s} for s in (OLD, NEW)]); r = random.Random(5)
    for n in (0, 1, 60, 4000):
        start = data(*rows("Todo", *[{"name": f"t{i}", "minutes": i / 4, "notes": "n" * (i % 3)} for i in range(n)]), *rows("Log", {"text": "x"}))
        x = twin.run_go(old, start); folder = x[4] + "/d"
        for point in POINTS:
            for where, what in ((start, "0.1"), (folder, "0.2")):
                x = twin.compare(new, where, {"ZEPTO_TEST_KILL": point}); count("kills at a point")
                if x: wrong(f"{n} rows of {what}, killed at {point}", x)
    before = Path(folder, "tables.jsonl").read_bytes(); want = twin.run_go(new, folder)
    t = time.time(); x = twin.run([twin.harness(), new / "decl.json", "d"], folder); takes = time.time() - t; shutil.rmtree(x[4])
    if x[3] != want[3]: wrong("4000 rows", "another result")
    def one(delay):
        box = tempfile.mkdtemp(dir=WORK); d = box + "/d"; shutil.copytree(folder, d); times = 1 + (delay * 1e6 % 3 < 1)
        for _ in range(times):
            p = subprocess.Popen([twin.harness(), str(new / "decl.json"), d], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); time.sleep(delay); p.kill(); p.wait()
        now = Path(d, "tables.jsonl").read_bytes(); count("kills at a random moment", times)
        if now != before:
            count("of them after the new file was in place")
            if twin.EPOCH.sub(b"EPOCH", now, count=1) != want[3]["tables.jsonl"]: wrong(f"killed after {delay}", "the file is neither the old nor the new one")
        elif p.returncode == 0: wrong(f"killed after {delay}", "it ended, but the file is the old one")
        x = twin.run([twin.harness(), new / "decl.json", "d"], d) if r.random() < .5 else twin.run_go(new, d)
        if x[0] != 0 or x[3] != want[3]: wrong(f"killed after {delay}, started again", {"stderr": x[2], "files": {k: len(v) for k, v in x[3].items()}, "wanted": {k: len(v) for k, v in want[3].items()}})
        shutil.rmtree(x[4]); shutil.rmtree(box)
    parallel(one, [r.random() * takes * 1.6 for _ in range(moments)])


# --- size ---

def run_large(n):
    old, new = twin.build_all([{"p.zepto": s} for s in (OLD, NEW)]); r = random.Random(9)
    for kind in ("dense", "with gaps", "far apart", "shuffled"):
        ids = {"dense": range(1, 3001), "with gaps": sorted(r.sample(range(1, 150000), 3000)), "far apart": sorted(r.sample(range(1, 10**12), 2000)), "shuffled": r.sample(range(1, 60000), 3000)}[kind]
        d = data(*[[["Todo", {"id": i, "name": f"t{i}", "minutes": 1.5, "notes": "n"}]] for i in ids], *[[["Todo", i]] for i in list(ids)[::5]], *[[["Todo", {"id": i, "name": "again", "minutes": 2, "notes": ""}]] for i in list(ids)[1::5]])
        x = twin.compare(new, d); count("comparisons")
        if x: wrong(f"ids {kind}", str(x)[:3000])
    d = tempfile.mkdtemp(dir=WORK)
    with open(d + "/tables.jsonl", "w") as f:
        f.write(json.dumps(["zepto-data", 2, {"file": "0" * 16, "tables": {"Todo": [["id", "int"], ["name", "str"], ["minutes", "float"], ["notes", "str"]], "Log": [["id", "int"], ["text", "str"]]}, "types": {}, "migrated": []}]) + "\n")
        for i in range(1, n + 1): f.write(f'[["Todo", {{"id": {i}, "name": "task number {i}", "minutes": {i % 100}.5, "notes": "{"some notes" * (i % 3)}"}}]]\n')
    plain = twin.build("table Todo { name: str, minutes: float, notes: str?, x: int = 1 }\ntable Log { text: str }\n" + MAIN)
    for what, program in (("two migrates", new), ("a new column", plain)):
        res = {}
        for who, cmd in (("Go", [program / "go", "99999", "d"]), ("native", [twin.harness(), program / "decl.json", "d"])):
            t = time.time(); x = twin.run(["/usr/bin/time", "-l" if twin.MAC else "-v", *cmd], d, timeout=900); t = time.time() - t
            m = re.search(r"(\d+)\s+maximum resident|Maximum resident set size \(kbytes\): (\d+)", x[2]); mem = int(m[1]) >> 20 if m[1] else int(m[2]) >> 10
            cpu = re.search(r"([\d.]+) user\s+([\d.]+) sys", x[2]); res[who] = x[3]; shutil.rmtree(x[4])
            print(f"{n} rows, {what}, {who}: {t:.1f} s{f' ({float(cpu[1]) + float(cpu[2]):.1f} s of processor)' if cpu else ''}, {mem} MB", flush=True)
        if res["Go"] != res["native"]: wrong(f"{n} rows", "another file")


def run_order():
    """Linux: the old file is copied and the copy is on the disk before it gets its name, and the new file before it takes the place."""
    d = Path(WORK, "order"); (d / "src").mkdir(parents=True); (d / "src/p.zepto").write_text(NEW); twin.declare(d)
    subprocess.run(["gcc", "-include", "signal.h", "-o", WORK + "/trace", str(twin.HERE / "trace.c")], check=True)
    start = data(*rows("Todo", *[{"name": "n", "minutes": 1.5, "notes": ""}] * 3000))
    subprocess.run([WORK + "/trace", WORK + "/log", twin.harness(), str(d / "decl.json"), start], check=True, capture_output=True)
    seen = [l for l in Path(WORK, "log").read_text().splitlines() if l.split()[-1].startswith(("tables", "order", "rename", os.path.basename(start)))]
    short = [l for i, l in enumerate(seen) if i == 0 or l != seen[i - 1]]
    want = ["write tables.jsonl.new", "fsync tables.jsonl.new", "write tables.jsonl.keep", "fsync tables.jsonl.keep", "rename", "fsync " + os.path.basename(start), "cut tables.jsonl"]
    count("system calls in order", len(short))
    if [l.strip() for l in short][:len(want)] != want: wrong("the order of system calls", {"seen": short, "wanted": want})


if __name__ == "__main__":
    what, more = sys.argv[1], [int(x) for x in sys.argv[2:]]
    {"cases": run_cases, "cross": lambda: run_cross((more + [1])[0], (more + [1, 1])[1]), "mix": lambda: run_mix((more + [3000])[0], (more + [1, 1])[1]), "kills": lambda: run_kills((more + [200])[0]), "order": run_order, "large": lambda: run_large((more + [1000000])[0])}[what]()
    finish()
