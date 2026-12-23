"""A recursive enum whose first variant holds itself (directly or mutually) must pick the first
constructible variant as the temporary empty value for a new column."""
import json, os, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks
from webtest import Server

zepto = os.path.abspath(sys.argv[1])
TAIL = '\nroute GET "/rows" () -> [T] { return [r for r in T] }\nroute GET "/health" () -> str { return "ok" }\nfn main() { serve(port=int(args()[0]), data=args()[1]) }\n'
HEAD = ["zepto-data", 2, {"file": "0123456789abcdef", "tables": {"T": [["id", "int"], ["a", "int"], ["b", "str"]]}, "types": {}, "migrated": []}]
ROWS = [
    [["T", {"id": 1, "a": 1, "b": "x"}]],
    [["T", {"id": 2, "a": 2, "b": "y"}]],
]


def folder(d):
    return {p.name: p.read_bytes() for p in sorted(Path(d).iterdir())}


def main():
    c = Checks("08_recursive_enum_col")
    with tempfile.TemporaryDirectory(prefix="t08-") as tmp:
        def build(name, src):
            bd = Path(tmp, name)
            bd.mkdir()
            Path(bd, "p.zepto").write_text(src + TAIL)
            r = subprocess.run([zepto, "build", "p.zepto", "-o", "p"], cwd=bd, capture_output=True, text=True)
            assert r.returncode == 0, r.stderr
            return str(bd / "p")

        def make_data():
            d = tempfile.mkdtemp(dir=tmp)
            Path(d, "tables.jsonl").write_text("".join(json.dumps(l) + "\n" for l in [HEAD, *ROWS]))
            return d

        def serves(binary):
            d = make_data()
            s = Server([binary])
            Path(s.dir).rmdir()
            s.dir = d
            try:
                s.start()
                rows = s.get("/rows").json()
            except Exception as e:
                s.stop()
                out = s.output()
                s.log.close(); os.unlink(s.log.name)
                return None, f"{e}: {out}"
            s.stop()
            out = s.output()
            s.log.close(); os.unlink(s.log.name)
            return rows, out

        def refused(binary):
            d = make_data()
            before = folder(d)
            p = subprocess.run([binary, "99999", d], capture_output=True, text=True, timeout=30)
            return p.returncode, p.stderr, folder(d) == before

        # 1. Direct self-recursion: enum E { N(E), Z }
        b1 = build("self", '''enum E { N(E), Z }
table T { a: int, b: str, v: E }
migrate "m" (row: T) {
    if row.id == 1 { row.v = N(Z) } else { row.v = row.v }
}
''')
        rows, out = serves(b1)
        c(rows == [{"id": 1, "a": 1, "b": "x", "v": {"N": ["Z"]}}, {"id": 2, "a": 2, "b": "y", "v": "Z"}],
          "direct self-recursive enum picks Z and starts", (rows, out))

        # 2. Multiple self-recursive variants before constructible payload variant
        b2 = build("multi", '''enum Expr { Add(Expr, Expr), Neg(Expr), Num(int), Zero }
table T { a: int, b: str, v: Expr }
migrate "m" (row: T) {
    if row.id == 1 { row.v = Zero } else { row.v = row.v }
}
''')
        rows, out = serves(b2)
        c(rows == [{"id": 1, "a": 1, "b": "x", "v": "Zero"}, {"id": 2, "a": 2, "b": "y", "v": {"Num": [0]}}],
          "picks first constructible variant Num(0) over later Zero", (rows, out))

        # 3. Mutual recursion between two enums, both with base cases
        b3 = build("mutual2", '''enum A { WrapB(B), EndA }
enum B { WrapA(A), EndB }
table T { a: int, b: str, va: A, vb: B }
migrate "m" (row: T) {
    if row.id == 1 { row.va = EndA; row.vb = EndB } else { row.va = row.va; row.vb = row.vb }
}
''')
        rows, out = serves(b3)
        c(rows is not None and rows[1]["va"] == {"WrapB": ["EndB"]} and rows[1]["vb"] == {"WrapA": ["EndA"]},
          "mutual recursion between A and B picks first cycle-free variant", (rows, out))

        # 4. Mutual recursion where only A has a base case
        b4 = build("mutual1", '''enum A { WrapB(B), EndA }
enum B { WrapA(A) }
table T { a: int, b: str, va: A, vb: B }
migrate "m" (row: T) {
    if row.id == 1 { row.va = EndA; row.vb = WrapA(EndA) } else { row.va = row.va; row.vb = row.vb }
}
''')
        rows, out = serves(b4)
        c(rows is not None and rows[1]["va"] == "EndA" and rows[1]["vb"] == {"WrapA": ["EndA"]},
          "mutual recursion where only one enum has a base case succeeds", (rows, out))

        # 5. Mutual recursion between struct and enum, plus tuple cycle, diamond, and list-broken recursion
        b5 = build("complex", '''struct Leaf { x: int }
struct Pair { left: Leaf, right: Leaf }
struct Node { val: int, next: Next }
enum Next { More(Node), Stop }
struct Wrap { pair: (int, Rec) }
enum Rec { Step(Wrap), Done }
enum Tree { Branch([Tree]), TLeaf(int) }
table T { a: int, b: str, pair: Pair, node: Node, rec: Rec, tree: Tree }
migrate "m" (row: T) {
    if row.id == 1 {
        row.pair = Pair(Leaf(1), Leaf(2))
        row.node = Node(1, Stop)
        row.rec = Done
        row.tree = TLeaf(1)
    } else { # the others keep the empty value, which this test looks at
        row.pair = row.pair
        row.node = row.node
        row.rec = row.rec
        row.tree = row.tree
    }
}
''')
        rows, out = serves(b5)
        c(rows is not None and rows[1]["pair"] == {"left": {"x": 0}, "right": {"x": 0}}
          and rows[1]["node"] == {"val": 0, "next": "Stop"}
          and rows[1]["rec"] == "Done"
          and rows[1]["tree"] == {"Branch": [[]]},
          "struct-enum cycle, tuple cycle, diamond reuse, and list-broken cycle all work", (rows, out))

        # 6. Recursive enum WITHOUT a migrate must still be refused
        b6 = build("nomig", 'enum E { N(E), Z }\ntable T { a: int, b: str, v: E }\n')
        rc, err, intact = refused(b6)
        c(rc == 1 and intact and "have no value for the new column `v`" in err,
          "recursive enum without migrate is still refused", (rc, intact, err))

        # 7. Uninhabited enum without migrate reports missing column; with migrate refuses cleanly without modifying data
        b7a = build("uninhab_nomig", 'enum Bad { Self(Bad) }\ntable T { a: int, b: str, v: Bad }\n')
        rc, err, intact = refused(b7a)
        c(rc == 1 and intact and "have no value for the new column `v`" in err,
          "uninhabited enum without migrate reports missing column", (rc, intact, err))

        b7b = build("uninhab_mig", 'enum Bad { Self(Bad) }\ntable T { a: int, b: str, v: Bad }\nmigrate "m" (row: T) { row.v = row.v }\n')
        rc, err, intact = refused(b7b)
        c(rc != 0 and intact and "a value of this type cannot be made" in err,
          "uninhabited enum with migrate fails cleanly without changing data", (rc, intact, err))

    c.done()


main()
