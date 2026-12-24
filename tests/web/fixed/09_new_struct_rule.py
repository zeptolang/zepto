"""A new column whose type contains a struct with a field rule must hold an empty value until
a migrate fills it, then check all rules after migrates finish."""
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
    c = Checks("09_new_struct_rule")
    with tempfile.TemporaryDirectory(prefix="t09-") as tmp:
        def build(name, src):
            bd = Path(tmp, name)
            bd.mkdir()
            Path(bd, "p.zepto").write_text(src + TAIL)
            r = subprocess.run([zepto, "build", "p.zepto", "-o", "p"], cwd=bd, capture_output=True, text=True)
            assert r.returncode == 0, r.stderr
            return str(bd / "p")

        def make_data(*lines):
            d = tempfile.mkdtemp(dir=tmp)
            Path(d, "tables.jsonl").write_text("".join(json.dumps(l) + "\n" for l in lines))
            return d

        def serves(binary, lines, reuse_dir=None):
            d = reuse_dir or make_data(*lines)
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
                return None, out, d
            s.stop()
            out = s.output()
            s.log.close(); os.unlink(s.log.name)
            return rows, out, d

        def refused(binary, lines):
            d = make_data(*lines)
            before = folder(d)
            p = subprocess.run([binary, "99999", d], capture_output=True, text=True, timeout=30)
            return p.returncode, p.stderr, folder(d) == before

        # 1. New struct column with a rule, filled by a per-row migrate -> starts and restarts
        b1 = build("basic", '''struct A { z: int(1..9) }
table T { a: int, b: str, v: A }
migrate "m" (row: T) { row.v = A(row.id) }
''')
        rows, out, d1 = serves(b1, [HEAD, *ROWS])
        want1 = [{"id": 1, "a": 1, "b": "x", "v": {"z": 1}}, {"id": 2, "a": 2, "b": "y", "v": {"z": 2}}]
        c(rows == want1, "new struct column with rule starts when migrate fills it", (rows, out))
        if rows == want1:
            rows2, out2, _ = serves(b1, [], reuse_dir=d1)
            c(rows2 == want1, "restarts cleanly on migrated data", (rows2, out2))

        # 2. Same struct column WITHOUT a migrate -> still refused
        b2 = build("nomig", '''struct A { z: int(1..9) }
table T { a: int, b: str, v: A }
''')
        rc, err, intact = refused(b2, [HEAD, *ROWS])
        c(rc == 1 and intact and "have no value for the new column `v`" in err,
          "new struct column with rule and no migrate is refused", (rc, intact, err))

        # 3. Migrate leaves the empty value A(0) in row 2 -> refused after migrate by table rule check
        b3 = build("partial_mig", '''struct A { z: int(1..9) }
table T { a: int, b: str, v: A }
migrate "m" (row: T) {
    if row.id == 1 { row.v = A(5) } else { row.v = row.v }
}
''')
        rc, err, intact = refused(b3, [HEAD, *ROWS])
        c(rc == 1 and intact and "row 2 of `T` breaks a rule of the table" in err and "v.z must be from 1 to 9" in err,
          "row left unfilled with invalid empty struct is refused after migrate", (rc, intact, err))

        # 4. Migrate sets invalid value A(99) -> refused after migrate
        b4 = build("bad_mig", '''struct A { z: int(1..9) }
table T { a: int, b: str, v: A }
migrate "m" (row: T) { row.v = A(99) }
''')
        rc, err, intact = refused(b4, [HEAD, *ROWS])
        c(rc == 1 and intact and "row 1 of `T` breaks a rule of the table" in err and "v.z must be from 1 to 9" in err,
          "invalid value written by migrate is refused", (rc, intact, err))

        # 5. Deeply nested structs, type alias rules, str(date), list size rule, tuple, map defaults, and recursive enum holding ruled struct
        b5 = build("deep", '''type Tag = str("red" | "blue")
let DEF = ["a"]
struct Leaf { z: int(1..9), day: str(date), tag: Tag, xs: [int](1..5), label: str = "ok" }
struct Outer { inner: Leaf, notes: [str] = DEF, meta: {str: int} = {"k": 1} }
enum Wrap { N(Wrap), Z(Leaf) }
table T { a: int, b: str, o: Outer, pair: (int, Leaf), w: Wrap, extra: {str: int} = {"e": 2} }
migrate "m" (row: T) {
    row.o.notes.append(f"r{row.id}")
    let lf = Leaf(row.id, "2026-05-01", "red", [row.id])
    row.o = Outer(lf, notes=row.o.notes, meta=row.o.meta)
    row.pair = (row.id, Leaf(row.id, "2026-05-02", "blue", [1, 2]))
    row.w = Z(Leaf(row.id, "2026-05-03", "red", [3]))
}
''')
        rows, out, _ = serves(b5, [HEAD, *ROWS])
        c(rows is not None and len(rows) == 2
          and rows[0]["o"]["inner"] == {"z": 1, "day": "2026-05-01", "tag": "red", "xs": [1], "label": "ok"}
          and rows[0]["o"]["notes"] == ["a", "r1"]
          and rows[0]["o"]["meta"] == {"k": 1}
          and rows[1]["o"]["notes"] == ["a", "r2"]
          and rows[1]["extra"] == {"e": 2}
          and rows[1]["pair"] == [2, {"z": 2, "day": "2026-05-02", "tag": "blue", "xs": [1, 2], "label": "ok"}]
          and rows[1]["w"] == {"Z": [{"z": 2, "day": "2026-05-03", "tag": "red", "xs": [3], "label": "ok"}]},
          "nested structs, tuples, recursive enum with ruled struct, map defaults, and cloned global default all work", (rows, out))

        # 6. Once-migrate fills the new ruled struct column
        b6 = build("once", '''struct A { z: int(1..9) }
table T { a: int, b: str, v: A }
migrate "m" {
    for t in T { t.v = A(t.id + 2) }
}
''')
        rows, out, _ = serves(b6, [HEAD, *ROWS])
        c(rows == [{"id": 1, "a": 1, "b": "x", "v": {"z": 3}}, {"id": 2, "a": 2, "b": "y", "v": {"z": 4}}],
          "once-migrate fills new struct column with rule", (rows, out))

        # 7. Zepto 0.1 file: row 1 has valid v, row 2 lacks v -> migrate fills row 2
        b7 = build("v01", '''struct A { z: int(1..9) }
table T { a: int, b: str, v: A }
migrate "m" (row: T) {
    if row.id == 2 { row.v = A(7) }
}
''')
        rows01 = [
            [["T", {"id": 1, "a": 1, "b": "x", "v": {"z": 5}}]],
            [["T", {"id": 2, "a": 2, "b": "y"}]],
        ]
        rows, out, _ = serves(b7, rows01)
        c(rows == [{"id": 1, "a": 1, "b": "x", "v": {"z": 5}}, {"id": 2, "a": 2, "b": "y", "v": {"z": 7}}],
          "0.1 partial ruled struct column keeps stored row and fills missing row", (rows, out))

        # 8. Zepto 0.1 file where row 1 has an INVALID stored v -> still refused as bad stored JSON
        bad01 = [
            [["T", {"id": 1, "a": 1, "b": "x", "v": {"z": 99}}]],
            [["T", {"id": 2, "a": 2, "b": "y"}]],
        ]
        rc, err, intact = refused(b7, bad01)
        c(rc == 1 and intact and "line 1 .v.z must be from 1 to 9" in err,
          "invalid stored struct field in 0.1 row is still refused", (rc, intact, err))

        # 9. Damaged format 2 row missing a required stored column while another column is empty -> still refused
        dmg = [
            HEAD,
            [["T", {"id": 1, "a": 1}]],
        ]
        rc, err, intact = refused(b1, dmg)
        c(rc == 1 and intact and "line 2 .b is missing" in err,
          "damaged row missing required stored column is still refused", (rc, intact, err))

    c.done()


main()
