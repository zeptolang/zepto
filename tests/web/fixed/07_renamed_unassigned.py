"""A renamed column whose type does not carry over and whose old values a migrate reads
without assigning the column must be refused instead of starting with empty values."""
import json, os, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks
from webtest import Server

zepto = os.path.abspath(sys.argv[1])
TAIL = '\nroute GET "/rows" () -> [T] { return [r for r in T] }\nroute GET "/health" () -> str { return "ok" }\nfn main() { serve(port=int(args()[0]), data=args()[1]) }\n'
HEAD_AB = ["zepto-data", 2, {"file": "0123456789abcdef", "tables": {"T": [["id", "int"], ["a", "int"], ["b", "str"]]}, "types": {}, "migrated": []}]
ROWS_AB = [
    [["T", {"id": 1, "a": 1, "b": "x"}]],
    [["T", {"id": 2, "a": 2, "b": "y"}]],
]
HEAD_AC = ["zepto-data", 2, {"file": "0123456789abcdef", "tables": {"T": [["id", "int"], ["a", "int"], ["c", "int"]]}, "types": {}, "migrated": []}]
ROWS_AC = [
    [["T", {"id": 1, "a": 1, "c": 10}]],
    [["T", {"id": 2, "a": 2, "c": 20}]],
]
END = "The program did not start and the data was not changed.\n"


def folder(d):
    return {p.name: p.read_bytes() for p in sorted(Path(d).iterdir())}


def main():
    c = Checks("07_renamed_unassigned")
    with tempfile.TemporaryDirectory(prefix="t07-") as tmp:
        def build(name, src):
            bd = Path(tmp, name)
            bd.mkdir()
            Path(bd, "p.zepto").write_text(src + TAIL)
            out = bd / "p"
            r = subprocess.run([zepto, "build", "p.zepto", "-o", "p"], cwd=bd, capture_output=True, text=True)
            assert r.returncode == 0, r.stderr
            return str(out)

        def make_data(*lines):
            d = tempfile.mkdtemp(dir=tmp)
            Path(d, "tables.jsonl").write_text("".join(json.dumps(l) + "\n" for l in lines))
            return d

        def refused(binary, lines):
            d = make_data(*lines)
            before = folder(d)
            p = subprocess.run([binary, "99999", d], capture_output=True, text=True, timeout=30)
            return p.returncode, p.stderr, folder(d) == before, os.path.join(d, "tables.jsonl")

        def serves(binary, lines):
            d = make_data(*lines)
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

        # 1. Renamed column, incompatible type, migrate reads old.a without assigning row.c -> MUST REFUSE
        b_unassigned = build("unassigned", 'struct O { a: int }\ntable T { c: str was a, b: str }\nmigrate "m" (row: T, old: O) { print(old.a) }\n')
        rc, err, intact, f = refused(b_unassigned, [HEAD_AB, *ROWS_AB])
        want = (
            f'{f}: 2 stored rows of `T` have no value for the new column `c` (p.zepto:2).\n'
            f'    give it a default:               c: str = ""\n'
            f'    or compute it for every row:     migrate "fill c" (row: T) {{ row.c = ... }}\n'
            f'    no migrate that runs now assigns the whole column (`row.c = ...`): "m" (p.zepto:3)\n'
            + END
        )
        c(rc == 1 and intact and err == want, "refuses renamed column read by migrate but not assigned", (rc, intact, err))

        # 2. Same, WITH assignment -> starts and converts
        b_assigned = build("assigned", 'struct O { a: int }\ntable T { c: str was a, b: str }\nmigrate "m" (row: T, old: O) { row.c = f"<{old.a}>" }\n')
        rows, out = serves(b_assigned, [HEAD_AB, *ROWS_AB])
        c(rows == [{"id": 1, "c": "<1>", "b": "x"}, {"id": 2, "c": "<2>", "b": "y"}], "starts when migrate assigns renamed column", (rows, out))

        # 3. Same, WITH default -> starts with default
        b_default = build("default", 'struct O { a: int }\ntable T { c: str was a = "d", b: str }\nmigrate "m" (row: T, old: O) { print(old.a) }\n')
        rows, out = serves(b_default, [HEAD_AB, *ROWS_AB])
        c(rows == [{"id": 1, "c": "d", "b": "x"}, {"id": 2, "c": "d", "b": "y"}], "starts when renamed column has a default", (rows, out))

        # 4. No migrate at all -> single problem about type mismatch, no duplicate unfilled message
        b_nomig = build("nomig", 'table T { c: str was a, b: str }\n')
        rc, err, intact, _ = refused(b_nomig, [HEAD_AB, *ROWS_AB])
        c(rc == 1 and intact and "have `a` as int, but the program declares it as str" in err and "no value for the new column" not in err,
          "no migrate reports type mismatch without duplicate unfilled error", (rc, err))

        # 5. Stored table has both a and c (int), program has c: str was a, migrate reads both without assigning c -> MUST REFUSE
        b_both = build("both", 'struct O { a: int, c: int }\ntable T { c: str was a }\nmigrate "m" (row: T, old: O) { print(old.a, old.c) }\n')
        rc, err, intact, _ = refused(b_both, [HEAD_AC, *ROWS_AC])
        c(rc == 1 and intact and "have no value for the new column `c`" in err,
          "refuses when both stored columns are read without assigning c", (rc, intact, err))

        # 6. Stored table has both a and c (int), migrate reads only c (not a) -> reports collision only, no duplicate
        b_only_c = build("only_c", 'struct O { c: int }\ntable T { c: str was a }\nmigrate "m" (row: T, old: O) { print(old.c) }\n')
        rc, err, intact, _ = refused(b_only_c, [HEAD_AC, *ROWS_AC])
        c(rc == 1 and intact and "cannot move one onto the other" in err and "no value for the new column" not in err,
          "reports collision without duplicate unfilled error when old name is not read", (rc, err))

        # 7. Compatible type c: int was a with migrate reading old.a without assigning c -> carries over
        b_compat = build("compat", 'struct O { a: int }\ntable T { c: int was a, b: str }\nmigrate "m" (row: T, old: O) { print(old.a) }\n')
        rows, out = serves(b_compat, [HEAD_AB, *ROWS_AB])
        c(rows == [{"id": 1, "c": 1, "b": "x"}, {"id": 2, "c": 2, "b": "y"}], "compatible renamed column still carries over", (rows, out))

    c.done()


main()
