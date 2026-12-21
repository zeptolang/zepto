"""Out-of-order row ids that cross from sparse to dense storage in perID must not lose rows,
miscount rows, read the wrong old offset/size, or run a migrate twice on one row."""
import json, os, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks
from webtest import Server

zepto = os.path.abspath(sys.argv[1])
TAIL = '\nroute GET "/rows" () -> [T] { return [r for r in T] }\nroute POST "/add" () -> int { return T.add(a=0, b="new").id }\nroute GET "/health" () -> str { return "ok" }\nfn main() { serve(port=int(args()[0]), data=args()[1]) }\n'
HEAD = ["zepto-data", 2, {"file": "0123456789abcdef", "tables": {"T": [["id", "int"], ["a", "int"], ["b", "str"]]}, "types": {}, "migrated": []}]


def write_data(d, *lines):
    Path(d, "tables.jsonl").write_text("".join(json.dumps(l) + "\n" for l in lines))


def main():
    c = Checks("06_out_of_order_ids")
    with tempfile.TemporaryDirectory(prefix="t06-") as tmp:
        def build(name, src):
            p = Path(tmp, f"{name}.zepto")
            p.write_text(src)
            out = Path(tmp, name)
            r = subprocess.run([zepto, "build", str(p), "-o", str(out)], capture_output=True, text=True)
            assert r.returncode == 0, r.stderr
            return str(out)

        def run_server(binary, lines, want_stderr=None):
            d = tempfile.mkdtemp(dir=tmp)
            write_data(d, *lines)
            s = Server([binary])
            Path(s.dir).rmdir()
            s.dir = d
            try:
                s.start()
                rows = s.get("/rows").json()
                added = s.post("/add").json() if "/add" in open(binary + ".zepto").read() else None
            except Exception as e:
                s.stop()
                out = s.output()
                s.log.close(); os.unlink(s.log.name)
                return None, None, f"{e}: {out}"
            s.stop()
            out = s.output()
            s.log.close(); os.unlink(s.log.name)
            return rows, added, out

        # 1. Format 2: new column with default, ids (200000, 60000, 150000, 250000)
        b_col = build("col", 'table T { a: int, b: str, c: int = 1 }\n' + TAIL)
        far = [[["T", {"id": i, "a": i, "b": "x"}]] for i in (200000, 60000, 150000, 250000)]
        rows, added, out = run_server(b_col, [HEAD, *far])
        want_ids = [60000, 150000, 200000, 250000]
        c(rows is not None and [r["id"] for r in rows] == want_ids, "format 2 keeps all four out-of-order ids", (rows, out))
        c(added == 250001, "next id after 250000 is 250001", added)

        # 2. Format 0.1 (no header): same out-of-order ids
        rows01, _, out01 = run_server(b_col, far)
        c(rows01 is not None and [r["id"] for r in rows01] == want_ids, "format 0.1 keeps all four out-of-order ids", (rows01, out01))

        # 3. Update sparse id 200000 after dense grows past it + migrate reading old
        b_mig = build("mig", '''struct OldT { a: int, b: str }
table T { a: int, b: str, seen: int = 0, order: int = -1, prev: int = -1 }
migrate "m" (row: T, old: OldT) {
    row.seen += 1
    row.order = len(T.all(b="done"))
    row.b = "done"
    row.prev = old.a
}
route GET "/rows" () -> [T] { return [r for r in T] }
route GET "/health" () -> str { return "ok" }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
''')
        lines_upd = [
            HEAD,
            [["T", {"id": 200000, "a": 10, "b": "first"}]],
            [["T", {"id": 60000, "a": 1, "b": "x"}]],
            [["T", {"id": 150000, "a": 2, "b": "x"}]],
            [["T", {"id": 250000, "a": 3, "b": "x"}]],
            [["T", {"id": 200000, "a": 20, "b": "second-longer-string"}]],
        ]
        rows, _, out = run_server(b_mig, lines_upd)
        c(rows is not None and len(rows) == 4, "updated sparse id keeps 4 rows", (rows, out))
        if rows:
            c([r["id"] for r in rows] == want_ids, "rows stay in id order", rows)
            c(all(r["seen"] == 1 for r in rows), "migrate runs once per row", rows)
            c([r["order"] for r in rows] == [0, 1, 2, 3], "migrate visits rows in ascending id order", rows)
            c([r["prev"] for r in rows] == [1, 2, 20, 3], "old reads the latest stored row for id 200000", rows)
            c("for the 4 stored rows of `T`" in out, "stored row count is 4", out)

        # 4. Delete sparse id 200000 after dense grows past it
        lines_del = [
            HEAD,
            [["T", {"id": 200000, "a": 10, "b": "x"}]],
            [["T", {"id": 60000, "a": 1, "b": "x"}]],
            [["T", {"id": 150000, "a": 2, "b": "x"}]],
            [["T", {"id": 250000, "a": 3, "b": "x"}]],
            [["T", 200000]],
        ]
        rows, _, out = run_server(b_mig, lines_del)
        c(rows is not None and [r["id"] for r in rows] == [60000, 150000, 250000], "deleting sparse id after dense growth removes it", (rows, out))
        c("for the 3 stored rows of `T`" in out, "stored row count after delete is 3", out)

        # 5. Delete sparse id BEFORE dense growth, then delete again after dense growth
        lines_del2 = [
            HEAD,
            [["T", {"id": 200000, "a": 10, "b": "x"}]],
            [["T", 200000]],
            [["T", {"id": 60000, "a": 1, "b": "x"}]],
            [["T", {"id": 150000, "a": 2, "b": "x"}]],
            [["T", {"id": 250000, "a": 3, "b": "x"}]],
            [["T", 200000]],
        ]
        rows, _, out = run_server(b_mig, lines_del2)
        c(rows is not None and [r["id"] for r in rows] == [60000, 150000, 250000], "double delete across sparse->dense keeps 3 rows", (rows, out))
        c("for the 3 stored rows of `T`" in out, "stored row count after double delete is 3", out)

        # 6. Negative, zero, dense, crossed-sparse, and huge sparse ids mixed
        mixed_ids = [10**12, 200000, -50, 60000, 150000, 250000, -100000, 0, 1]
        lines_mix = [HEAD, *[[["T", {"id": i, "a": i, "b": "x"}]] for i in mixed_ids]]
        rows, _, out = run_server(b_mig, lines_mix)
        want_mix = sorted(mixed_ids)
        c(rows is not None and [r["id"] for r in rows] == want_mix, "mixed negative/dense/sparse ids all kept in order", (rows, out))
        if rows:
            c([r["order"] for r in rows] == list(range(len(want_mix))), "migrate visits mixed ids in ascending order", rows)
            c(all(r["seen"] == 1 for r in rows), "migrate visits each mixed id once", rows)

    c.done()


main()
