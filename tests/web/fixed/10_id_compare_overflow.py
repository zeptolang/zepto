"""Binary search on row ids must not overflow signed 64-bit subtraction when extreme negative
ids (such as -2^63) coexist with positive ids."""
import json, os, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks
from webtest import Server

zepto = os.path.abspath(sys.argv[1])
MIN_ID = -(1 << 63)
MAX_ID = (1 << 63) - 1
LO_ID = -5000000000000000000
HI_ID = 5000000000000000000

PROG = '''table T { tag: str, n: int }

route GET "/ids" () -> [str] { return [str(r.id) for r in T] }
route GET "/by/{tag}" (tag: str) -> [str] { return [str(r.id) for r in T.all(tag=tag)] }
route GET "/first/{tag}" (tag: str) -> str {
    let r = T.find(tag=tag)
    return if r != none { str(r.id) } else { "none" }
}
route POST "/retag" (id: str, tag: str, fail_after: bool = false) -> str {
    let r = T.get(int(id))!
    r.tag = tag
    if fail_after { fail(418, "undo") }
    return "ok"
}
route DELETE "/row" (id: str) -> str {
    T.get(int(id))!.delete()
    return "ok"
}
route GET "/health" () -> str { return "ok" }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''

PROG_MIG = '''table T { tag: str, n: int, order: int = -1 }
migrate "order" (row: T) {
    row.order = len(T.all(tag="done"))
    row.tag = "done"
}
route GET "/rows" () -> [(str, int)] { return [(str(r.id), r.order) for r in T] }
route GET "/health" () -> str { return "ok" }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''

HEAD = ["zepto-data", 2, {"file": "0123456789abcdef", "tables": {"T": [["id", "int"], ["tag", "str"], ["n", "int"]]}, "types": {}, "migrated": []}]


def write_data(d, *lines):
    Path(d, "tables.jsonl").write_text("".join(json.dumps(l) + "\n" for l in lines))


def main():
    c = Checks("10_id_compare_overflow")
    with tempfile.TemporaryDirectory(prefix="t10-") as tmp:
        def build(name, src):
            p = Path(tmp, f"{name}.zepto")
            p.write_text(src)
            out = Path(tmp, name)
            r = subprocess.run([zepto, "build", str(p), "-o", str(out)], capture_output=True, text=True)
            assert r.returncode == 0, r.stderr
            return str(out)

        b_main = build("main", PROG)
        b_mig = build("mig", PROG_MIG)

        # 1. Fast path load (format 2): extreme negative and positive ids in unsorted order
        d1 = tempfile.mkdtemp(dir=tmp)
        write_data(
            d1,
            HEAD,
            [["T", {"id": 1, "tag": "g", "n": 1}]],
            [["T", {"id": 2, "tag": "g", "n": 2}]],
            [["T", {"id": MIN_ID, "tag": "g", "n": 3}]],
            [["T", {"id": MAX_ID, "tag": "g", "n": 4}]],
            [["T", {"id": HI_ID, "tag": "g", "n": 5}]],
            [["T", {"id": LO_ID, "tag": "g", "n": 6}]],
            # Update MIN_ID and drop-then-absent check on another extreme id
            [["T", {"id": MIN_ID, "tag": "g", "n": 30}]],
        )
        s = Server([b_main])
        Path(s.dir).rmdir()
        s.dir = d1
        s.start()
        try:
            want = [str(x) for x in [MIN_ID, LO_ID, 1, 2, HI_ID, MAX_ID]]
            got_ids = s.get("/ids").json()
            c(got_ids == want, "table iteration orders INT64_MIN..INT64_MAX ascending", got_ids)

            got_g = s.get("/by/g").json()
            c(got_g == want, "indexed all(tag=g) returns ids in ascending order", got_g)

            first_g = s.get("/first/g").text
            c(first_g == str(MIN_ID), "indexed find(tag=g) returns INT64_MIN first", first_g)

            # Retag MIN_ID and MAX_ID (tests index move: unlink + link with extreme ids)
            c(s.post(f"/retag?id={MIN_ID}&tag=h").status == 200, "retag INT64_MIN succeeds")
            c(s.post(f"/retag?id={MAX_ID}&tag=h").status == 200, "retag INT64_MAX succeeds")
            c(s.post(f"/retag?id={LO_ID}&tag=h").status == 200, "retag LO_ID succeeds")
            c(s.post(f"/retag?id={HI_ID}&tag=h").status == 200, "retag HI_ID succeeds")

            got_g2 = s.get("/by/g").json()
            got_h2 = s.get("/by/h").json()
            c(got_g2 == ["1", "2"], "index removes retagged extreme ids from old bucket", got_g2)
            c(got_h2 == [str(MIN_ID), str(LO_ID), str(HI_ID), str(MAX_ID)], "index inserts retagged extreme ids in ascending order", got_h2)

            # Failed route rollback with extreme id (tests undo unlink + link)
            c(s.post(f"/retag?id={MIN_ID}&tag=g&fail_after=true").status == 418, "failing retag returns 418")
            c(s.get("/by/g").json() == ["1", "2"], "rollback restores old bucket", s.get("/by/g").json())
            c(s.get("/by/h").json() == [str(MIN_ID), str(LO_ID), str(HI_ID), str(MAX_ID)], "rollback restores extreme bucket", s.get("/by/h").json())

            # Delete MIN_ID and MAX_ID (tests take -> position + unlink)
            c(s.delete(f"/row?id={MIN_ID}").status == 200, "delete INT64_MIN succeeds")
            c(s.delete(f"/row?id={MAX_ID}").status == 200, "delete INT64_MAX succeeds")
            c(s.get("/ids").json() == [str(LO_ID), "1", "2", str(HI_ID)], "deleted extreme ids are gone from table rows", s.get("/ids").json())
            c(s.get("/by/h").json() == [str(LO_ID), str(HI_ID)], "deleted extreme ids are gone from index", s.get("/by/h").json())

            # Restart verifies persisted deletions and order
            s.restart()
            c(s.get("/ids").json() == [str(LO_ID), "1", "2", str(HI_ID)], "order and deletions survive restart", s.get("/ids").json())
        finally:
            s.stop(); s.log.close(); os.unlink(s.log.name)

        # 2. Schema-change + migrate path with INT64_MIN and INT64_MAX
        d2 = tempfile.mkdtemp(dir=tmp)
        write_data(
            d2,
            HEAD,
            [["T", {"id": 2, "tag": "g", "n": 2}]],
            [["T", {"id": MAX_ID, "tag": "g", "n": 4}]],
            [["T", {"id": MIN_ID, "tag": "g", "n": 3}]],
            [["T", {"id": 1, "tag": "g", "n": 1}]],
        )
        s2 = Server([b_mig])
        Path(s2.dir).rmdir()
        s2.dir = d2
        s2.start()
        try:
            got_m = s2.get("/rows").json()
            want_m = [[str(MIN_ID), 0], ["1", 1], ["2", 2], [str(MAX_ID), 3]]
            c(got_m == want_m, "migrate visits INT64_MIN..INT64_MAX in ascending order", got_m)
        finally:
            s2.stop(); s2.log.close(); os.unlink(s2.log.name)

    c.done()


main()
