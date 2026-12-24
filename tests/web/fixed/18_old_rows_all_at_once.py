"""Old data that breaks a rule inside a set and has equal big numbers in a `unique` column, and a migrate that runs at the same start.
Each of the three has a test of its own (test_old_rules, 16, 17); here they meet in one table: the start marks what may stay as it is."""
import json, os, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks
from webtest import Server

zepto = os.path.abspath(sys.argv[1])
PROGRAM = '''
type Role = str("admin" | "member")
table User { v: big unique, roles: {Role}, name: str, size: int }
migrate "size" (row: User) { if len(row.name) > 1 { row.size = len(row.name) } else { row.size = 1 } }
struct Add { v: big, roles: {Role} }
fn user(id: int) -> User { return User.get(id)! }
route GET "/health" () -> str { return "ok" }
route GET "/rows" () -> [User] { return [u for u in User] }
route POST "/add" (body: Add) { User.add(v=body.v, roles=body.roles, name="new", size=0) }
route POST "/name/{id}" (id: int, name: str = body) { user(id).name = name }
route POST "/v/{id}" (id: int, v: big = body) { user(id).v = v }
route POST "/role/{id}" (id: int, role: str = body) { user(id).roles.add(role) }
route POST "/drop/{id}" (id: int, role: str = body) { user(id).roles.remove(role) }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''
B = 2**97
OLD = [["zepto-data", 2, {"file": "0123456789abcdef", "tables": {"User": [["id", "int"], ["v", "big", "unique"], ["roles", "{str}"], ["name", "str"]]}, "types": {}, "migrated": []}]]
OLD += [[["User", {"id": i + 1, "v": v, "roles": [role], "name": name}]] for i, (v, role, name) in enumerate([(B, "admin", "one"), (B, "boss", "two"), (7, "member", "x")])]


def main():
    c = Checks("18_old_rows_all_at_once")
    with tempfile.TemporaryDirectory(prefix="t18-") as work:
        Path(work, "p.zepto").write_text(PROGRAM)
        p = subprocess.run([zepto, "build", "p.zepto", "-o", "p"], cwd=work, capture_output=True, text=True)
        assert p.returncode == 0, p.stderr
        d = tempfile.mkdtemp(dir=work)
        Path(d, "tables.jsonl").write_text("".join(json.dumps(l) + "\n" for l in OLD))

        def start(*steps):
            """One start on the data: sends the steps and checks their status; the rows at the end and what the service said."""
            s = Server([work + "/p"]); Path(s.dir).rmdir(); s.dir = d
            rows = None
            try:
                s.start()
                for name, path, x, status in steps:
                    got = s.post(path, json=x).status
                    c(got == status, name, f"{got}, not {status}")
                rows = [(r["id"], r["v"], sorted(r["roles"]), r["name"], r["size"]) for r in s.get("/rows").json()]
            except Exception as e: c(False, "the service answers", repr(e))
            finally: s.stop()
            said = s.output(); s.log.close(); os.unlink(s.log.name)
            return rows, said

        rows, said = start(
            ("another column of a row with an old pair", "/name/1", {"name": "uno"}, 204),
            ("another column of the row that breaks the rule", "/name/2", {"name": "due"}, 204),
            ("a new row with the value of the pair", "/add", {"v": B, "roles": ["admin"]}, 409),
            ("a row that gets the value of the pair", "/v/3", {"v": B}, 409),
            ("a new row that breaks the rule", "/add", {"v": 8, "roles": ["boss"]}, 400),
            ("a right new row", "/add", {"v": 8, "roles": ["admin"]}, 204),
            ("the pair is taken apart", "/v/2", {"v": 9}, 204),
            ("and does not come back", "/v/2", {"v": B}, 409))
        c(rows == [(1, B, ["admin"], "uno", 3), (2, 9, ["boss"], "due", 3), (3, 7, ["member"], "x", 1), (4, 8, ["admin"], "new", 0)], "the rows after the first start", rows)
        c("rows 1 and 2 of `User` have the same `v`" in said, "it names the pair", said)
        rows, said = start(("the wrong value goes", "/drop/2", {"role": "boss"}, 204))
        c("have the same" not in said, "the second start says nothing about a pair", said)
        c(rows and rows[1] == (2, 9, [], "due", 3), "the rows after the second start", rows)
        rows, said = start(
            ("without a wrong row the rule counts for changes", "/role/1", {"role": "boss"}, 409),
            ("a right value", "/role/1", {"role": "member"}, 204),
            ("unique still counts", "/v/3", {"v": B}, 409))
        c(rows and rows[0] == (1, B, ["admin", "member"], "uno", 3), "the rows after the third start", rows)
    c.done()


main()
