"""Rules in a set, in a tuple and in a part of an enum. Older versions never checked them, so a data file may hold rows that
break one: the service starts, changes nothing in the file, and such a row can still be changed. New rows, and all that
comes from outside, are checked; changes of rows too, once the file holds no such row any more.

    python3 tests/web/test_old_rules.py path/to/zepto [--release]

The wrong rows are written by the same service without its rules: the file does not say which rules a program has."""
import json, os, re, subprocess, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import hunt_lib
from hunt_lib import Checks, Server

RULES = '''type Role = str("admin" | "member")
type Small = int(1..3)
'''
SERVICE = '''
enum Kind { Plain, Level(n: Small), Pair(Small, str), Roles(of: {Role}), Both(l: Kind, r: Kind), Held(b: Box) }
struct Box {
    roles: {Role}
    at: (Small, str) = (0, "")
    fn half(self) {
        self.at = (self.at[0], "half")
        fail("stop")
    }
}
struct Shelf { boxes: [Box] = [], kind: Kind = Plain }

table User {
    name: str(1..20)
    roles: {Role} = {}
    at: (Small, str) = (1, "")
    kind: Kind = Plain
    boxes: [Box] = []
    shelf: Shelf? = none
    seen: int = 0 NEW
}

struct NewUser { name: str, roles: {Role} = {}, at: (Small, str) = (1, ""), kind: Kind = Plain, boxes: [Box] = [], shelf: Shelf? = none }

route GET "/health" () -> str { return "ok" }
route GET "/users" () -> [User] { return User.all() }
route POST "/users" (body: NewUser) -> 201 int {
    return User.add(name=body.name, roles=body.roles, at=body.at, kind=body.kind, boxes=body.boxes, shelf=body.shelf).id
}
route POST "/read" (body: Box) -> int { return body.at[0] }
struct Late { n: int = bump(), roles: {Role} }
fn bump() -> int {  # a default value that changes a row, is refused and goes on
    let u = User.all()[0]
    try { u.name = "x" * 21 } catch e { return 7 }
    return 8
}
route POST "/late" (body: Late) -> int { return body.n }
route POST "/seen/{id}" (id: int) -> int {
    let u = User.get(id)!
    u.seen += 1
    u.boxes.reverse()
    return u.seen
}
route POST "/half/{id}" (id: int) -> str {  # a change that stops half way
    let u = User.get(id)!
    let said = ""
    try { u.boxes[0].half() } catch e { said = e }
    return f"{said}: {u.boxes[0].at[1]}"
}
route POST "/name/{id}" (id: int, req: Request) -> str {  # straight from JSON into a column: the check of the row answers
    if id == 0 { return User.add(name=parse_json(req.text())).name }
    let u = User.get(id)!
    u.name = parse_json(req.text())
    return u.name
}
route POST "/set/{id}" (id: int, req: Request) { User.get(id)!.roles = parse_json(req.text()) }
route POST "/named" (req: Request) -> int { return User.count(name=parse_json(req.text())) }
fn made(what: str) -> User {  # by the program itself, not from outside
    if what == "roles" { return User.add(name="x", roles={"admin", "boss"}) }
    if what == "at" { return User.add(name="x", at=(9, "")) }
    if what == "kind" { return User.add(name="x", kind=Both(Plain, Level(9))) }
    if what == "boxes" { return User.add(name="x", boxes=[Box({"admin"}, (1, "")), Box({"boss"}, (1, ""))]) }
    if what == "shelf" { return User.add(name="x", shelf=Shelf(kind=Held(Box({"admin"}, (9, ""))))) }
    return User.add(name="x")
}
route POST "/made/{what}" (what: str) -> int { return made(what).id }
route POST "/change/{id}/{what}" (id: int, what: str) {
    let u = User.get(id)!
    match what {
        "roles" => { u.roles = {"boss"} }
        "add" => { u.roles.add("boss") }
        "at" => { u.at = (0, "") }
        "kind" => { u.kind = Pair(4, "") }
        "boxes" => { u.boxes.append(Box({"boss"}, (1, ""))) }
        "box" => { u.boxes[0].roles.add("boss") }
        "good" => {
            u.roles = {"admin"}
            u.at = (1, "")
            u.kind = Plain
            u.boxes = [Box({"admin"}, (1, ""))]
            u.shelf = none
        }
        _ => { fail(404, "what?") }
    }
}
MIGRATE
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''
MIGRATE = '''
struct Opts { dark: bool = false, size: int = 3 }
fn made_opts() -> Opts {  # reads JSON and changes rows that break a rule, while the stored rows are read
    for u in User.all() { u.seen = u.seen }
    let first = User.get(2)
    if first != none {
        first.seen = first.seen
        first.boxes.reverse()
    }
    return parse_json("{\\"dark\\": true}")
}
struct Read { roles: {Role} }
migrate "read something wrong and go on" (row: User) {
    try {
        let r: Read = parse_json("{\\"roles\\": [\\"boss\\"]}")
        row.email = "not refused: " + str(r)
    } catch e { row.email = e }
}
struct OldUser { roles: {Role} }
migrate "how many" (row: User, old: OldUser) { row.seen = len(old.roles) }
migrate "one more" { User.add(name="migrated") }
'''

release = ["--release"] if "--release" in sys.argv else []
zepto = os.path.abspath(sys.argv[1])
tmp = Path(hunt_lib._tmp)
check = Checks("test_old_rules")

def build(name, new="", migrate="", rules=RULES, env=None):
    if not rules: rules = "type Role = str\ntype Small = int\n"
    (tmp / f"{name}.zepto").write_text(rules + SERVICE.replace("NEW", new).replace("MIGRATE", migrate))
    r = subprocess.run([zepto, "build", *release, str(tmp / f"{name}.zepto"), "-o", str(tmp / name)], capture_output=True, text=True, env=env)
    if r.returncode: sys.exit(f"{name} does not build: {r.stderr}")
    return [str(tmp / name)]

loose, strict = build("loose", rules=""), build("strict")
RIGHT = {"name": "right", "roles": ["admin"], "at": [2, "a"], "kind": {"Level": {"n": 3}}, "boxes": [{"roles": ["member"], "at": [1, ""]}],
         "shelf": {"boxes": [], "kind": {"Both": {"l": "Plain", "r": {"Pair": [1, "x"]}}}}}
WRONG = {  # name: the changed part, what the answer says
    "set": ({"roles": ["admin", "boss"]}, "roles [1] must be one of: admin, member"),
    "tuple": ({"at": [9, "a"]}, "at [0] must be from 1 to 3"),
    "enum": ({"kind": {"Level": {"n": 9}}}, "kind Level.n must be from 1 to 3"),
    "enum, part without a name": ({"kind": {"Pair": [9, "x"]}}, "kind Pair[0] must be from 1 to 3"),
    "enum, set": ({"kind": {"Roles": {"of": ["boss"]}}}, "kind Roles.of [0] must be one of: admin, member"),
    "enum in an enum": ({"kind": {"Both": {"l": "Plain", "r": {"Level": {"n": 0}}}}}, "kind Both.r Level.n must be from 1 to 3"),
    "struct in an enum": ({"kind": {"Held": {"b": {"roles": ["boss"], "at": [1, ""]}}}}, "kind.Held.b.roles [0] must be one of: admin, member"),
    "list of structs": ({"boxes": [{"roles": ["admin"], "at": [1, ""]}, {"roles": ["admin"], "at": [9, ""]}]}, "boxes[1].at [0] must be from 1 to 3"),
    "struct in a struct": ({"shelf": {"kind": {"Level": {"n": 9}}}}, "shelf.kind Level.n must be from 1 to 3"),
}
text = lambda s: Path(s.dir, "tables.jsonl").read_bytes()
error = lambda r: r.json()["error"] if r.status >= 400 else r.status

# rows that nobody checked
s = Server(loose).start()
check(s.request("POST", "/users", json=RIGHT).status == 201, "a right user, without rules")
for name, (part, _) in WRONG.items(): check(s.request("POST", "/users", json=RIGHT | part).status == 201, f"without rules: {name}")
rows = s.request("GET", "/users").json()
s.stop()
before = text(s)

# the same file with the rules: it starts, everything is there, and nothing in the file has changed
s.cmd = strict
s.start()
check(text(s) == before, "the start changed the file")
check(s.request("GET", "/users").json() == rows, "the rows are not the same", s.request("GET", "/users").text)
for name, (part, message) in WRONG.items():
    r = s.request("POST", "/users", json=RIGHT | part)
    check(r.status == 400 and error(r) == message, f"from outside: {name}", r.text)
check(s.request("POST", "/read", json={"roles": []}).text == "0", "a default that breaks its own rule is taken, as in a list")
r = s.request("POST", "/late", json={"roles": ["boss"]})
check(r.status == 400 and error(r) == WRONG["set"][1].replace("[1]", "[0]"), "after a default value that changes a row", r.text)
check(s.request("POST", "/late", json={"roles": ["admin"]}).text == "7", "a default value that changes a row")
for i in (0, 1):
    r = s.request("POST", f"/name/{i}", data='"' + "x" * 21 + '"')
    check(r.status == 409 and error(r) == "name must have 1 to 20 characters", "JSON straight into a column", r.text)
check(s.request("POST", "/named", data='"' + "x" * 21 + '"').text == "0", "a name that is only looked for")
check(s.request("POST", "/set/2", data='["admin", "boss"]').status == 500, "JSON straight into a column of a wrong row")
last = len(rows)
made = {"roles": "roles [1] must be one of: admin, member", "at": "at [0] must be from 1 to 3", "kind": "kind Both.r Level.n must be from 1 to 3",
        "boxes": "boxes [1] roles [0] must be one of: admin, member", "shelf": "shelf kind Held.b at [0] must be from 1 to 3"}
for what, message in made.items():
    r = s.request("POST", f"/made/{what}")
    check(r.status == 409 and error(r) == message, f"made by the program: {what}", r.text)
for i in range(1, last + 1):
    r = s.request("POST", f"/seen/{i}")
    check(r.status == 200, f"another column of row {i} cannot be changed", r.text)
check(s.request("POST", "/made/fine").status == 200, "a right row, made by the program")
for i in range(1, last + 1): check(s.request("POST", f"/half/{i}").text == "stop: half", f"a change of row {i} that stops half way stays")
s.restart()
check(s.request("GET", "/users").json()[1]["seen"] == 1, "the change of a wrong row is stored")
check(s.request("POST", "/seen/2").text == "2", "and it can be changed again")

# a disk that fails: the rows are read back from the file while the service runs, and the wrong ones are taken there too
hooked = None if release else hunt_lib.hooks()  # --release has its own runtime
if hooked:
    s.stop()
    flag = tmp / "fsync"
    os.environ["ZEPTO_TEST_FSYNC"] = str(flag)
    s.cmd = build("hooked", env=hooked)
    s.start()
    rows = s.request("GET", "/users").json()
    for path in ("/seen/2", "/made/fine"):
        flag.write_text("1")  # only the next one
        check(s.request("POST", path).status == 500, f"a disk that fails: {path}")
        check(s.request("GET", "/users").json() == rows, f"the rows after it: {path}")
    r = s.request("POST", "/users", json=RIGHT | WRONG["set"][0])
    check(r.status == 400 and error(r) == WRONG["set"][1], "after it, what comes from outside is checked", r.text)
    r = s.request("POST", "/made/at")
    check(r.status == 409 and error(r) == made["at"], "after it, a new row is checked", r.text)
    check(s.request("POST", "/seen/2").text == "3", "after it, a wrong row can be changed")
    del os.environ["ZEPTO_TEST_FSYNC"]

# a start that changes the tables, with migrates that check and store something themselves
s.stop()
s.cmd = build("wider", ', email: str = "none", opts: Opts = made_opts()', MIGRATE)
s.start()
got = s.request("GET", "/users").json()
check(len(got) == last + 2 and got[-1]["name"] == "migrated" and got[1]["roles"] == ["admin", "boss"], "the start with migrates", [len(got), got[-1]])
check(all(u["opts"] == {"dark": True, "size": 3} for u in got), "a new column whose default value reads JSON", got[1])
check(got[1]["seen"] == 2, "a migrate that reads the old row", got[1])
check(got[0]["email"] == "JSON: .roles [0] must be one of: admin, member", "parse_json in a migrate checks", got[0]["email"])
s.restart()

# a rule that was always checked still stops the start, and nothing in the file changes
s.stop()
before = text(s)
plain = build("plain", ', email: str(1..30) = "none", opts: Opts = made_opts()', MIGRATE)  # the migrate wrote a longer one
r = subprocess.run([*plain, "0", s.dir], capture_output=True, text=True, timeout=20)
check(r.returncode == 1 and "email must have 1 to 30 characters" in r.stderr and text(s) == before, "a plain rule stops the start", [r.returncode, r.stderr])
s.start()

# when no wrong row is left, changes are checked too
for i in range(1, last + 1): check(s.request("POST", f"/change/{i}/good").status == 204, f"row {i} made right")
s.restart()
CHANGES = {"roles": "roles [0] must be one of: admin, member", "add": "roles [1] must be one of: admin, member", "at": "at [0] must be from 1 to 3",
           "kind": "kind Pair[0] must be from 1 to 3", "boxes": "boxes [1] roles [0] must be one of: admin, member",
           "box": "boxes [0] roles [1] must be one of: admin, member"}
rows = s.request("GET", "/users").json()
for what, message in CHANGES.items():
    r = s.request("POST", f"/change/2/{what}")
    check(r.status == 409 and error(r) == message, f"a change: {what}", r.text)
check(s.request("GET", "/users").json() == rows, "a refused change left something")
s.close()
check.done()
