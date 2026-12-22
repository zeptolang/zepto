"""Changes of tables, case by case: the exact messages, files of Zepto 0.1, and a kill at every point.

    python3 tests/web/test_schema_cases.py path/to/zepto [path/to/zepto-0.1]

With a compiler of Zepto 0.1 as the second argument it also checks that a program of 0.1 stops at a
file of 0.2 without changing it, and that 0.2 reads what that compiler's programs wrote.
The kill at a named point needs the runtime of tests/test_runtime.sh (ZEPTO_TEST_RT).
"""
import json, os, random, shutil, signal, subprocess, sys, tempfile, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from hunt_lib import hooks
from webtest import Server

zepto = os.path.abspath(sys.argv[1])
zepto01 = os.path.abspath(sys.argv[2]) if len(sys.argv) > 2 else None
work = tempfile.mkdtemp(prefix="cases-")
END = "The program did not start and the data was not changed.\n"
TAIL = """
route GET "/health" () -> str { return "ok" }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
"""
done = 0

def stop(*what):
    print("FAILED:", *what); shutil.rmtree(work, ignore_errors=True); sys.exit(1)

built = {}
def build(src, compiler=None, env=None):
    """Compiles TAIL + src once, as p.zepto, and returns the binary. The table starts on line 4."""
    key = (src, "for the tests" if env else compiler)
    if key not in built:
        d = os.path.join(work, f"b{len(built)}"); os.mkdir(d)
        Path(d, "p.zepto").write_text(TAIL + src)
        p = subprocess.run([compiler or zepto, "build", "p.zepto", "-o", "p"], capture_output=True, text=True, cwd=d, env=env)
        if p.returncode: stop("does not compile:\n" + src + p.stderr)
        built[key] = os.path.join(d, "p")
    return built[key]

def data(*lines):
    """A new data folder; lines are the lines of a file of Zepto 0.1 (there is no header)."""
    d = tempfile.mkdtemp(prefix="d", dir=work)
    if lines: Path(d, "tables.jsonl").write_text("".join(json.dumps(l) + "\n" for l in lines))
    return d

def folder(d): return {p.name: p.read_bytes() for p in sorted(Path(d).iterdir())}

def refused(src, d, want=None, has=(), compiler=None):
    """The program must not start, must leave every byte alone, and must say exactly `want`."""
    global done
    before = folder(d)
    p = subprocess.run([build(src, compiler), "1", d], capture_output=True, text=True, timeout=60)
    f = os.path.join(d, "tables.jsonl")
    if p.returncode != 1: stop("should have refused to start:", p.returncode, p.stderr, src)
    if folder(d) != before: stop("refused to start, but the data folder changed:", p.stderr)
    if want is not None and p.stderr != want.replace("FILE", f) + END: stop("another message than expected:\n" + p.stderr + "--- expected:\n" + want.replace("FILE", f) + END)
    for h in has:
        if h not in p.stderr: stop(f"the message lacks `{h}`:\n" + p.stderr)
    done += 1
    return p.stderr

def serves(src, d, want, compiler=None, says=None, silent=None):
    """The program starts; want maps paths to the JSON they must answer. Returns the stopped server's folder content."""
    global done
    s = Server([build(src, compiler)]); shutil.rmtree(s.dir); s.dir = d
    try:
        s.start()
        for path, value in want.items():
            if isinstance(value, tuple):
                a = s.post(path, json=value[0])
                if a.status >= 300 or a.json() != value[1]: stop("POST", path, "answered", a.status, a.text, "instead of", value[1])
            elif (got := s.get(path)).status != 200 or got.json() != value: stop(path, "answered", got.status, got.text, "\ninstead of", json.dumps(value), "\n" + src)
    except Exception as e: stop("did not serve:", e, "\n" + src)
    finally: s.stop(); said = s.output(); s.log.close(); os.unlink(s.log.name)
    if says and says not in said: stop(f"the service did not say `{says}`:", said)
    if silent and silent in said: stop(f"the service said `{silent}`:", said)
    done += 1
    return folder(d)

def header(d): return json.loads(Path(d, "tables.jsonl").read_text().split("\n")[0])

ROWS = 'route GET "/tasks" () -> [Task] { return [t for t in Task] }\n'

# --- the message, to the letter ---
d = data([["Task", {"id": 1, "title": "a", "notes": "x"}]], [["Task", {"id": 2, "title": "b", "notes": "y"}]])
v1 = "table Task {\n    title: str\n    notes: str\n}\n" + ROWS
serves(v1, d, {"/tasks": [{"id": 1, "title": "a", "notes": "x"}, {"id": 2, "title": "b", "notes": "y"}]})
h = header(d)
if h[:2] != ["zepto-data", 2] or h[2]["tables"] != {"Task": [["id", "int"], ["title", "str"], ["notes", "str"]]} or h[2]["migrated"] != []: stop("header", h)
v2 = "table Task {\n    title: str\n    details: str\n}\n" + ROWS
refused(v2, d, """FILE: 2 stored rows of `Task` have a column `notes` that the program no longer has.
    if it was renamed, write:        details: str was notes       (p.zepto:6, in table Task)
    if the values may be deleted:    drop Task.notes
""")
after = serves(v2.replace("details: str", "details: str was notes"), d, {"/tasks": [{"id": 1, "title": "a", "details": "x"}, {"id": 2, "title": "b", "details": "y"}]})
if len(after) != 3 or sum(n.startswith("tables.jsonl.before-") for n in after) != 2: stop("the old file was not kept", list(after))
# `was` may stay: the data no longer has what it names
serves(v2.replace("details: str", "details: str was notes"), d, {"/tasks": [{"id": 1, "title": "a", "details": "x"}, {"id": 2, "title": "b", "details": "y"}]})
if folder(d) != after: stop("a start without a change of tables changed the data folder")
# the values may go
refused("table Task {\n    title: str\n}\n" + ROWS, d, """FILE: 2 stored rows of `Task` have a column `details` that the program no longer has.
    if the values are needed, write:
        struct OldTask { details: str }
        migrate "move details" (row: Task, old: OldTask) { ... old.details ... }
    if the values may be deleted:    drop Task.details
""")
serves("table Task {\n    title: str\n}\ndrop Task.details\n" + ROWS, d, {"/tasks": [{"id": 1, "title": "a"}, {"id": 2, "title": "b"}]})

# --- a new column, another type, the migrate that has run ---
d = data([["Task", {"id": 1, "title": "a", "minutes": 1.5}]], [["Task", {"id": 3, "title": "c", "minutes": 2}]], [["Task", {"id": 2, "title": "b", "minutes": 0}]], [["Task", 2]])
v1 = "table Task {\n    title: str\n    minutes: float\n}\n" + ROWS
serves(v1, d, {"/tasks": [{"id": 1, "title": "a", "minutes": 1.5}, {"id": 3, "title": "c", "minutes": 2.0}]})
refused("table Task {\n    title: str\n    minutes: float\n    rank: int\n    kind: Kind\n}\nenum Kind { A, B }\n" + ROWS, d, """FILE: 2 stored rows of `Task` have no value for the new column `rank` (p.zepto:7).
    give it a default:               rank: int = 0
    or compute it for every row:     migrate "fill rank" (row: Task) { row.rank = ... }
FILE: 2 stored rows of `Task` have no value for the new column `kind` (p.zepto:8).
    give it a default:               kind: Kind?       (or a default of your choice)
    or compute it for every row:     migrate "fill kind" (row: Task) { row.kind = ... }
""")
refused("table Task {\n    title: str\n    minutes: int\n}\n" + ROWS, d, """FILE: 2 stored rows of `Task` have `minutes` as float, but the program declares it as int (p.zepto:6).
    to convert the values, write:
        struct OldTask { minutes: float }
        migrate "convert minutes" (row: Task, old: OldTask) { row.minutes = ... }
""")
v2 = "table Task {\n    title: str\n    seconds: int\n}\nstruct OldTask { minutes: float }\n"
m2 = "migrate \"seconds\" (row: Task, old: OldTask) {\n    row.seconds = round(old.minutes * 60)\n}\n"
refused(v2 + "migrate \"seconds\" (row: Task, old: OldTask) {\n    print(old.minutes)\n}\n" + ROWS, d, """FILE: 2 stored rows of `Task` have no value for the new column `seconds` (p.zepto:6).
    give it a default:               seconds: int = 0
    or compute it for every row:     migrate "fill seconds" (row: Task) { row.seconds = ... }
    no migrate that runs now assigns the whole column (`row.seconds = ...`): "seconds" (p.zepto:9)
""")
refused(v2.replace("minutes: float }", "minutes: str, more: int }") + m2.replace("old.minutes * 60", "len(old.minutes) + old.more") + ROWS, d, """FILE: the migrate "seconds" (p.zepto:9) reads the stored rows of `Task` as `OldTask`, but `minutes` is stored as float, not as str.
    stored columns: id: int, title: str, minutes: float
    give `OldTask.minutes` the stored type
FILE: the migrate "seconds" (p.zepto:9) reads the stored rows of `Task` as `OldTask`, but `OldTask.more` is not a stored column of `Task`.
    stored columns: id: int, title: str, minutes: float
    remove `more` from `OldTask`: a migrate reads what is stored now
""")
refused(v2 + m2.replace("round(old.minutes * 60)", 'if row.id == 3 { fail("no seconds for c") } else { 1 }') + ROWS, d,
        "FILE: the migrate \"seconds\" (p.zepto:9) is new for this data and runs now, for the 2 stored rows of `Task`\nFILE: the migrate \"seconds\" (p.zepto:9) failed for row 3 of `Task`: no seconds for c\n    at p.zepto:10\n")   # the line where it failed is new
serves(v2 + m2 + ROWS, d, {"/tasks": [{"id": 1, "title": "a", "seconds": 90}, {"id": 3, "title": "c", "seconds": 120}]})
if len(header(d)[2]["migrated"]) != 1: stop("the migrate was not recorded", header(d))
# it has run: it stays, it does nothing, and it cannot answer a new question
v3 = v2.replace("seconds: int\n", "seconds: int\n    done: bool\n")
refused(v3 + m2 + ROWS, d, """FILE: 2 stored rows of `Task` have no value for the new column `done` (p.zepto:7).
    give it a default:               done: bool = false
    or compute it for every row:     migrate "fill done" (row: Task) { row.done = ... }
    the migrate "seconds" (p.zepto:10) has run on this data and will not run again: write a new one, with another name
""")
serves(v3 + m2 + m2.replace("row.seconds = round(old.minutes * 60)", "row.done = row.seconds > 100").replace(", old: OldTask", "").replace("seconds", "done", 1) + ROWS, d,
       {"/tasks": [{"id": 1, "title": "a", "seconds": 90, "done": False}, {"id": 3, "title": "c", "seconds": 120, "done": True}]})
if len(header(d)[2]["migrated"]) != 2: stop("the second migrate was not recorded", header(d))

# a migrate that has run is known by its name: changing its code does not run it again, and the service says so
changed = v3 + m2.replace("* 60", "* 6000") + m2.replace("row.seconds = round(old.minutes * 60)", "row.done = row.seconds > 0").replace(", old: OldTask", "").replace("seconds", "done", 1) + ROWS
after = serves(changed, d, {"/tasks": [{"id": 1, "title": "a", "seconds": 90, "done": False}, {"id": 3, "title": "c", "seconds": 120, "done": True}]},
               says='the migrate "seconds" (p.zepto:10) has changed since it ran on this data and will not run again; give it a new name to run it')
if len(header(d)[2]["migrated"]) != 2 or folder(d) != after: stop("a changed migrate changed the data", header(d))
serves(v3 + ROWS, d, {"/tasks": [{"id": 1, "title": "a", "seconds": 90, "done": False}, {"id": 3, "title": "c", "seconds": 120, "done": True}]}, silent="migrate")   # and they may be deleted

# --- several migrates on one table (bug 04 of the tracker: a merged migrate must not read what is no longer stored) ---
rows0 = [[["Task", {"id": i, "title": f"t{i}", "assignee_id": (i if i % 5 else None), "estimate_hours": (i % 4 or None)}]] for i in range(1, 21)]
before5 = "table Task {\n    title: str\n    assignee_id: int?\n    estimate_hours: int?\n}\n" + ROWS
t5a = "table Task {\n    title: str\n    assignee_ids: [int]\n    estimate_hours: int?\n}\n"
t5b = "table Task {\n    title: str\n    assignee_ids: [int]\n    estimate_minutes: int?\n}\n"
m5a = 'struct OldTaskAssignee { assignee_id: int? }\nmigrate "one assignee to many" (row: Task, old: OldTaskAssignee) {\n    row.assignee_ids = if old.assignee_id != none { [old.assignee_id] } else { [] }\n}\n'
m5b = 'struct OldTaskEstimate { estimate_hours: int? }\nmigrate "hours to minutes" (row: Task, old: OldTaskEstimate) {\n    row.estimate_minutes = if old.estimate_hours != none { old.estimate_hours * 60 } else { none }\n}\n'
merged = ('struct OldTask5 { assignee_id: int?, estimate_hours: int? }\nmigrate "five" (row: Task, old: OldTask5) {\n    row.assignee_ids = if old.assignee_id != none { [old.assignee_id] } else { [] }\n'
          '    row.estimate_minutes = if old.estimate_hours != none { old.estimate_hours * 60 } else { none }\n}\n')
want5a = [{"id": i, "title": f"t{i}", "assignee_ids": [i] if i % 5 else [], "estimate_hours": (i % 4 or None)} for i in range(1, 21)]
want5b = [{"id": i, "title": f"t{i}", "assignee_ids": [i] if i % 5 else [], "estimate_minutes": (i % 4 * 60 or None)} for i in range(1, 21)]
d = data(*rows0)
serves(before5, d, {})
serves(t5a + m5a + ROWS, d, {"/tasks": want5a})
refused(t5b + merged + ROWS, d, """FILE: the migrate "five" (p.zepto:10) reads the stored rows of `Task` as `OldTask5`, but `OldTask5.assignee_id` is not a stored column of `Task`.
    stored columns: id: int, title: str, assignee_ids: [int], estimate_hours: int?
    remove `assignee_id` from `OldTask5`: a migrate reads what is stored now
""")
# bug 08: the conversion is put into the migrate that has run, under its name, and the column is carried with `was`:
# the edited migrate will not run, so the hours would stay hours under the name of minutes
before = folder(d)
t08 = t5b.replace("estimate_minutes: int?", "estimate_minutes: int? was estimate_hours")
m08 = ('struct OldTask5 { assignee_id: int?, estimate_hours: int? }\nmigrate "one assignee to many" (row: Task, old: OldTask5) {\n    row.assignee_ids = if old.assignee_id != none { [old.assignee_id] } else { [] }\n'
       '    row.estimate_minutes = if old.estimate_hours != none { old.estimate_hours * 60 } else { none }\n}\n')
refused(t08 + m08 + ROWS, d, """FILE: the migrate "one assignee to many" (p.zepto:10) has already run on this data, but its code has changed, and table `Task` is changing now (estimate_hours -> estimate_minutes).
    if the new code must run for this change:    give the migrate a new name
    if it was only edited to keep it compiling:  undo the edit, or delete it (it has run on this data)
""")
if folder(d) != before: stop("bug 08: the data folder changed")
# an edited migrate that only reads the table that changes cannot be meant for the change
other = 'table Log { text: str }\nmigrate "log" (row: Log) {\n    row.text = row.text.strip()\n}\n'
serves(t5a + m5a + other + ROWS, d, {"/tasks": want5a})
d2 = data(*rows0); serves(before5, d2, {}); serves(t5a + m5a + other + ROWS, d2, {"/tasks": want5a})
serves(t08 + m5a + other.replace("row.text.strip()", "f\"{row.text} {len(Task)}\"") + ROWS, d2, {}, says='the migrate "log" (p.zepto:14) has changed since it ran')
serves(t5b + m5a + m5b + other + ROWS, d, {"/tasks": want5b})          # the first one stays as history and does nothing
# data that is two changes behind: one build runs both, in the order of the source
d = data(*rows0)
serves(before5, d, {})
serves(t5b + m5a + m5b + ROWS, d, {"/tasks": want5b})
if [m[0] for m in header(d)[2]["migrated"]] != ["one assignee to many", "hours to minutes"]: stop("the migrates were not recorded by name, in order", header(d))
serves(t5b + ROWS, d, {"/tasks": want5b})

# --- a migrate without a row runs one time and sees all tables ---

USERS = "table User { login: str unique, n: int = 0 }\n" + ROWS.replace("Task", "User")
def users(src, d, want, **k): return serves(src, d, {"/tasks": want}, **k)
LOWER = """migrate "lower-case logins" {
    let all = {u.login.lower() for u in User}
    let given: {str} = set()
    for u in User {
        let login = u.login.lower()
        if login in given {
            let k = 2
            while f"{login}_{k}" in all or f"{login}_{k}" in given { k += 1 }
            login = f"{login}_{k}"
        }
        given.add(login)
        u.login = login
    }
}
"""
names = lambda *xs: data(*[[["User", {"id": i + 1, "login": x}]] for i, x in enumerate(xs)])
d = names("Kim", "kim", "KIM", "kim_2")
want = [{"id": 1, "login": "kim", "n": 0}, {"id": 2, "login": "kim_3", "n": 0}, {"id": 3, "login": "kim_4", "n": 0}, {"id": 4, "login": "kim_2", "n": 0}]
users(USERS + LOWER, d, want, says='the migrate "lower-case logins" (p.zepto:')
users(USERS + LOWER, d, want, silent="migrate")                                  # it does not run again
users(USERS + LOWER, data(), [], silent="migrate")                               # nor on a new folder,
users(USERS + LOWER + 'migrate "no" { User.add(login="x") }\n', data(), [])       # where nothing is stored
refused(USERS + 'migrate "same" { for u in User { u.login = "x" } }\n', names("a", "b"), has=['the migrate "same"', "leaves rows 1 and 2 of `User` with the same `login`"])
refused(USERS + 'migrate "bad" {\n    let x = [1]\n    print(x[User.get(1)!.id + 5])\n}\n', names("a"), has=['the migrate "bad"', "failed: index out of range", "p.zepto:"])
# it fills a new column, in this table and in another one, through a function
NEW = USERS.replace("n: int = 0", "n: int")
refused(NEW, names("a", "b"), has=["no value for the new column `n`"])
users(NEW + 'migrate "count" { for i, u in enumerate(User) { u.n = i * 10 } }\n', names("a", "b"), [{"id": 1, "login": "a", "n": 0}, {"id": 2, "login": "b", "n": 10}])
refused(NEW + 'migrate "other" { for u in User { u.login += "!" } }\n', names("a", "b"), has=["no value for the new column `n`", 'assigns the whole column (`row.n = ...`): "other"'])
# the rows of one table become rows of another one
MOVE = USERS + "table Old { who: str }\nfn take(o: Old) { User.add(login=o.who, n=7) }\nmigrate \"move\" {\n    for o in Old {\n        take(o)\n        o.delete()\n    }\n}\n"
d = data([["User", {"id": 1, "login": "a"}]], [["Old", {"id": 5, "who": "b"}]])
users(MOVE, d, [{"id": 1, "login": "a", "n": 0}, {"id": 2, "login": "b", "n": 7}])
users(USERS, d, [{"id": 1, "login": "a", "n": 0}, {"id": 2, "login": "b", "n": 7}])     # Old has no rows left: it may go

# --- rules of columns and unique(a, b) hold for the stored rows too ---

AB = "table T { a: int, b: int }\n" + ROWS.replace("Task", "T")
ab = lambda *xs: data(*[[["T", {"id": i + 1, "a": a, "b": b}]] for i, (a, b) in enumerate(xs)])
refused(AB.replace("a: int", "a: int(0..)"), ab((1, 1), (-4, 3)), "FILE: row 2 of `T` breaks a rule of the table (p.zepto:4): a must be at least 0.\n"
        "    change the rule, or the rows, for example:    migrate \"fit the rule\" (row: T) { ... }\n")
BOTH = AB.replace("a: int, b: int", "a: int(0..), b: int, unique(a, b)")
refused(AB.replace("b: int", "b: int, unique(a, b)"), ab((1, 1), (1, 2), (2, 2), (1, 2)), "FILE: rows 2 and 4 of `T` have the same `a, b` (1, 2), and the table says `unique(a, b)` (p.zepto:4).\n"
        "    change or delete one of them, for example:    migrate \"one a, b\" (row: T) { if row.id == 4 { row.delete() } }\n")
refused(BOTH + 'migrate "bad" { for t in T { t.b = 1 } }\n', ab((1, 1), (1, 2)), has=["leaves rows 1 and 2 of `T` with the same `a, b` (1, 1), and the table says `unique(a, b)`"])
serves(BOTH + 'migrate "clean" {\n    for t in T {\n        if t.a < 0 { t.a = 0 }\n        if T.find(a=t.a, b=t.b)!.id != t.id { t.delete() }\n    }\n}\n', ab((1, 1), (-4, 3), (1, 1), (0, 3)),
       {"/tasks": [{"id": 1, "a": 1, "b": 1}, {"id": 2, "a": 0, "b": 3}]})

# --- a migrate that has run and was edited only to keep it compiling ---

V1 = "table User { login: str unique, area: int, n: int }\n" + ROWS.replace("Task", "User")
RAN = V1 + 'migrate "kinds" (row: User) { row.n = if row.area >= 100 { 1 } else { 2 } }\n'
def ran():
    d = data([["User", {"id": 1, "login": "a", "area": 150}]])
    users(RAN, d, [{"id": 1, "login": "a", "area": 150, "n": 1}]); return d
V2 = V1.replace("area: int", "size: float was area")
users(V2 + 'migrate "kinds" (row: User) { row.n = if row.size >= 100.0 { 1 } else { 2 } }\n', ran(), [{"id": 1, "login": "a", "size": 150.0, "n": 1}], says="has changed since it ran")
users(V2 + 'struct Was { area: int }\nmigrate "kinds" (row: User, old: Was) { row.n = if old.area >= 100 { 1 } else { 2 } }\n', ran(), [{"id": 1, "login": "a", "size": 150.0, "n": 1}], says="has changed since it ran")
for edit in ('migrate "kinds" (row: User) { row.size = row.size * 60.0 }',                        # the change that is needed now would be lost
             'fn wide(u: User) { u.size *= 60.0 }\nmigrate "kinds" (row: User) { wide(row) }',               # also in a function
             'migrate "kinds" { for u in User { u.size *= 60.0 } }',
             'migrate "kinds" (row: User) {\n    row.n = 1\n    if row.size > 1.0 { row.delete() }\n}',
             'table Area { user_id: int }\nmigrate "kinds" (row: User) { Area.add(user_id=row.id) }'):     # rows for a table that is new
    refused(V2 + edit + "\n", ran(), has=['the migrate "kinds"', "has already run on this data, but its code has changed"])
users(V2 + 'migrate "kinds" { for u in User { u.n = 1 } }\n', ran(), [{"id": 1, "login": "a", "size": 150.0, "n": 1}], says="has changed since it ran")
# a new migrate sees to the change, the old one was adapted to the new columns (what Haiku wrote three times)
V3 = V1.replace("area: int", "size: float")
NEW = 'struct Was { area: int }\nmigrate "size" (row: User, old: Was) { row.size = float(old.area) / 2.0 }\n'
users(V3 + 'migrate "kinds" (row: User) { row.n = if row.size >= 100.0 { 1 } else { 2 }\n    row.size = 0.0 }\n' + NEW, ran(), [{"id": 1, "login": "a", "size": 75.0, "n": 1}], says="has changed since it ran")
users(V3 + 'table Area { user_id: int }\nmigrate "kinds" (row: User) { Area.add(user_id=row.id) }\n' + NEW.replace("{ row.size", "{\n    Area.add(user_id=7)\n    row.size"), ran(), [{"id": 1, "login": "a", "size": 75.0, "n": 1}], says="has changed since it ran")

# --- a column is renamed and its name goes to a new one ---

def one(n="n: int", v=5): return data([["User", {"id": 1, "login": "a", "area": 1, "n": v}]])
NN = V1.replace("n: int", 'old_n: int? was n, n: str = "new"')
d = one()
for _ in range(2): users(NN, d, [{"id": 1, "login": "a", "area": 1, "old_n": 5, "n": "new"}])               # the second start moves nothing
users(V1.replace("n: int", 'n: int = 9, old_n: int was n'), one(), [{"id": 1, "login": "a", "area": 1, "n": 9, "old_n": 5}])    # the same type, and before the other
users(V1.replace("n: int", "old_n: int was n, n: int") + 'migrate "n" (row: User) { row.n = row.old_n * 2 }\n', one(), [{"id": 1, "login": "a", "area": 1, "old_n": 5, "n": 10}])
refused(V1.replace("n: int", "old_n: int was n, n: int"), one(), has=["no value for the new column `n`", "n: int = 0"])
refused(V1.replace("n: int", 'old_n: str was n, n: str = "new"'), one(), has=["`n`", "as int"])

# --- unique in a migrate counts for the rows as it leaves them (bug 06), and an older build that lacks a rule says so (bug 07) ---
d = data([["Profile", {"id": 5, "email": "omar@example.org", "bio": "a"}]], [["Profile", {"id": 11, "email": "omar@example.org", "bio": ""}]], [["Profile", {"id": 12, "email": "x@example.org", "bio": ""}]],
         [["Profile", {"id": 14, "email": "", "bio": ""}]], [["Profile", {"id": 15, "email": "", "bio": ""}]])
prof = 'route GET "/tasks" () -> [Profile] { return [p for p in Profile] }\n'
serves("table Profile {\n    email: str\n    bio: str\n}\n" + prof, d, {})
uniq = "table Profile {\n    email: str unique\n    bio: str\n}\n"
fix = ('migrate "one email each" (row: Profile) {\n    let first = Profile.find(email=row.email)\n    if first != none and first.id != row.id {\n'
       '        row.bio = (row.bio + f" (shared email: {row.email})").strip()\n        row.email = f"user{row.id}@example.org"\n    }\n}\n')
refused(uniq + prof, d, """FILE: rows 5 and 11 of `Profile` have the same `email` ("omar@example.org"), and the column is `unique` (p.zepto:4).
    and rows 14 and 15: `email` ("")
    change or delete one of them, for example:    migrate "one email" (row: Profile) { if row.id == 11 { row.delete() } }
""")
refused(uniq + 'migrate "swap" (row: Profile) {\n    row.bio = "seen"\n}\n' + prof, d,
        'FILE: the migrate "swap" (p.zepto:8) is new for this data and runs now, for the 5 stored rows of `Profile`\nFILE: the migrate "swap" (p.zepto:8) leaves rows 5 and 11 of `Profile` with the same `email` ("omar@example.org"), and the column is `unique`.\n')
p13 = [{"id": 5, "email": "omar@example.org", "bio": "a"}, {"id": 11, "email": "user11@example.org", "bio": "(shared email: omar@example.org)"}, {"id": 12, "email": "x@example.org", "bio": ""},
       {"id": 14, "email": "", "bio": ""}, {"id": 15, "email": "user15@example.org", "bio": "(shared email: )"}]
serves(uniq + fix + prof, d, {"/tasks": p13})
olds = sum(n.startswith("tables.jsonl.before-") for n in folder(d))
after = serves("table Profile {\n    email: str\n    bio: str\n}\n" + prof, d, {"/tasks": p13}, says="`Profile.email` is no longer `unique` (p.zepto:5)")
if sum(n.startswith("tables.jsonl.before-") for n in after) != olds + 1: stop("the file with the rule was not kept")

# --- tables: renamed, removed, without rows; ids are never used again ---
ADD = 'route POST "/tasks" (title: str = body) -> Task { return Task.add(title=title) }\n'
d = data([["Todo", {"id": 1, "title": "a"}], ["Todo", {"id": 2, "title": "b"}], ["Log", {"id": 1, "text": "x"}]], [["Todo", 2], ["Empty", {"id": 1}], ["Empty", 1]])
todo = "table Todo {\n    title: str\n}\ntable Log { text: str }\ntable Empty { n: int }\n"
serves(todo + 'route GET "/tasks" () -> [Todo] { return [t for t in Todo] }\n', d, {"/tasks": [{"id": 1, "title": "a"}]})
task = "table Task {\n    title: str\n}\n"
refused(task + ROWS, d, """FILE: there is 1 stored row of `Todo`, a table that the program no longer has.
    if it was renamed, write:        table NEW_NAME was Todo { ... }
    if the rows may be deleted:      drop Todo
FILE: there is 1 stored row of `Log`, a table that the program no longer has.
    if it was renamed, write:        table NEW_NAME was Log { ... }
    if the rows may be deleted:      drop Log
""")
refused(task + "drop Log\n" + ROWS, d, """FILE: there is 1 stored row of `Todo`, a table that the program no longer has.
    if it was renamed, write:        table Task was Todo { ... }       (p.zepto:4)
    if the rows may be deleted:      drop Todo
""")
task = task.replace("Task {", "Task was Todo {") + "drop Log\n"
serves(task + ROWS + ADD, d, {"/tasks": [{"id": 1, "title": "a"}], "/tasks?": ({"title": "c"}, {"id": 3, "title": "c"})})   # id 2 was deleted before the change
if set(header(d)[2]["tables"]) != {"Task"}: stop("tables that are gone are still in the file", header(d))
# a table without stored rows may change freely
d = data([["Task", {"id": 1, "title": "a"}]], [["Task", 1]])
serves("table Task {\n    title: str\n}\n" + ROWS, d, {"/tasks": []})
serves("table Task {\n    name: int\n    more: [str]\n}\n" + ROWS + 'route POST "/tasks" (name: int = body) -> Task { return Task.add(name=name, more=[]) }\n', d,
       {"/tasks": [], "/tasks?": ({"name": 5}, {"id": 2, "name": 5, "more": []})})
# on new data a migrate has nothing to do and is recorded as run
d = data()
never = "table Task {\n    title: str\n}\nmigrate \"never\" (row: Task) {\n    fail(\"must not run\")\n}\n" + ROWS + ADD
serves(never, d, {"/tasks": [], "/tasks?": ({"title": "a"}, {"id": 1, "title": "a"})})
serves(never, d, {"/tasks": [{"id": 1, "title": "a"}]})

# --- a column becomes unique while rows share a value ---
d = data([["Item", {"id": 1, "name": "first", "hours": 7}]], [["Item", {"id": 3, "name": "first", "hours": 9}]], [["Item", {"id": 4, "name": "other", "hours": 1}]])
items = 'route GET "/tasks" () -> [Item] { return [t for t in Item] }\nroute POST "/tasks" (id: int = body) -> Item {\n    let it = Item.get(id)!\n    it.hours += 1\n    return it\n}\n'
serves("table Item {\n    name: str\n    hours: int\n}\n" + items, d, {"/tasks?": ({"id": 1}, {"id": 1, "name": "first", "hours": 8})})
uniq = "table Item {\n    name: str unique\n    hours: int\n}\n" + items
refused(uniq, d, """FILE: rows 1 and 3 of `Item` have the same `name` ("first"), and the column is `unique` (p.zepto:4).
    change or delete one of them, for example:    migrate "one name" (row: Item) { if row.id == 3 { row.delete() } }
""")
serves(uniq + 'migrate "second" (row: Item) {\n    if row.id == 3 { row.name = "second" }\n}\n', d,
       {"/tasks?": ({"id": 3}, {"id": 3, "name": "second", "hours": 10}), "/tasks": [{"id": 1, "name": "first", "hours": 8}, {"id": 3, "name": "second", "hours": 10}, {"id": 4, "name": "other", "hours": 1}]})

# --- a stored value that does not carry over needs `old` or `drop`: assigning the new column does not say where it goes ---
d = data([["Task", {"id": 1, "tags": "x,y"}]])
serves("table Task {\n    tags: str\n}\n" + ROWS, d, {})
refused('table Task {\n    tags: [str]\n}\nmigrate "m" (row: Task) {\n    if len(row.tags) == 0 { row.tags = ["untagged"] }\n}\n' + ROWS, d,
        has=["1 stored row of `Task` has `tags` as str, but the program declares it as [str]", "struct OldTask { tags: str }", "no migrate that runs now reads `tags` from the stored row"])
serves('table Task {\n    tags: [str]\n}\nstruct OldTask { tags: str }\nmigrate "split" (row: Task, old: OldTask) {\n    row.tags = old.tags.split(",")\n}\n' + ROWS, d, {"/tasks": [{"id": 1, "tags": ["x", "y"]}]},
       says='the migrate "split" (p.zepto:8) is new for this data and runs now, for the 1 stored row of `Task`')
d = data([["Task", {"id": 1, "assignee": "ann"}]])
serves("table Task {\n    assignee: str\n}\n" + ROWS, d, {})
refused('table Task {\n    assignees: [str] was assignee\n}\nmigrate "m" (row: Task) {\n    if row.id > 5 { row.assignees = [] }\n}\n' + ROWS, d, has=["has `assignee` as str, but the program declares it as [str]", "struct OldTask { assignee: str }"])
d = data([["Task", {"id": 1, "title": "t", "name": "n"}]])
serves("table Task {\n    title: str\n    name: str\n}\n" + ROWS, d, {})
refused('table Task {\n    title: str was name\n}\nmigrate "m" (row: Task) {\n    row.title = row.title.upper()\n}\n' + ROWS, d,
        has=["has both `title` and `name`, so `title: str was name` cannot move one onto the other", "struct OldTask { name: str }", "drop Task.name"])
# a file of Zepto 0.1: a field of a struct that the program does not have is a stored value too
d = data([["Task", {"id": 1, "where": {"city": "Riga", "zip": "LV-1010"}, "all": [{"city": "Oslo", "zip": "1"}]}]])
refused("table Task {\n    where: Addr?\n    all: [Addr]\n}\nstruct Addr { city: str }\n" + ROWS, d,
        has=["has `where` as {str: str}, but the program declares it as Addr? = struct{city: str}", "has `all` as [{str: str}], but the program declares it as [Addr]"])
# an int may become a float only where the number stays the same
d = data([["Task", {"id": 1, "n": 5, "more": [1, 2]}]], [["Task", {"id": 2, "n": 9007199254740993, "more": [3]}]])
big01 = folder(d)
refused("table Task {\n    n: float\n    more: [int]\n}\n" + ROWS, d, has=["row 2 of `Task` holds 9007199254740993 in `n`, which a float cannot hold exactly"])     # a file of 0.1
if folder(d) != big01: stop("the file of 0.1 with the large number changed")
serves("table Task {\n    n: int\n    more: [int]\n}\n" + ROWS, d, {})
refused("table Task {\n    n: float\n    more: [int]\n}\n" + ROWS, d, """FILE: row 2 of `Task` holds 9007199254740993 in `n`, which a float cannot hold exactly; `n` changes from int to float (p.zepto:5).
    keep the type, or convert the values in a migrate that reads the stored column
""")
serves("table Task {\n    n: int\n    more: [float]\n}\n" + ROWS, d, {"/tasks": [{"id": 1, "n": 5, "more": [1.0, 2.0]}, {"id": 2, "n": 9007199254740993, "more": [3.0]}]})

# the same where the int is inside a struct or an enum whose name stays: in a column, a struct in a struct, a list, a map
B = 1152921504606846977                       # 2**60 + 1, which no float is
types = {"W": "struct W { n: int }", "K": "enum K { F(p: int), G }", "WL": "struct WL { n: int }", "Outer": "struct Outer { inner: W2 }", "W2": "struct W2 { m: int }",
         "KM": "enum KM { F(int), G }", "Small": "struct Small { n: int }"}
def deep(**changed): return "table Task {\n    w: W\n    k: K\n    ws: [WL]\n    deep: Outer\n    ks: {str: KM}\n    s: Small\n}\n" + "\n".join({**types, **changed}.values()) + "\n" + ROWS
row1 = {"id": 1, "w": {"n": 1}, "k": "G", "ws": [{"n": 2}], "deep": {"inner": {"m": 3}}, "ks": {"a": "G", "b": {"F": [4]}}, "s": {"n": 5}}
row2 = {"id": 2, "w": {"n": B}, "k": {"F": {"p": B}}, "ws": [{"n": 2}, {"n": B}], "deep": {"inner": {"m": B}}, "ks": {"a": "G", "b": {"F": [B]}}, "s": {"n": 6}}
d = data([["Task", row1]], [["Task", row2]])
serves(deep(), d, {"/tasks": [row1, row2]})
before = folder(d)
for col, name, new, where in [("w", "W", "struct W { n: float }", "w.n"), ("k", "K", "enum K { F(p: float), G }", "k.F.p"), ("ws", "WL", "struct WL { n: float }", "ws[1].n"),
                              ("deep", "W2", "struct W2 { m: float }", "deep.inner.m"), ("ks", "KM", "enum KM { F(float), G }", "ks.b.F[0]")]:
    refused(deep(**{name: new}), d, has=[f"row 2 of `Task` holds {B} in `{col}`, which a float cannot hold exactly; `{where}` changes from int to float"])
if folder(d) != before: stop("a refused int -> float inside a named type changed the data")
serves(deep(Small="struct Small { n: float }"), d, {"/tasks": [{**row1, "s": {"n": 5.0}}, {**row2, "s": {"n": 6.0}}]})       # small numbers stay the same numbers

# --- wider types carry over, narrower ones need an answer ---
d = data([["Task", {"id": 1, "n": 5, "where": {"city": "Riga"}, "kind": "Bug", "tags": [1, 2], "opt": 4}]], [["Task", {"id": 2, "n": -1, "where": {"city": "Oslo"}, "kind": {"Feature": {"points": 3}}, "tags": [], "opt": 0}]])
wide = "table Task {\n    n: int\n    where: Addr\n    kind: Kind\n    tags: [int]\n    opt: int\n}\nstruct Addr { city: str }\nenum Kind { Bug, Feature(points: int) }\n"
r1 = {"id": 1, "n": 5, "where": {"city": "Riga"}, "kind": "Bug", "tags": [1, 2], "opt": 4}
r2 = {"id": 2, "n": -1, "where": {"city": "Oslo"}, "kind": {"Feature": {"points": 3}}, "tags": [], "opt": 0}
serves(wide + ROWS, d, {"/tasks": [r1, r2]})
wider = wide.replace("n: int", "n: big").replace("tags: [int]", "tags: [float]").replace("opt: int", "opt: int?").replace("{ city: str }", '{ city: str, zip: str = "?" }').replace("Feature(points: int)", "Feature(points: float), Chore")
serves(wider + ROWS, d, {"/tasks": [{**r1, "where": {"city": "Riga", "zip": "?"}}, {**r2, "where": {"city": "Oslo", "zip": "?"}}]})
refused(wide.replace("where: Addr", "where: Addr2") + "struct Addr2 { town: str }\n" + ROWS, d, has=["have `n` as big, but the program declares it as int", "have `where` as Addr = struct{city: str, zip: str =}, but the program declares it as Addr2 = struct{town: str}",
        "have `kind` as Kind = enum{Bug, Feature(points: float), Chore}, but the program declares it as Kind = enum{Bug, Feature(points: int)}", "have `tags` as [float], but the program declares it as [int]", "have `opt` as int?, but the program declares it as int"])

# --- a file of Zepto 0.1: no header, rows that lack columns, columns that the program does not know ---
d = data([["Task", {"id": 1, "title": "a", "old": 5, "n": 1}]], [["Task", {"id": 2, "title": "b", "old": 6}]], [["Task", {"id": 3, "title": "c", "n": "many"}]], [["Task", 3]])
v = "table Task {\n    title: str\n    n: int\n}\n"
refused(v + ROWS, d, """FILE: 1 of 2 stored rows of `Task` have no value for the column `n` (p.zepto:6).
    give it a default:               n: int = 0
    or compute it for every row:     migrate "fill n" (row: Task) { row.n = ... }
FILE: 2 stored rows of `Task` have a column `old` that the program no longer has.
    if the values are needed, write:
        struct OldTask { old: int }
        migrate "move old" (row: Task, old: OldTask) { ... old.old ... }
    if the values may be deleted:    drop Task.old
""")
after = serves(v.replace("n: int", "n: int = 0") + "drop Task.old\n" + ROWS + ADD.replace("title=title", "title=title, n=7"), d,
               {"/tasks": [{"id": 1, "title": "a", "n": 1}, {"id": 2, "title": "b", "n": 0}], "/tasks?": ({"title": "d"}, {"id": 4, "title": "d", "n": 7})})
if not any(n.startswith("tables.jsonl.before-") for n in after): stop("the file of Zepto 0.1 was not kept")
d = data([["Task", {"id": 1, "title": "a", "n": "many"}]])
refused(v + ROWS, d, has=["1 stored row of `Task` has `n` as str, but the program declares it as int", "struct OldTask { n: str }"])

# --- a damaged line in the middle; a last line that was not written completely ---
d = data([["Task", {"id": 1, "title": "a"}]]); f = Path(d, "tables.jsonl")
serves("table Task {\n    title: str\n}\n" + ROWS, d, {"/tasks": [{"id": 1, "title": "a"}]})
good = f.read_bytes()
f.write_bytes(good + b'[["Task", {"id": 2, "title": "b"}]]\n[["Task", {"id": 3, "tit')
after = serves("table Task {\n    title: str\n}\n" + ROWS, d, {"/tasks": [{"id": 1, "title": "a"}, {"id": 2, "title": "b"}]})
if after["tables.jsonl"] != good + b'[["Task", {"id": 2, "title": "b"}]]\n': stop("the half-written line was not cut off")
f.write_bytes(good + b'[["Task", {"id": 2, "title": "b"}]\n[["Task", {"id": 3, "title": "c"}]]\n')
refused("table Task {\n    title: str\n}\n" + ROWS, d, "FILE: line 4 is damaged: column 35: the line ends too early\n    `zepto repair " + d + "` writes a copy without the lines that cannot be read and says what it left out.\n")
f.write_bytes(good + b'[["Task", {"id": 2, "title": 7}]]\n[["Task", {"id": 3, "title": "c"}]]\n')
refused("table Task {\n    title: str\n}\n" + ROWS, d, has=["line 4 .title should be a string, but it is an int", "correct it or remove it by hand"])

# --- a kill at every point of a change: afterwards the data is the old or the new, never a mix ---
old_src = "table Todo {\n    name: str\n    minutes: float\n    notes: str\n}\n" + 'route GET "/tasks" () -> [Todo] { return [t for t in Todo] }\n'
new_src = ("table Task was Todo {\n    title: str was name\n    seconds: int\n}\ntable Comment { task_id: int, text: str }\nstruct OldTask { minutes: float, notes: str }\n"
           "migrate \"to tasks\" (row: Task, old: OldTask) {\n    row.seconds = round(old.minutes * 60)\n    if old.notes != \"\" { Comment.add(task_id=row.id, text=old.notes) }\n    if row.id % 7 == 0 { row.delete() }\n}\n"
           + ROWS + 'route GET "/comments" () -> [Comment] { return [c for c in Comment] }\n')
n = 400
base = data(*[[["Todo", {"id": i, "name": f"t{i}", "minutes": i / 4, "notes": "n" * (i % 3)}]] for i in range(1, n + 1)])
serves(old_src, base, {})
old_bytes = Path(base, "tables.jsonl").read_bytes()
tasks = [{"id": i, "title": f"t{i}", "seconds": round(i / 4 * 60)} for i in range(1, n + 1) if i % 7]
comments, k = [], 0
for i in range(1, n + 1):
    if i % 3: k += 1; comments.append({"id": k, "task_id": i, "text": "n" * (i % 3)})
new_binary, hooked = build(new_src), hooks()

def killed(point=None, delay=None):
    d = tempfile.mkdtemp(prefix="k", dir=work); shutil.copy(Path(base, "tables.jsonl"), d)
    if point:
        p = subprocess.run([build(new_src, env=hooked), "1", d], capture_output=True, text=True, timeout=60, env={**os.environ, "ZEPTO_TEST_KILL": point})
        if p.returncode != -signal.SIGKILL: stop(f"was not killed at `{point}`:", p.returncode, p.stderr)
    else:
        p = subprocess.Popen([new_binary, "1", d], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        time.sleep(delay); p.kill(); p.wait()
    now = Path(d, "tables.jsonl").read_bytes()
    is_new = now != old_bytes
    if is_new:      # then it is the complete new file
        lines = now.decode().split("\n")
        if lines[-1] != "" or "Task" not in json.loads(lines[0])[2]["tables"] or sum('"Task", {' in l for l in lines) != len(tasks): stop(f"killed at {point or delay}: the file is neither the old nor the new one")
    if point and is_new != (point == "renamed"): stop(f"killed at `{point}`: the file should be", "new" if point == "renamed" else "old")
    after = serves(new_src, d, {"/tasks": tasks, "/comments": comments})
    olds = [x for x in after if x.startswith("tables.jsonl.before-")]
    if len(after) != 2 or len(olds) != 1 or after[olds[0]] != old_bytes: stop(f"killed at {point or delay}: expected the new file and the old one, kept once:", list(after))
    return is_new

points = ["planned", "migrating", "half-written", "written", "kept", "renamed"] if hooked else []
for point in points: killed(point)
r, new = random.Random(1), 0
for i in range(12): new += killed(delay=r.random() * .03)

# --- a program of several files: every message names the file by its path inside the folder ---
def program(files):
    d = tempfile.mkdtemp(prefix="f", dir=work)
    for name, text in files.items():
        Path(d, name).parent.mkdir(parents=True, exist_ok=True); Path(d, name).write_text(text)
    p = subprocess.run([zepto, "build", d, "-o", os.path.join(d, "p")], capture_output=True, text=True)
    if p.returncode: stop("the folder does not compile:", p.stderr)
    return os.path.join(d, "p")
parts = {"main.zepto": TAIL + ROWS, "tasks/models.zepto": "# the tables\n\ntable Task {\n    title: str\n    seconds: int\n    rank: int\n}\n",
         "tasks/old/shapes.zepto": "struct OldTask { minutes: float }\n", "tasks/changes.zepto": "\nmigrate \"seconds\" (row: Task, old: OldTask) {\n    row.seconds = round(old.minutes * 60)\n}\n"}
d = data([["Task", {"id": 1, "title": "a", "minutes": 1.5}]])
serves("table Task {\n    title: str\n    minutes: float\n}\n" + ROWS, d, {"/tasks": [{"id": 1, "title": "a", "minutes": 1.5}]})
built[("folder", None)] = program(parts)
refused("folder", d, """FILE: 1 stored row of `Task` has no value for the new column `rank` (tasks/models.zepto:6).
    give it a default:               rank: int = 0
    or compute it for every row:     migrate "fill rank" (row: Task) { row.rank = ... }
    no migrate that runs now assigns the whole column (`row.rank = ...`): "seconds" (tasks/changes.zepto:2)
""")
built[("folder2", None)] = program({**parts, "tasks/old/shapes.zepto": "struct OldTask { minutes: str }\n", "tasks/changes.zepto": parts["tasks/changes.zepto"].replace("round(old.minutes * 60)", "len(old.minutes)\n    row.rank = 1")})
refused("folder2", d, """FILE: the migrate "seconds" (tasks/changes.zepto:2) reads the stored rows of `Task` as `OldTask`, but `minutes` is stored as float, not as str.
    stored columns: id: int, title: str, minutes: float
    give `OldTask.minutes` the stored type
""")
built[("folder3", None)] = program({**parts, "tasks/changes.zepto": parts["tasks/changes.zepto"].replace("* 60)", "* 60)\n    row.rank = row.id")})
serves("folder3", d, {"/tasks": [{"id": 1, "title": "a", "seconds": 90, "rank": 1}]})

# --- a table keeps text: a str that is not UTF-8 (the bytes of an upload) is refused, not stored as something else ---
blob = 'table Blob {\n    data: str\n}\nroute POST "/blob" (req: Request) -> int { return Blob.add(data=req.body).id }\nroute GET "/tasks" () -> [int] { return [len(b.data) for b in Blob] }\n'
s = Server([build(blob)]).start()
bad, good = s.post("/blob", data=b"\xff\xfe\x00binary" * 100), s.post("/blob", data="text \u00e9")
said = s.output()
if bad.status != 400 or good.status != 200 or s.get("/tasks").json() != [7] or "a table keeps only text, and this str is not UTF-8: save bytes with `write_file`" not in bad.text:
    stop("bytes in a table:", bad.status, good.status, s.get("/tasks").text, said)
s.restart()
if s.get("/tasks").json() != [7]: stop("bytes in a table, after a restart:", s.get("/tasks").text)
s.close(); done += 1

# --- Zepto 0.1 and 0.2 on each other's files ---
if zepto01:
    store = (Path(__file__).resolve().parent / "store.zepto").read_text()
    def store_of(compiler):
        d = os.path.join(work, "store" + str(compiler == zepto)); os.mkdir(d); Path(d, "store.zepto").write_text(store)
        subprocess.run([compiler, "build", "store.zepto", "-o", "store"], cwd=d, check=True)
        return os.path.join(d, "store")
    store01, store02 = store_of(zepto01), store_of(zepto)
    s = Server([store01]).start()
    for i in range(40): s.post("/items", json={"name": f"n{i}", "group": i % 3 or None, "tags": ["x"] * (i % 3)})
    for i in range(1, 40, 4): s.delete(f"/items/{i}")
    for i in range(2, 40, 5): s.post(f"/items/{i}/tags", json={"tag": "y"}); s.post(f"/inc/{i}")
    items, events = s.get("/items").json(), s.get("/events").json()
    s.stop(); written01 = folder(s.dir)
    s.cmd = [store02]; s.start()
    if s.get("/items").json() != items or s.get("/events").json() != events or len(items) != 30: stop("0.2 reads a file of 0.1 differently")
    if s.post("/items", json={"name": "last"}).json()["id"] != 41: stop("an id was used again")
    s.stop(); now = folder(s.dir)
    if written01["tables.jsonl"] not in [v for k, v in now.items() if k.startswith("tables.jsonl.before-")]: stop("the file of 0.1 was not kept")
    p = subprocess.run([store01, "1", s.dir], capture_output=True, text=True, timeout=60)
    if p.returncode != 1 or folder(s.dir) != now: stop("a program of 0.1 on a file of 0.2 must stop and change nothing:", p.returncode, p.stderr)
    s.close(); done += 3

shutil.rmtree(work, ignore_errors=True)
print(f"schema cases: {done} starts as expected; killed at {len(points)} points and 12 random moments ({new} after the new file was in place)" + ("" if zepto01 else "; no compiler of 0.1 given"))
