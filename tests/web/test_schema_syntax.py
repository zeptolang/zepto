"""`was`, `drop` and `migrate`: what compiles, what is refused and why, how it is formatted, and what the
generated program declares. The words are not keywords, so programs that use them as names keep working.

    python3 test_schema_syntax.py path/to/zepto [-v]
"""
import os, re, shutil, subprocess, sys, tempfile

zepto, verbose = os.path.abspath(sys.argv[1]), "-v" in sys.argv
tmp = tempfile.mkdtemp(prefix="schema-")
bad = 0

def run(cmd, src, name="p.zepto"):
    path = os.path.join(tmp, name)
    with open(path, "w") as f: f.write(src)
    r = subprocess.run([zepto, cmd, path], capture_output=True, text=True, cwd=tmp)
    return r.returncode, r.stdout, r.stderr

def fail(what, detail=""):
    global bad
    bad = 1
    print(f"FAIL {what}\n{detail}".rstrip())

BASE = """struct Point { x: int, y: int }
struct OldTask { minutes: float, note: str = "" }
table Task { title: str, seconds: int = 0 }
fn main() {}
"""

# what is added to BASE (or replaces its table when it starts with `table Task`), and what the error says
REFUSED = [
    ("table Task { title: str was title }", "column `title` is still declared in table `Task`"),
    ("table Task { title: str was name, text: str was name }", "`title` and `text` cannot both have been `name`"),
    ("table Task { title: str was name, name: str was title }", "column `name` is still declared in table `Task`"),
    ("table Task { title: str was name, name: str was label }", "column `name` is still declared in table `Task`"),
    ("table Task { title: str, n: int was id }", "column `id` is still declared in table `Task`"),
    ("table Task was Task { title: str }", "table `Task` is still declared"),
    ("table Task { title: str }\ntable A was Old { n: int }\ntable B was Old { n: int }", "`A` and `B` cannot both have been `Old`"),
    ("table Other was Task { n: int }", "table `Task` is still declared"),
    ("table Task { title: str, n: int = 0 was m }", "`was` goes before the default value"),
    ("table Task was { title: str }", "expected the name the table had, found `{`"),
    ("table Task { title: str was }", "expected the name the column had, found `}`"),
    ("struct P { a: int was b }", "`was` cannot be used here"),
    ("fn f(a: int was b) {}", "`was` cannot be used here"),
    ("table Task { title: str\n fn f(self, a: int was b) {} }", "`was` cannot be used here"),
    ("drop Task.title", "column `title` is still declared in table `Task`"),
    ("drop Task", "table `Task` is still declared"),
    ("drop Nope.x", "the program has no table `Nope`"),
    ("drop Point.x", "`Point` is not a table"),
    ("drop Task.", "expected a column name, found the end of the line"),
    ("drop Task.a.b", "expected the end of the line after `drop`, found `.`"),
    ("drop Task b", "expected the end of the line after `drop`, found `b`"),
    ("drop 1", "expected the name of a table, found `1`"),
    ("drop Task.2", "write `drop Table` or `drop Table.column`"),
    ("drop Task.notes\ndrop Task.notes", "the same `drop` is written twice\n    drop Task.notes\n    ^\n    the other is at p.zepto:5:1"),
    ("drop Gone\ndrop Gone", "the other is at p.zepto:5:1"),
    ("table Task was Todo { title: str }\ndrop Todo.notes", "the table is now called `Task`"),
    ("table Task was Todo { title: str }\ndrop Todo", "`Task` was `Todo`, so its rows are kept and cannot be dropped"),
    ("table Task { title: str was name }\ndrop Task.name", "`title` was `name`, so its values are kept and cannot be dropped"),
    ("migrate \"m\" (row: Point) {}", "`migrate` changes the stored rows of a table, and Point is not a table"),
    ("migrate \"m\" (row: int) {}", "`migrate` changes the stored rows of a table, and int is not a table"),
    ("migrate \"m\" (row: Nope) {}", "unknown type `Nope`"),
    ("migrate \"a\" (row: Task) {}\nmigrate \"a\" (row: Task, old: OldTask) {}", "two `migrate`s are called \"a\"\n    migrate \"a\" (row: Task, old: OldTask) {}\n            ^\n    the other is at p.zepto:5:9\n    help: give this one another name"),
    ("migrate (row: Task) {}", "a `migrate` needs a name: it runs once for its name on every data folder"),
    ("migrate (row: Task) {}", "help: write `migrate \"what it does\" (row: Table) { ... }`"),
    ("migrate \"\" (row: Task) {}", "the name of a `migrate` is empty"),
    ("migrate \"m\" 5", "expected `(` or `{` after the name of the `migrate`, found `5`"),
    ("migrate \"m\" { return 5 }", "a `migrate` has no result"),
    ("table Task { title: str = \"\" unique }", "`unique` goes before the default value"),
    ("table Task { title: str = \"\" unique }", "help: the order is `title: type unique was old = value`"),
    ("table Task { title: str was name unique }", "`unique` goes before `was`"),
    ("table Task { title: str was name unique }", "help: the order is `title: type unique was old = value`"),
    ("migrate \"m\" (row: Task, old: Task) {}", "the stored row is read as an ordinary struct, not as a row of the table `Task`"),
    ("migrate \"m\" (row: Task, old: [int]) {}", "the stored row is read as a struct, not as [int]"),
    ("migrate \"m\" (row: Task, old: OldTask, more: int) {}", "expected `)` after the parameters of `migrate`, found `more`"),
    ("migrate \"m\" (row Task) {}", "expected a name for the row and its type, found `row`"),
    ("migrate \"m\" () {}", "expected a name for the row and its type, found `)`"),
    ("migrate \"m\" (row: Task) { row.nope = 1 }", "`nope`"),
    ("migrate \"m\" (row: Task) { return 1 }", "a `migrate` has no result"),
    ("migrate \"m\" (row: Task, old: OldTask) { row.seconds = old.note }", "str"),
    ("migrate(1)", "statements must be inside a function"),
    ("drop(1)", "statements must be inside a function"),
    ("drop", "statements must be inside a function"),
    ("migrate \"m\" (row: Task)\n{\n}", "expected `{` to open a block, found the end of the line"),
    ("migrate \"m\" (row: Task) -> int { return 1 }", "a `migrate` has no result"),
    ("migrate \"m\" (row: Task) { row = Task.add(title=\"x\") }", "`row` is the stored row and cannot be replaced"),
    ("migrate \"m\" (r: Task, old: OldTask) { r, n = r, 1 }", "assign its columns: `r.column = ...`"),
    ("table Task {\n    title: str\n    was name\n}", "`was` is on a line of its own"),
    # every refusal says how to go on
    ("table Task { title: str was title }", "help: remove `was title`, or remove the column `title`"),
    ("table Task { title: str was name, text: str was name }", "help: remove `was name` from one of the two columns"),
    ("table Other was Task { n: int }", "help: remove `was Task`, or remove the table `Task`"),
    ("table Task { title: str }\ntable A was Old { n: int }\ntable B was Old { n: int }", "help: remove `was Old` from one of the two tables"),
    ("drop Task.title", "help: remove this line, or remove the column `title`"),
    ("drop Task", "help: remove this line, or remove the table `Task`"),
    ("drop Point.x", "help: only tables have stored data: remove this line"),
    ("drop Gone\ndrop Gone", "help: remove this line"),
]

for extra, want in REFUSED:
    src = BASE.replace("table Task { title: str, seconds: int = 0 }\n", "") + extra + "\n" if extra.startswith("table Task") else BASE + extra + "\n"
    code, _, err = run("check", src)
    if verbose: print(f"--- {extra}\n{err}", end="")
    if code != 1 or want not in err or "error:" not in err: fail(f"`{extra}` should be refused with: {want}", err)
    for cmd in "emit", "build":
        if run(cmd, src)[0] != 1: fail(f"`zepto {cmd}` accepted: {extra}")

# a program that uses everything, written carelessly, and the same in the standard style
MESSY = """enum Kind { Bug, Feature(points: int), Pair(int, str) }
struct Addr { city: str, zip: str = "" }
struct OldTask { minutes: float, note: str = '' }
table Task   was Todo {
    title: str(1..80) unique   was name
    seconds: int
    kind: Kind = Bug
    where: Addr?
    tags: {str} = {}
    extra: {str: Json} = {}
    pair: (int, [float])?   was old_pair
}
table Comment { task_id: int, text: str }
drop   Task.notes
drop Legacy
migrate   'minutes to seconds'(row: Task, old: OldTask,) {
    # minutes became seconds
    row.seconds = round(old.minutes * 60)
    if old.note != '' { Comment.add(task_id=row.id, text=old.note) }
    else if row.seconds < 0 { row.delete() }
}
migrate "tidy comments" (row: Comment) { row.text = row.text.strip() }
fn main() {}
"""
TIDY = """enum Kind { Bug, Feature(points: int), Pair(int, str) }
struct Addr { city: str, zip: str = "" }
struct OldTask { minutes: float, note: str = "" }

table Task was Todo {
    title: str(1..80) unique was name
    seconds: int
    kind: Kind = Bug
    where: Addr?
    tags: {str} = {}
    extra: {str: Json} = {}
    pair: (int, [float])? was old_pair
}

table Comment { task_id: int, text: str }
drop Task.notes
drop Legacy

migrate "minutes to seconds" (row: Task, old: OldTask) {
    # minutes became seconds
    row.seconds = round(old.minutes * 60)
    if old.note != "" {
        Comment.add(task_id=row.id, text=old.note)
    } elif row.seconds < 0 {
        row.delete()
    }
}

migrate "tidy comments" (row: Comment) {
    row.text = row.text.strip()
}

fn main() {}
"""
code, _, err = run("fmt", MESSY, "messy.zepto")
got = open(os.path.join(tmp, "messy.zepto")).read()
if code != 0 or got != TIDY: fail("zepto fmt", err + got)

PINNED = ["1b281f70e3e2e892", "cad5a97abd363821"]
DECLARED = [
    'declared.tables = append(declared.tables, &schemaTable{name: "Task", was: "Todo", at: "p.zepto:5", cols: []schemaCol{'
    '{name: "id", typ: "int", at: "p.zepto:5"}, {name: "title", typ: "str", at: "p.zepto:6", was: "name", unique: true}, {name: "seconds", typ: "int", at: "p.zepto:7"}, '
    '{name: "kind", typ: "Kind", at: "p.zepto:8", def: true}, {name: "where", typ: "Addr?", at: "p.zepto:9", def: true}, {name: "tags", typ: "{str}", at: "p.zepto:10", def: true}, '
    '{name: "extra", typ: "{str: Json}", at: "p.zepto:11", def: true}, {name: "pair", typ: "(int, [float])?", at: "p.zepto:12", was: "old_pair", def: true}}})',
    'declared.tables = append(declared.tables, &schemaTable{name: "Comment", was: "", at: "p.zepto:15", cols: []schemaCol{'
    '{name: "id", typ: "int", at: "p.zepto:15"}, {name: "task_id", typ: "int", at: "p.zepto:15"}, {name: "text", typ: "str", at: "p.zepto:15"}}})',
    'declared.drops = append(declared.drops, schemaDrop{table: "Task", col: "notes", at: "p.zepto:16"})',
    'declared.drops = append(declared.drops, schemaDrop{table: "Legacy", col: "", at: "p.zepto:17"})',
    'name: "minutes to seconds", table: "Task", old: "OldTask", hash: "HASH", at: "p.zepto:19", sets: []string{"seconds"}, names: []string{"Comment"}, changes: []string{"Task.seconds", "+Comment", "Task.*"}, oldCols: []schemaCol{'
    '{name: "minutes", typ: "float", at: "p.zepto:3"}, {name: "note", typ: "str", at: "p.zepto:3", def: true}}, '
    'run: func(row any, old *jsonNode) { migrate_0(row.(*S_Task), jsonTo_OldTask(old)) }})',
    'name: "tidy comments", table: "Comment", old: "", hash: "HASH", at: "p.zepto:29", sets: []string{"text"}, names: []string{}, changes: []string{"Comment.text"}, oldCols: []schemaCol{}, '
    'run: func(row any, old *jsonNode) { migrate_1(row.(*S_Comment)) }})',
    'declared.types["Kind"] = "enum{Bug, Feature(points: int), Pair(int, str)}"',
    'declared.types["Addr"] = "struct{city: str, zip: str =}"',
    'declared.types["Json"] = "json"',
]

def hashes(src):
    code, out, err = run("emit", src)
    if code != 0: fail("zepto emit", err)
    return out, re.findall(r'hash: "([0-9a-f]{16})"', out)

out, tidy = hashes(TIDY)
flat = re.sub(r'hash: "[0-9a-f]{16}"', 'hash: "HASH"', out)
for line in DECLARED:
    if line not in flat: fail("the generated program does not declare:", line)
if len(tidy) != 2 or tidy[0] == tidy[1]: fail("two migrates need two hashes", str(tidy))
# formatting, comments and the spelling of quotes and elif do not make a new migrate; a change does
if hashes(MESSY)[1] != tidy: fail("formatting changed the hash of a migrate")
if hashes(TIDY.replace("    # minutes became seconds\n", "    # one minute is 60 seconds\n\n"))[1] != tidy: fail("a comment changed the hash of a migrate")
for a, b in [("* 60)", "* 61)"), ('!= ""', '!= " "'), ("row.delete()", "row.seconds = 0"), ("row.text.strip()", "row.text.lower()")]:
    assert a in TIDY
    h = hashes(TIDY.replace(a, b))[1]
    if h == tidy or len(h) != 2: fail(f"changing `{a}` to `{b}` kept the hash of the migrate")
if hashes(BASE + "migrate \"m\" (row: Task) {}\n")[1] == hashes(BASE + "migrate \"m\" (row: Task, old: OldTask) {}\n")[1]: fail("reading the stored row kept the hash of the migrate")
# the struct that the stored row is read as belongs to the migrate: its fields, their types, defaults and rules
for a, b in [("minutes: float", "minutes: int"), ('note: str = ""', 'note: str = "-"'), ('note: str = ""', 'note: str(..9) = ""'), ('note: str = ""', 'note: str = "", more: int = 0')]:
    assert a in TIDY
    if hashes(TIDY.replace(a, b))[1][0] == tidy[0]: fail(f"changing `{a}` to `{b}` in the struct kept the hash of the migrate")
if hashes(TIDY.replace("struct OldTask { minutes: float, note: str = \"\" }", "struct OldTask {\n    minutes: float,  # as stored\n    note: str = ''\n}"))[1] != tidy: fail("formatting the struct changed the hash of the migrate")
# Several migrates may work on one table; each has its own name.
code, _, err = run("check", BASE + "migrate \"a\" (row: Task) {}\nmigrate \"b\" (row: Task, old: OldTask) {}\nmigrate \"c\" (row: Task) {}\n")
if code != 0: fail("three migrates on one table", err)
# A data file records the name of a migrate that has run, and its hash to say when the code has changed since.
# So the hash of a program
# must never change with the compiler: not with its syntax tree, not with the layout rules of `zepto fmt`.
# If this fails, the change to the compiler is wrong, not the numbers.
if tidy != PINNED: fail("THE HASH OF A MIGRATE CHANGED: every service would say that its migrates have changed since they ran", f"{tidy} instead of {PINNED}")

# the words stay ordinary names, and a program with tables that says nothing about stored data runs as before
NAMES = """struct Was { was: int, drop: bool = false, migrate: str = "m" }
table Log was Journal {
    was: int was dropped
    drop: str = "d"
    migrate: bool = true
}
drop Log.old
drop Old
migrate "migrate" (was: Log) { was.was += 1 }
fn drop(was: int) -> int { return was - 1 }
fn migrate(drop: int) -> int {
    let was = drop * 2
    return was
}
fn main() {
    let was = Was(1)
    let migrate = migrate(drop(was.was + 3))
    let drop = [migrate, was.was]
    print(drop, was.migrate, was.drop)
    let row = Log.add(was=7)
    row.drop = "x"
    print(row.id, row.was, row.drop, row.migrate, len(Log))
}
"""
code, out, err = run("run", NAMES, "names.zepto")
if code != 0 or out != "[6, 1] m false\n1 7 x true 1\n": fail("was, drop and migrate as names", out + err)

# after a syntax error the parser goes on at the next declaration: `migrate "name"` is one, and so is `drop`
code, _, err = run("check", 'table Task { title: str }\nfn broken( {\n}\nmigrate "fill" (row: Task) { row.title = "x" }\nfn also( {\n}\ndrop Old\nfn third( {\n}\nfn main() {}\n')
# (the same message a third time is only counted: "... and 1 more ... (line 8)")
if code != 1 or [l.split(":")[1] for l in err.split("\n") if "error:" in l][:2] != ["2", "5"] or not ("p.zepto:8:" in err or "(line 8)" in err): fail("syntax errors around a migrate and a drop", err)

# a program that serves has empty tables until serve() has read the stored rows: using one before is an error
EARLY = """table Log { text: str }
fn count() -> int { return len(Log) }
fn main() {
    if count() == 0 { print("empty") }
    serve(port=1, data="data")
}
"""
code, out, err = run("run", EARLY, "early.zepto")
if code != 1 or out != "" or "table `Log` is used before serve() has read the stored rows" not in err or "early.zepto:2" not in err: fail("a table used before serve()", out + err)
for early in ["Log.add(text=\"x\")", "print(Log.find(text=\"x\"))", "print(Log.get(1))", "for l in Log { print(l.text) }"]:
    code, out, err = run("run", EARLY.replace('if count() == 0 { print("empty") }', early), "early.zepto")
    if code != 1 or "is used before serve()" not in err: fail(f"`{early}` before serve()", out + err)

shutil.rmtree(tmp)
if not bad: print("schema syntax: ok")
sys.exit(bad)
