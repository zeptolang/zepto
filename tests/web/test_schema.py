"""Tables that change while rows are stored, compared with a model in Python.

    python3 tests/web/test_schema.py path/to/zepto [seed] [steps]

Every step changes the table of a generated service in a random way (a new column with or without a
default, a renamed column or table, a removed column, a wider or another type, a migrate that repairs or
deletes rows, a column that becomes unique) and starts the new program on the data of the old one.
Either the program starts and its rows are those of the model, or it does not start, no byte of the
data folder has changed, and the message holds the line that makes it start: the test then writes
that line. In between rows are added and deleted, and now and then the program before the change is
started on the changed data, which must refuse it.
"""
import hashlib, json, os, random, shutil, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from webtest import Server

zepto = os.path.abspath(sys.argv[1])
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
steps = int(sys.argv[3]) if len(sys.argv) > 3 else 30
r = random.Random(seed)
work = tempfile.mkdtemp(prefix="schema-")
END = "The program did not start and the data was not changed.\n"

def stop(*what):
    print("FAILED (seed %d):" % seed, *what); shutil.rmtree(work, ignore_errors=True); sys.exit(1)

built = {}
def build(src):
    """Compiles a program once and returns the path of the binary."""
    key = hashlib.sha1(src.encode()).hexdigest()[:12]
    if key not in built:
        path = os.path.join(work, f"p{len(built)}.zepto")
        Path(path).write_text(src)
        p = subprocess.run([zepto, "build", path, "-o", path[:-6]], capture_output=True, text=True)
        if p.returncode: stop("does not compile:\n" + src + p.stderr)
        built[key] = path[:-6]
    return built[key]

def folder(d):
    """Every file of the data folder with its content."""
    return {p.name: p.read_bytes() for p in sorted(Path(d).iterdir())}

def refused(binary, d, *wanted):
    """Starts a program that must not start, and checks that it says why and leaves the data alone."""
    before = folder(d)
    p = subprocess.run([binary, "1", d], capture_output=True, text=True, timeout=60)
    if p.returncode != 1 or not p.stderr.endswith(END): stop("should have refused to start:", p.returncode, p.stderr)
    if folder(d) != before: stop("refused to start, but the data folder changed:", p.stderr)
    for w in wanted:
        if w not in p.stderr: stop(f"the message lacks `{w}`:\n" + p.stderr)
    return p.stderr

# --- the generated service ---

VALUES = {
    "int": lambda: r.randint(-5, 50), "float": lambda: r.randint(-8, 40) / 4, "str": lambda: r.choice(["", "a", "bb", "ccc", "día", 'q"q']),
    "bool": lambda: r.random() < .5, "[int]": lambda: [r.randint(0, 9) for _ in range(r.randint(0, 3))],
    "{str: int}": lambda: {k: r.randint(0, 9) for k in r.sample("xyz", r.randint(0, 2))}, "big": lambda: r.randint(-5, 50),
}
DEFAULTS = {"int": ("7", 7), "float": ("1.5", 1.5), "str": ('"new"', "new"), "bool": ("true", True), "[int]": ("[1, 2]", [1, 2]), "{str: int}": ("{}", {})}
COMPUTED = {  # a value for a new column, from the id: Zepto code and the same in Python
    "int": ("row.id * 3", lambda i: i * 3), "float": ("row.id / 2", lambda i: i / 2), "str": ('f"r{row.id}"', lambda i: f"r{i}"),
    "bool": ("row.id % 2 == 0", lambda i: i % 2 == 0), "[int]": ("[row.id, 1]", lambda i: [i, 1]), "{str: int}": ('{"id": row.id}', lambda i: {"id": i}),
}
CONVERT = {  # another type for a column: the new type, Zepto code that reads old.NAME, the same in Python
    "str": ("int", "len(old.NAME)", lambda v: len(v.encode())),    # len counts bytes "int": ("str", 'f"n{old.NAME}"', lambda v: f"n{v}"),
    "float": ("int", "int(old.NAME)", int), "bool": ("str", 'if old.NAME { "yes" } else { "no" }', lambda v: "yes" if v else "no"),
    "[int]": ("int", "sum(old.NAME)", sum), "{str: int}": ("[int]", "sorted(old.NAME.values())", lambda v: sorted(v.values())),
}

class State:
    def __init__(self):
        self.table, self.names = "T1", 2
        self.cols = [{"name": "c1", "type": "str"}, {"name": "c2", "type": "int"}]     # + default, unique, was
        self.extra = []                                                                 # drop lines, structs, migrates
    def fresh(self): self.names += 1; return self.names
    def source(self):
        def col(c, table):
            s = f"    {c['name']}: {c['type']}"
            if table and c.get("unique"): s += " unique"
            if table and c.get("was"): s += " was " + c["was"]
            return s + (f" = {c['default']}" if "default" in c else "")
        was = f" was {self.was}" if getattr(self, "was", None) else ""
        t, names = self.table, [c["name"] for c in self.cols]
        return "\n".join([
            f"table {t}{was} {{", *[col(c, True) for c in self.cols], "}",
            "struct Row {", *[col(c, False) for c in self.cols], "}", *self.extra,
            'route GET "/health" () -> str { return "ok" }',
            f'route GET "/rows" () -> [{t}] {{ return [x for x in {t}] }}',
            f'route POST "/rows" (body: Row) -> 201 {t} {{ return {t}.add({", ".join(f"{n}=body.{n}" for n in names)}) }}',
            f'route DELETE "/rows/{{id}}" (id: int) {{ ({t}.get(id) ?? fail(404, "no such row")).delete() }}',
            "fn main() { serve(port=int(args()[0]), data=args()[1]) }", ""])

st, rows, last = State(), {}, 0       # the model: rows by id, and the highest id ever used
s = Server([build(st.source())]).start()
changes = refusals = 0

def compare(what):
    got = s.get("/rows")
    want = [{"id": i, **rows[i]} for i in sorted(rows)]
    if got.status != 200 or got.json() != want: stop(what, "\n got ", got.text[:700], "\n want", json.dumps(want)[:700], "\n" + st.source())

def churn():
    """Adds and deletes some rows."""
    global last
    for _ in range(r.randint(1, 6)):
        if rows and r.random() < .25:
            i = r.choice(list(rows)); a = s.delete(f"/rows/{i}")
            if a.status != 204: stop("delete", a.status, a.text)
            del rows[i]
        else:
            row = {c["name"]: VALUES[c["type"].rstrip("?")]() for c in st.cols}
            for c in st.cols:
                if c["type"].endswith("?") and r.random() < .3: row[c["name"]] = None
            taken = any(c.get("unique") and any(o[c["name"]] == row[c["name"]] for o in rows.values()) for c in st.cols)
            a = s.post("/rows", json=row)
            if taken:
                if a.status != 409: stop("a second row with a unique value was accepted", a.status, a.text)
                continue
            last += 1; rows[last] = row
            if a.status != 201 or a.json() != {"id": last, **row}: stop("new row", a.status, a.text, row)

def restart(binary, what):
    s.stop(); s.cmd = [binary]
    try: s.start()
    except Exception as e: stop(what, "did not start:", e, "\n" + st.source())
    compare(what)

def step():
    """One change of the table. Returns the lines a refusal must show, or None if nothing must be asked."""
    global st, rows, changes, refusals
    old_binary, old_table = build(st.source()), st.table
    # lines that were needed once may stay; so may a migrate that has run, as long as it names nothing that is gone
    st.extra = [x for x in st.extra if r.random() < .5 and (not x.startswith(("migrate", "struct")) or "row.delete()" in x and "all(" not in x)]
    for c in st.cols:
        if r.random() < .5: c.pop("was", None)
    if r.random() < .5: st.was = None
    kinds = ["default", "required", "rename", "remove", "widen", "retype", "table", "repair", "delete", "unique"]
    kind = r.choice(kinds)
    t, col = st.table, r.choice(st.cols)
    name, typ = col["name"], col["type"]
    naive, wanted, answer = None, [], lambda: None          # the program without the answer, what the refusal must say, how to answer
    new_rows = {i: dict(v) for i, v in rows.items()}
    if kind == "default":
        ty = r.choice(list(DEFAULTS) + ["int?", "str?"]); c = {"name": f"c{st.fresh()}", "type": ty}
        if ty.endswith("?"): value = None
        else: c["default"], value = DEFAULTS[ty]
        st.cols.insert(r.randint(0, len(st.cols)), c)
        for v in new_rows.values(): v[c["name"]] = value
    elif kind == "required":
        ty = r.choice(list(COMPUTED)); c = {"name": f"c{st.fresh()}", "type": ty}
        st.cols.append(c); code, f = COMPUTED[ty]
        wanted = [f" no value for the new column `{c['name']}`", f"{c['name']}: {ty} = ", f"(row: {t}) {{ row.{c['name']} = ... }}"]
        if r.random() < .5:
            def answer(): st.extra.append(f"migrate (row: {t}) {{ row.{c['name']} = {code} }}")
            for i, v in new_rows.items(): v[c["name"]] = f(i)
        else:
            def answer(): c["default"] = DEFAULTS[ty][0]
            for v in new_rows.values(): v[c["name"]] = DEFAULTS[ty][1]
    elif kind == "rename":
        new = f"c{st.fresh()}"
        wanted = [f" a column `{name}` that the program no longer has", f"{new}: {typ} was {name}", f"drop {t}.{name}"]
        col["name"] = new; col.pop("was", None)
        def answer(): col["was"] = name
        for v in new_rows.values(): v[new] = v.pop(name)
    elif kind == "remove" and len(st.cols) > 1:
        st.cols.remove(col)
        wanted = [f" a column `{name}` that the program no longer has", f"drop {t}.{name}"]
        def answer(): st.extra.append(f"drop {t}.{name}")
        for v in new_rows.values(): del v[name]
    elif kind == "widen" and not typ.endswith("?") and typ != "big":
        col["type"] = r.choice(["float", "float" if col.get("unique") else "big"]) if typ == "int" else typ + "?"
        if "default" in col and typ == "int" and col["type"] == "float": col["default"] += ".0"
    elif kind == "retype" and typ in CONVERT and not col.get("unique"):
        ty, code, f = CONVERT[typ]
        col["type"] = ty; col.pop("default", None)
        wanted = [f" `{name}` as {typ}, but the program declares it as {ty}", f"struct Old{t} {{ {name}: {typ} }}", f"(row: {t}, old: Old{t}) {{ row.{name} = ... }}"]
        def answer(): st.extra += [f"struct Old{t} {{ {name}: {typ} }}", f"migrate (row: {t}, old: Old{t}) {{ row.{name} = {code.replace('NAME', name)} }}"]
        for v in new_rows.values(): v[name] = f(v[name])
    elif kind == "table":
        new = f"T{st.fresh()}"
        wanted = [f"of `{t}`, a table that the program no longer has", f"table {new} was {t} {{ ... }}", f"drop {t}"]
        st.table, st.extra, st.was = new, [], None
        def answer(): st.was = t
    elif kind == "repair" and typ in ("int", "str"):
        st.extra.append(f"migrate (row: {t}) {{ row.{name} = row.{name} + {'1' if typ == 'int' else chr(34) + '!' + chr(34)} }}")
        if col.get("unique"): st.extra[-1] = f"migrate (row: {t}) {{ row.{name} = row.{name} }}"
        else:
            for v in new_rows.values(): v[name] = v[name] + (1 if typ == "int" else "!")
    elif kind == "delete":
        st.extra.append(f"migrate (row: {t}) {{\n    if row.id % 3 == 0 {{ row.delete() }}\n}}")
        new_rows = {i: v for i, v in new_rows.items() if i % 3}
    elif kind == "unique" and typ in ("int", "str") and not col.get("unique"):
        col["unique"] = True
        seen, twice = {}, None
        for i in sorted(rows):
            if rows[i][name] in seen and not twice: twice = (seen[rows[i][name]], i)
            seen.setdefault(rows[i][name], i)
        if twice:
            wanted = [f"rows {twice[0]} and {twice[1]} of `{t}` have the same `{name}`", "(row: "]
            def answer(): st.extra.append(f"migrate (row: {t}) {{\n    if len({t}.all({name}=row.{name})) > 1 {{ row.delete() }}\n}}")
            count = {}
            for v in rows.values(): count[json.dumps(v[name])] = count.get(json.dumps(v[name]), 0) + 1
            for i in sorted(rows):       # every row but the last of its kind goes
                k = json.dumps(rows[i][name])
                if count[k] > 1: count[k] -= 1; del new_rows[i]
    else: return
    changes += 1
    d, before = s.dir, None
    s.stop()
    if wanted and rows:
        before = folder(d)
        refused(build(st.source()), d, *wanted); refusals += 1
    answer()
    # a migrate runs once for its name: each one of the test gets its own
    st.extra = [x.replace("migrate (", 'migrate "step %d" (' % st.fresh(), 1) if x.startswith("migrate (") else x for x in st.extra]
    rows = new_rows
    olds = len(list(Path(d).glob("tables.jsonl.before-*")))
    restart(build(st.source()), kind)
    s.stop()
    after = folder(d)
    if "tables.jsonl.new" in after: stop("a half-written file was left behind")
    if before and len(list(Path(d).glob("tables.jsonl.before-*"))) != olds + 1: stop("the file from before the change was not kept", list(after))
    if before and before["tables.jsonl"] not in after.values(): stop("the kept file is not the file from before the change")
    s.start(); compare(kind + ", started again")         # a migrate must not run a second time
    s.stop()
    if folder(d) != after: stop("starting again changed the data folder")
    if before and kind in ("required", "rename", "table"):   # the program from before the change must not open the changed data
        refused(old_binary, d)
    s.start()

for n in range(steps):
    churn()
    step()
    if n % 5 == 4: restart(build(st.source()), "restart")
compare("end")
s.close(); shutil.rmtree(work, ignore_errors=True)
print(f"schema changes: {changes} changes, {refusals} of them refused first, {len(built)} programs, {len(rows)} rows at the end agree with the model")
