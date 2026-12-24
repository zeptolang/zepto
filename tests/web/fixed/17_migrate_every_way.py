"""A migrate that gives a new column a value only on some ways through it does not fill the column: the other rows got 0
or "" without a word. Now the program does not start, as SPEC.md says, and the message names the migrate."""
import concurrent.futures, json, os, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks
from webtest import Server

zepto = os.path.abspath(sys.argv[1])
SRC = '''enum Kind { Low, High(by: int) }
table Task { prio: int, sec: int, k: str? = none }
%s
route GET "/health" () -> str { return "ok" }
route GET "/rows" () -> [Task] { return [t for t in Task] }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''
ROW, ONCE = 'migrate "m" (row: Task) { %s }', 'migrate "m" { %s }'

# what a migrate does with rows of prio 1 and 3, and the values of sec, or None if the program must not start
CASES = [
    (ROW, "row.sec = row.prio * 60", [60, 180]),
    (ROW, "if row.prio > 1 { row.sec = 5 }", None),
    (ROW, "if row.prio > 1 { row.sec = 5 } else { row.sec = 6 }", [6, 5]),
    (ROW, "row.sec = 1; if row.prio > 1 { row.sec = 5 }", [1, 5]),
    (ROW, "if row.prio > 2 { row.sec = 5 } else if row.prio > 1 { row.sec = 6 }", None),
    (ROW, "if row.prio > 1 { row.sec = 5; return }\n row.sec = 7", [7, 5]),
    (ROW, "if row.prio > 1 { return }\n row.sec = 7", None),
    (ROW, "if row.prio > 1 { row.delete(); return }\n row.sec = 7", [7]),
    (ROW, "if row.prio > 1 { row.delete() } else { row.sec = 7 }", [7]),
    (ROW, 'if row.prio > 9 { fail("no") }\n row.sec = 7', [7, 7]),
    (ROW, 'if row.prio < 9 { row.sec = 7 } else { fail("no") }', [7, 7]),
    (ROW, "let k = if row.prio > 1 { High(row.prio) } else { Low }\n match k { Low => { row.sec = 1 }, High(n) => { row.sec = n } }", [1, 3]),
    (ROW, "let k = if row.prio > 1 { High(row.prio) } else { Low }\n match k { Low => {}, High(n) => { row.sec = n } }", None),
    (ROW, "match row.prio { 1 => { row.sec = 4 }, _ if row.prio > 2 => { row.sec = 5 }, _ => { row.sec = 6 } }", [4, 5]),
    # only a `match` on an enum has to cover everything: any other value may fit no arm
    (ROW, "match row.prio { 1 => { row.sec = 4 }, 2 => { row.sec = 5 } }", None),
    (ROW, "match row.prio { 1 => { row.sec = 4 }, n if n > 5 => { row.sec = n } }", None),
    (ROW, "match row.prio { 1 => { row.sec = 4 }, n => { row.sec = n } }", [4, 3]),
    (ROW, "match str(row.prio) { \"1\" | \"2\" => { row.sec = 4 } }", None),
    (ROW, "match row.prio > 1 { true => { row.sec = 4 } }", None),
    (ROW, "match row.prio > 1 { true => { row.sec = 4 }, false => { row.sec = 5 } }", [5, 4]),
    (ROW, "match row.k { none => { row.sec = 4 } }", None),
    (ROW, "match row.k { none => { row.sec = 4 }, \"a\" => { row.sec = 5 } }", None),
    (ROW, "match row.k { none => { row.sec = 4 }, s => { row.sec = len(s) } }", [4, 4]),
    (ROW, "match (row.prio > 1, row.prio) { (true, _) => { row.sec = 1 }, (false, 7) => { row.sec = 2 } }", None),
    (ROW, "match (row.prio > 1, row.prio) { (true, _) => { row.sec = 1 }, (false, _) => { row.sec = 2 } }", [2, 1]),
    (ROW, "let k = if row.prio > 1 { High(row.prio) } else { Low }\n match k { Low | High(3) => { row.sec = 1 }, High(n) if n > 5 => { row.sec = n }, _ => {} }", None),
    (ROW, "if row.prio > 0 { match row.prio { 1 => { row.sec = 4 } } } else { row.sec = 1 }", None),
    (ROW, 'match row.prio { 9 => { fail("no") } }\n row.sec = 7', [7, 7]),
    (ROW, "match row.prio { 3 => { return } }\n row.sec = 7", None),
    (ROW, "match row.prio { 3 => { row.sec = 8; return } }\n row.sec = 7", [7, 8]),
    (ROW, "for i in range(row.prio) { row.sec = i }", None),
    (ROW, "let i = 0\n while i < row.prio { row.sec = i; i += 1 }", None),
    (ROW, "while true { row.sec = 3; break }", [3, 3]),
    (ROW, "while true { if row.prio > 1 { break }\n row.sec = 3; break }", None),
    (ROW, 'try { row.sec = int("x") } catch e { row.sec = 9 }', [9, 9]),
    (ROW, 'try { row.sec = int("x") } catch e { print(e) }', None),
    (ROW, 'try { row.sec = int("7") } catch e { fail("no") }', [7, 7]),
    (ROW, "let set = () => { row.sec = 1 }\n if row.prio > 1 { set() }", None),
    (ROW, "let x = if row.prio > 1 { row.sec = 2; 1 } else { row.sec = 3; 2 }\n print(x)", [3, 2]),
    (ROW, "let a = 0\n row.sec, a = 8, 9\n print(a)", [8, 8]),
    (ROW, "{ row.sec = 2 }", [2, 2]),
    (ROW, "row.prio = 4", None),
    (ONCE, "for t in Task { t.sec = t.prio }", [1, 3]),
    (ONCE, "for t in Task.all() { t.sec = t.prio }", [1, 3]),
    (ONCE, "for t in Task { if t.prio > 1 { t.sec = 5 } }", None),
    (ONCE, "for t in Task { if t.prio > 1 { continue }\n t.sec = 5 }", None),
    (ONCE, "for t in Task { if t.prio > 1 { t.sec = 4; continue }\n t.sec = 5 }", [5, 4]),
    (ONCE, "for t in Task { t.sec = 5\n if t.prio == 1 { break } }", None),
    (ONCE, "for t in Task { t.sec = 5\n if t.prio == 1 { return } }", None),
    (ONCE, "for t in Task { match t.prio { 1 => { t.sec = 5 } } }", None),
    (ONCE, "for t in Task.all(prio=1) { t.sec = 5 }", None),
    (ONCE, "for t in Task.all()[:1] { t.sec = 5 }", None),
    (ONCE, "for t in [t for t in Task if t.prio > 1] { t.sec = 5 }", None),
    (ONCE, "for t in Task { t.sec = 1 }\n for t in Task.all(prio=1) { t.sec = 5 }", [5, 1]),
    (ONCE, "for t in Task { t = Task.get(1)!; t.sec = 5 }", None),
    (ONCE, "for t in Task { t.sec = 5; t = Task.get(1)!; t.sec = 6 }", [6, 5]),
    (ONCE, "if len(Task) > 5 { for t in Task { t.sec = 5 } }", None),
    (ONCE, "if len(Task) > 5 { return }\n for t in Task { t.sec = 5 }", None),
    (ONCE, "for t in Task { for o in [1, 2] { if o == 1 { break }\n t.sec = o }\n t.sec = 2 }", [2, 2]),
    (ONCE, "for t in Task { if t.prio > 1 { t.delete() } else { t.sec = 1 } }", [1]),
    (ONCE, "for t in Task { if t.prio == 1 { t.delete(); return }\n t.sec = 1 }", None),
    (ONCE, "for t in Task { if t.prio == 1 { t.delete(); break }\n t.sec = 1 }", None),
    (ONCE, "for t in Task { if t.prio == 1 { t.delete(); continue }\n t.sec = 1 }", [1]),
    (ROW, "try { row.delete(); fail(\"x\") } catch e { print(e) }\n if row.prio > 9 { row.sec = 1 }", None),
    # nobody can tell which rows these are: they count as all
    (ONCE, "for i, t in enumerate(Task) { t.sec = i }", [0, 1]),
    (ONCE, "let ts = [t for t in Task]\n for t in ts { t.sec = 2 }", [2, 2]),
]


def main():
    c = Checks("17_migrate_every_way")
    with tempfile.TemporaryDirectory(prefix="t17-") as work:
        def build(src):
            d = tempfile.mkdtemp(dir=work)
            Path(d, "p.zepto").write_text(src)
            p = subprocess.run([zepto, "build", "p.zepto", "-o", "p"], cwd=d, capture_output=True, text=True)
            assert p.returncode == 0, src + p.stderr
            return d + "/p"

        def data(rows, sec=False, version=2):
            d = tempfile.mkdtemp(dir=work)
            cols = [["id", "int"], ["prio", "int"]] + [["sec", "int"]] * sec
            lines = [["zepto-data", 2, {"file": "0123456789abcdef", "tables": {"Task": cols}, "types": {}, "migrated": []}]] if version == 2 else []
            Path(d, "tables.jsonl").write_text("".join(json.dumps(l) + "\n" for l in lines + [[["Task", r]] for r in rows]))
            return d

        def start(binary, d):
            """What the program holds after its start, or None, and what it said."""
            before = Path(d, "tables.jsonl").read_bytes()
            s = Server([binary]); Path(s.dir).rmdir(); s.dir = d
            rows = None
            try:
                s.start(); rows = [r["sec"] for r in s.get("/rows").json()]
            except Exception: pass
            finally: s.stop()
            said = s.output(); s.log.close(); os.unlink(s.log.name)
            if rows is None and Path(d, "tables.jsonl").read_bytes() != before: said = "THE DATA CHANGED\n" + said
            return rows, said

        def case(x):
            kind, body, want = x
            rows, said = start(build(SRC % (kind % body)), data([{"id": 1, "prio": 1}, {"id": 2, "prio": 3}]))
            some = 'the migrate "m" (p.zepto:3) assigns `sec`, but not on every way that the compiler can see' in said
            right = "have no value for the new column `sec`" in said and "THE DATA CHANGED" not in said and some == ("sec = " in body)
            return rows == want and (want is not None or right), body, (rows, want, said)

        with concurrent.futures.ThreadPoolExecutor(3) as pool:
            for ok, body, detail in pool.map(case, CASES): c(ok, body, detail)

        some = build(SRC % (ROW % "if row.prio > 1 { row.sec = 5 }"))
        rows, said = start(some, data([{"id": 1, "prio": 1, "sec": 7}, {"id": 2, "prio": 3, "sec": 7}], sec=True))
        c(rows == [7, 5], "a column that has values already may be changed in some rows", (rows, said))
        rows, said = start(some, data([]))
        c(rows == [], "no rows, nothing to fill", (rows, said))
        rows, said = start(some, data([{"id": 1, "prio": 1, "sec": 7}, {"id": 2, "prio": 3}], version=1))
        c(rows == [7, 5], "a file of Zepto 0.1, where some rows have the value: the migrate may ask which", (rows, said))
        rows, said = start(build(SRC.replace("prio: int, sec", "prio: str, sec") % 'struct Old { prio: int }\nmigrate "m" (row: Task, old: Old) { if old.prio > 1 { row.prio = "high" } }'),
                           data([{"id": 1, "prio": 1, "sec": 7}, {"id": 2, "prio": 3, "sec": 7}], sec=True))
        c(rows is None and "have no value for the new column `prio`" in said and "THE DATA CHANGED" not in said, "a column that gets another type", (rows, said))
        two = build(SRC % ('migrate "a" (row: Task) { if row.prio > 1 { row.sec = 5 } }\nmigrate "b" (row: Task) { row.sec = 6 }'))
        rows, said = start(two, data([{"id": 1, "prio": 1}, {"id": 2, "prio": 3}]))
        c(rows == [6, 6], "one of two migrates fills it", (rows, said))
    c.done()


main()
