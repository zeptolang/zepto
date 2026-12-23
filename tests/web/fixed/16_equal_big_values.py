"""In earlier versions `unique` did nothing for a column of type big, so a data file may hold equal values there. A program starts
with them, says which rows they are, and lets no new ones in. Everywhere else equal values still stop the start."""
import json, os, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks
from webtest import Server

zepto = os.path.abspath(sys.argv[1])
TAIL = '''
route GET "/health" () -> str { return "ok" }
route GET "/rows" () -> [T] { return [r for r in T] }
route POST "/add" (n: int = body) { T.add(n=n, note="new") }
route POST "/set/{id}" (id: int, n: int = body) { T.get(id)!.n = n }
route POST "/note/{id}" (id: int, note: str = body) { T.get(id)!.note = note }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''
TABLE = "table T { n: big unique, note: str }\n"
SAYS = "an earlier version of Zepto did not compare such values"


def main():
    c = Checks("16_equal_big_values")
    with tempfile.TemporaryDirectory(prefix="t16-") as work:
        def build(src, new="n=n"):
            d = tempfile.mkdtemp(dir=work)
            Path(d, "p.zepto").write_text(src + TAIL.replace("T.add(n=n", "T.add(" + new))
            p = subprocess.run([zepto, "build", "p.zepto", "-o", "p"], cwd=d, capture_output=True, text=True)
            assert p.returncode == 0, p.stderr
            return d + "/p"

        def data(values, unique=True, type="big", header=True):
            d = tempfile.mkdtemp(dir=work)
            cols = [["id", "int"], ["n", type] + ["unique"] * unique, ["note", "str"]]
            lines = [["zepto-data", 2, {"file": "0123456789abcdef", "tables": {"T": cols}, "types": {}, "migrated": []}]]
            if not header: lines = []  # Zepto 0.1
            lines += [[["T", {"id": i + 1, "n": n, "note": "x"}]] for i, n in enumerate(values)]
            Path(d, "tables.jsonl").write_text("".join(json.dumps(l) + "\n" for l in lines))
            return d

        def start(binary, d, steps=()):
            """The answers to the steps, the values at the end, and what the service said; None if it did not start."""
            s = Server([binary]); Path(s.dir).rmdir(); s.dir = d
            got = rows = None
            try:
                s.start()
                got = [s.post(path, json=x).status for path, x in steps]
                rows = [(r["id"], r["n"]) for r in s.get("/rows").json()]
            except Exception: pass
            finally: s.stop()
            said = s.output(); s.log.close(); os.unlink(s.log.name)
            return got, rows, said

        def refused(binary, d):
            before = Path(d, "tables.jsonl").read_bytes()
            p = subprocess.run([binary, "1", d], capture_output=True, text=True, timeout=30)
            return p.returncode == 1 and Path(d, "tables.jsonl").read_bytes() == before, p.stderr

        plain = build(TABLE)
        d = data([5, 6, 5, 2**70, 2**70, 5])
        got, rows, said = start(plain, d, [("/note/3", {"note": "y"}), ("/add", {"n": 5}), ("/add", {"n": 6}), ("/set/2", {"n": 5}), ("/set/1", {"n": 6}), ("/add", {"n": 7})])
        c(got == [204, 409, 409, 409, 409, 204] and rows == [(1, 5), (2, 6), (3, 5), (4, 2**70), (5, 2**70), (6, 5), (7, 7)],
          "the rows stay and can be changed, and no new equal value comes in", (got, rows, said))
        c(said.count(SAYS) == 1 and "rows 1 and 3 of `T` have the same `n` (5), but the column is `unique` (p.zepto:1)" in said
          and f"and rows 4 and 5: `n` ({2**70})" in said and "and rows 1 and 6: `n` (5)" in said and "if row.id == 3 { row.delete() }" in said, "the message names the rows", said)
        got, rows, said = start(plain, d, [("/set/3", {"n": 8}), ("/set/3", {"n": 5}), ("/set/6", {"n": 9}), ("/set/5", {"n": 10})])
        c(got == [204, 409, 204, 204] and SAYS in said, "a value that a row gave up does not come back while another row has it", (got, rows, said))
        got, rows, said = start(plain, d, [("/add", {"n": 5})])
        c(got == [409] and SAYS not in said, "no message once all values differ", (got, rows, said))

        got, rows, said = start(plain, data([1, 2, 2**64]))
        c(rows == [(1, 1), (2, 2), (3, 2**64)] and SAYS not in said, "no message for a file without equal values", (rows, said))
        got, rows, said = start(build(TABLE.replace("n: big unique", "n: big unique was m")), data_renamed(data, [5, 5]))
        c(rows == [(1, 5), (2, 5)] and SAYS in said, "also when the column gets another name", (rows, said))
        got, rows, said = start(build(TABLE + 'migrate "notes" (row: T) { row.note = "m" }\n'), data([5, 5, 6]))
        c(rows == [(1, 5), (2, 5), (3, 6)] and SAYS in said, "a migrate that has nothing to do with it runs", (rows, said))
        got, rows, said = start(build(TABLE + 'migrate "one n" (row: T) { if row.id == 2 { row.delete() } }\n'), data([5, 5, 6]), [("/add", {"n": 5})])
        c(got == [409] and rows == [(1, 5), (3, 6)] and SAYS not in said, "a migrate can delete one of them", (got, rows, said))

        ok, said = refused(build(TABLE + 'migrate "same" (row: T) { row.n = 1 }\n'), data([5, 6]))
        c(ok and 'the migrate "same" (p.zepto:2) leaves rows 1 and 2 of `T` with the same `n` (1)' in said, "a migrate that makes values equal is refused", said)
        for name, values, m, says in [
                ("moves a row to a value that is there", [5, 6, 5], "(row: T) { if row.id == 3 { row.n = 6 } }", "rows 2 and 3 of `T` with the same `n` (6)"),
                ("moves a row to a pair", [5, 6, 5], "(row: T) { if row.id == 2 { row.n = 5 } }", "rows 1 and 2 of `T` with the same `n` (5)"),
                ("moves all rows", [5, 5, 6], "(row: T) { row.n = 1 }", "rows 1 and 2 of `T` with the same `n` (1)"),
                ("moves a pair to a new value", [5, 5, 6], "(row: T) { if row.n == 5 { row.n = 7 } }", "rows 1 and 2 of `T` with the same `n` (7)"),
                ("adds a row", [5, 5, 7], '{ T.add(n=7, note="z") }', "rows 3 and 4 of `T` with the same `n` (7)")]:
            ok, said = refused(build(TABLE + 'migrate "m" ' + m + "\n"), data(values))
            c(ok and f'the migrate "m" (p.zepto:2) leaves {says}, and the column is `unique`' in said, "a pair from before does not let in one of a migrate that " + name, said)
        got, rows, said = start(build(TABLE + 'migrate "a" (row: T) { if row.id == 3 { row.n = 8 } }\nmigrate "b" (row: T) { row.n = row.n + 0; row.note = "b" }\n'),
                                data([5, 5, 5, 2**70, 2**70]), [("/add", {"n": 8}), ("/add", {"n": 5})])
        c(got == [409, 409] and rows == [(1, 5), (2, 5), (3, 8), (4, 2**70), (5, 2**70)] and SAYS in said and "rows 1 and 2" in said and "rows 4 and 5" in said,
          "a migrate can move one of them away, and write the same value again", (got, rows, said))
        got, rows, said = start(plain, data([5, 6, 5], header=False), [("/add", {"n": 5}), ("/note/3", {"note": "y"})])
        c(got == [409, 204] and rows == [(1, 5), (2, 6), (3, 5)] and SAYS in said, "a file of Zepto 0.1, which cannot say what was `unique`", (got, rows, said))
        ok, said = refused(build(TABLE.replace("str", "str(2..)")), data([5, 5]))
        c(ok and "breaks a rule" in said and SAYS not in said, "one message, not two, if another rule stops the start", said)

        ok, said = refused(plain, data([5, 6, 5], unique=False))
        c(ok and "rows 1 and 3 of `T` have the same `n` (5), and the column is `unique`" in said, "a column that is `unique` only now", said)
        ok, said = refused(build(TABLE.replace("big", "int")), data([5, 5], type="int"))
        c(ok and "rows 1 and 2 of `T` have the same `n` (5), and the column is `unique`" in said, "a type that was always compared", said)
        got, rows, said = start(build("table T { p: (int?, int) unique, n: int = 0, note: str }\n", "p=(n, n)"), data_renamed(data, [[1, 2], [1, 2], [None, 2]], "p", "(int?, int)"))
        c(rows is not None and len(rows) == 3 and "rows 1 and 2 of `T` have the same `p` ((1, 2))" in said and SAYS in said, "a tuple with an optional value", (rows, said))
        got, rows, said = start(build("table T { p: (str?, big) unique, n: int = 0, note: str }\nmigrate \"m\" (row: T) { if row.id > 2 { row.p = (\"b\", big(row.id)) } else { row.p = (\"a\" + \"b\", big(1)) } }\n", 'p=("a", n)'),
                                data_renamed(data, [["ab", 1], ["ab", 1], ["ab", 1], ["ab", 1]], "p", "(str?, big)"))
        c(rows is not None and len(rows) == 4 and "rows 1 and 2 of `T` have the same `p` (('ab', 1))" in said and "rows 1 and 3" not in said, "a value in blocks of its own", (rows, said))
        got, rows, said = start(build("table T { l: [int], n: int = 0, note: str }\n", "l=[n]"), data_renamed(data, [[1], [1]], "l", "[int]"))
        c(rows == [(1, 0), (2, 0)], "a list that was `unique`, which the compiler refuses now, loses the word", (rows, said))
        both = "table T { n: big, note: str, unique(n, note) }\n"
        ok, said = refused(build(both), data([5, 5], unique=False))
        c(ok and "have the same `n, note` (5, \"x\")" in said, "unique(n, note)", said)
    c.done()


def data_renamed(data, values, name="m", type="big"):
    d = data(values, type=type); f = Path(d, "tables.jsonl")
    f.write_text(f.read_text().replace('"n"', f'"{name}"'))
    return d


main()
