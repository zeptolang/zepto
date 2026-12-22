"""A service starts on the data that it has written itself.

    python3 tests/web/test_own_data.py path/to/zepto

- unique(a, b) compares values, not their texts: variants of an enum, optional values, text with quotes;
  real pairs are still found, and the message shows the values as a program prints them;
- rows without a stored value get a default of their own, also when the default is a global list;
- a migrate may read a column through `x: Json`;
- a row with id 0 (made by hand) that breaks a rule is refused like any other;
- when the disk takes neither the lines nor the cut, the lost lines are not read back (this one needs the
  runtime of tests/test_runtime.sh, ZEPTO_TEST_RT).
"""
import json, os, re, subprocess, tempfile
from hunt_lib import Checks, args, hooks
from webtest import Server

END = '\nroute GET "/health" -> str { return "ok" }\nfn main() { serve(port=int(args()[0]), data=args()[1]) }\n'
PAIRS = '''enum Side { Left, Right }
table Vote { user: int, side: Side, UNIQUE }
table Seat { row: int?, name: str?, UNIQUE2 }
route GET "/fill" -> str {
    Vote.add(user=1, side=Left)
    Vote.add(user=1, side=Right)
    Vote.add(user=11, side=Left)
    Seat.add(row=1, name=none)
    Seat.add(row=none, name=none)
    Seat.add(row=1, name="none")
    Seat.add(row=1, name="a\\", \\"b")
    Seat.add(row=none, name="1")
    return "ok"
}
route GET "/same" -> str {
    Vote.add(user=1, side=Left)
    return "ok"
}
route GET "/n" -> str { return f"{len(Vote.all())} {len(Seat.all())}" }
'''
WITH = PAIRS.replace("UNIQUE2", "unique(row, name)").replace("UNIQUE", "unique(user, side)")
WITHOUT = PAIRS.replace(", UNIQUE2", "").replace(", UNIQUE", "")

T1 = 'table T { n: int }\nroute GET "/fill" -> str {\n    T.add(n=1)\n    T.add(n=2)\n    return "ok"\n}\n'
T2 = '''struct Deep { n: int, tags: [int] = DEF }
let DEF = [1]
table T { n: int, tags: [int] = DEF, by: {str: [int]} = {"a": DEF} }
route GET "/go" -> str {
    T.get(1)!.tags.append(9)
    T.get(1)!.by["a"].append(8)
    return "ok"
}
route GET "/see" -> str { return f"{T.get(1)!.tags} {T.get(2)!.tags} {T.get(1)!.by} {T.get(2)!.by} {DEF}" }
route POST "/deep" (body: Deep) -> str {
    body.tags.append(7)
    return f"{body.tags} {DEF}"
}
'''
J1 = 'table P { tags: [int] }\nroute GET "/fill" -> str {\n    P.add(tags=[1, 2])\n    return "ok"\n}\n'
J2 = '''struct OldP { tags: Json }
table P { count: int }
migrate "count" (row: P, old: OldP) {
    match old.tags {
        JList(items) => { row.count = len(items) }
        _ => { row.count = -1 }
    }
}
route GET "/see" -> str { return str(P.get(1)!.count) }
'''
RULE = 'table R { n: int(1..9) }\nroute GET "/fill" -> str {\n    R.add(n=5)\n    return "ok"\n}\n'
NESTED = '''struct Addr { street: str, floor: int(0..50) }
struct Room { name: str(1..), size: int(1..) }
table Home { name: str, addr: Addr, rooms: [Room] = [], spare: Addr? = none, data: Json = JNull }
route GET "/add" -> str {
    Home.add(name="a", addr=Addr(street="x", floor=3), rooms=[Room(name="k", size=4)])
    return "ok"
}
route GET "/floor" -> str {
    Home.get(1)!.addr.floor = 99
    return "changed"
}
route GET "/room" -> str {
    Home.get(1)!.rooms.append(Room(name="", size=2))
    return "changed"
}
route GET "/spare" -> str {
    Home.get(1)!.spare = Addr(street="y", floor=-1)
    return "changed"
}
route GET "/new" -> str {
    Home.add(name="b", addr=Addr(street="x", floor=51))
    return "changed"
}
route POST "/data" (body: Json) -> str {
    Home.get(1)!.data = body
    return "stored"
}
route GET "/see" -> str {
    let h = Home.get(1)!
    return f"{len(Home.all())} {h.addr.floor} {len(h.rooms)} {h.spare == none}"
}
'''
LOST = 'table L { name: str }\nroute GET "/add/{name}" (name: str) -> str {\n    L.add(name=name)\n    return "ok"\n}\nroute GET "/see" -> str { return ",".join([l.name for l in L.all()]) }\n'


def main():
    zepto, _ = args()
    zepto = os.path.abspath(zepto)
    c = Checks("test_own_data")
    with tempfile.TemporaryDirectory() as d:
        os.environ["ZEPTO_TEST_FSYNC"] = flag = f"{d}/fail"

        def build(name, src, env=None):
            open(f"{d}/{name}.zepto", "w").write(src + END)
            r = subprocess.run([zepto, "build", f"{d}/{name}.zepto", "-o", f"{d}/{name}"], capture_output=True, text=True, env=env)
            assert r.returncode == 0, r.stderr
            return f"{d}/{name}"

        def refused(binary, data):
            try:
                p = subprocess.run([binary, "0", data], capture_output=True, text=True, timeout=5)
            except subprocess.TimeoutExpired:
                return 0, "it started"
            return p.returncode, p.stderr

        def again(s, binary, path):
            """Restarts s with another program on the same data; the answer, or why it did not start."""
            s.stop()
            s2 = Server([binary])
            s2.dir = s.dir
            try:
                return s2, s2.start().get(path).text
            except Exception as e:
                return s2, f"did not start: {e} {s2.output()[-400:]}"

        with_, without = build("with", WITH), build("without", WITHOUT)
        s = Server([with_]).start()
        c(s.get("/fill").text == "ok", "different values are accepted")
        s, got = again(s, with_, "/n")
        c(got == "3 5", "the same data is accepted at the start", got)
        s, got = again(s, without, "/same")
        c(got == "ok", "a real pair, stored by a program without unique", got)
        s.stop()
        code, err = refused(with_, s.dir)
        c(code != 0 and "rows 1 and 4 of `Vote` have the same `user, side` (1, Left)" in err, "a real pair is found and shown", err)

        s = Server([build("t1", T1)]).start()
        s.get("/fill")
        t2 = build("t2", T2)
        s, got = again(s, t2, "/go")
        c(got == "ok", "new columns with a global default", got)
        want = "[1, 9] [1] {'a': [1, 8]} {'a': [1]} [1]"
        got = s.get("/see").text.replace('"', "'")
        c(got == want, "every row has a list of its own", got)
        got = [s.post("/deep", json={"n": 1}).text for _ in range(2)]
        c(got == ["[1, 7] [1]"] * 2, "so has every request", got)
        s, got = again(s, t2, "/see")
        c(got.replace('"', "'") == want, "the file says the same", got)
        s.stop()

        s = Server([build("j1", J1)]).start()
        s.get("/fill")
        s, got = again(s, build("j2", J2), "/see")
        c(got == "2", "a migrate reads a column as Json", got)
        s.stop()

        rule = build("rule", RULE)
        s = Server([rule]).start()
        s.get("/fill")
        s.stop()
        p = f"{s.dir}/tables.jsonl"
        lines = open(p).read().splitlines()
        at, row = next((i, l) for i, l in enumerate(lines) if '"n"' in l and i > 0)
        c(re.search(r'"id": ?1\b', row) and re.search(r'"n": ?5\b', row), "the row as it is stored", row)
        for id_ in (1, 0):
            bad = re.sub(r'("id": ?)1', rf"\g<1>{id_}", row)
            bad = re.sub(r'("n": ?)5', r"\g<1>77", bad)
            open(p, "w").write("\n".join(lines[:at] + [bad]) + "\n")
            code, err = refused(rule, s.dir)
            c(code != 0 and f"row {id_} of `R` breaks a rule" in err, f"row {id_} that breaks a rule is refused", (code, err, bad))

        nested = build("nested", NESTED)
        s = Server([nested]).start()
        s.get("/add")
        for path, field in (("/floor", "addr.floor"), ("/room", "rooms[1].name"), ("/spare", "spare.floor"), ("/new", "addr.floor")):
            r = s.get(path)
            c(r.status == 409 and field in r.text, f"a broken rule inside a column is refused: {path}", (r.status, r.text))
        for depth, want in ((9990, 200), (10500, 400)):
            r = s.post("/data", data=("[" * depth + "]" * depth).encode(), headers={"Content-Type": "application/json"})
            c(r.status == want, f"Json nested {depth} deep", (r.status, r.text[:200]))
        s, got = again(s, nested, "/see")
        c(got == "1 3 1 true", "the service starts again on what it stored", got)
        s.stop()

        hooked = hooks()
        if hooked:
            os.environ["ZEPTO_TEST_CUT"] = "1"
            s = Server([build("lost", LOST, hooked)]).start()
            c(s.get("/add/kept").status == 200, "a row that is stored")
            open(flag, "w").close()
            c(s.get("/add/lost").status == 0, "a row that the disk does not take and does not give back: no answer")
            c('"lost"' in open(f"{s.dir}/tables.jsonl").read(), "its line stands in the file still: the runtime obeys ZEPTO_TEST_CUT")
            got = s.get("/see").text
            c(got == "kept", "the lost row is not read back, though its line could not be cut off", got)
            s.close()
    c.done()


main()
