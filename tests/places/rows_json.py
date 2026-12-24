"""Changes of rows with parse_json, with and without a stored wrong row.   rows_json.py NEW OLD [--release] [-v]   (two packages; OLD does not check rules in sets, tuples and enums)"""
import http.client, json, os, socket, subprocess, sys, tempfile, time
v = "-v" in sys.argv; Z = r'''type Role = str("admin" | "member")
type Small = int(1..3)
type Few = [int](1..2)
enum K { V(n: Small), W(rs: {Role}), N }
struct Box { roles: {Role} = {}, n: Small = 1, k: K = N, l: [{Small}] = [], two: (Small, str) = (1, "") }
table T {
    name: str(1..5)
    small: Small = 1
    few: Few = [1]
    roles: {Role} = {}
    two: (Small, str) = (1, "")
    k: K = N
    ks: [K] = []
    box: Box = Box()
    boxes: [Box] = []
    m: {str: {Role}} = {}
    mk: {str: [Small]} = {}
    o: {Small}? = none
    ob: Box? = none
}
fn j(s: str) -> str { return s }
route POST "/add" (name: str) { T.add(name=name) }
route POST "/bad" (name: str) {
    let r: {str} = {"boss"}
    T.add(name=name, roles=r, two=(9, "x"))
}
route GET "/rows" -> str { return "\n".join([str(t) for t in T]) }
route POST "/do/{what}/{id}" (what: str, id: int, body: str) -> str {
    let t = T.get(id)!
    match what {
        "small" => { t.small = parse_json(body) }
        "few" => { t.few = parse_json(body) }
        "few.append" => { t.few.append(parse_json(body)) }
        "roles" => { t.roles = parse_json(body) }
        "roles.add" => { t.roles.add(parse_json(body)) }
        "roles|=" => { t.roles |= parse_json(body) }
        "two" => { t.two = parse_json(body) }
        "k" => { t.k = parse_json(body) }
        "ks" => { t.ks = parse_json(body) }
        "ks.append" => { t.ks.append(parse_json(body)) }
        "box" => { t.box = parse_json(body) }
        "box.roles" => { t.box.roles = parse_json(body) }
        "box.roles.add" => { t.box.roles.add(parse_json(body)) }
        "box.n" => { t.box.n = parse_json(body) }
        "box.k" => { t.box.k = parse_json(body) }
        "box.l.append" => { t.box.l.append(parse_json(body)) }
        "box.two" => { t.box.two = parse_json(body) }
        "boxes" => { t.boxes = parse_json(body) }
        "boxes.append" => { t.boxes.append(parse_json(body)) }
        "boxes[0].n" => { t.boxes[0].n = parse_json(body) }
        "boxes[0].roles.add" => { t.boxes[0].roles.add(parse_json(body)) }
        "m[a]" => { t.m["a"] = parse_json(body) }
        "m[a].add" => { t.m["a"].add(parse_json(body)) }
        "m.set" => { t.m.setdefault("q", parse_json(body)) }
        "mk[a]" => { t.mk["a"] = parse_json(body) }
        "mk[a].append" => { t.mk["a"].append(parse_json(body)) }
        "o" => { t.o = parse_json(body) }
        "ob" => { t.ob = parse_json(body) }
        "plain.roles" => {
            let s: {str} = parse_json(body)
            t.roles = s
        }
        "plain.box" => {
            let s: {str} = parse_json(body)
            t.box = Box(s)
        }
        "plain.k" => {
            let n: int = parse_json(body)
            t.k = K.V(n)
        }
        "plain.small" => {
            let n: int = parse_json(body)
            t.small = n
        }
        "plain.box.n" => {
            let n: int = parse_json(body)
            t.box.n = n
        }
        "add.roles" => { T.add(name="n", roles=parse_json(body)) }
        "add.k" => { T.add(name="n", k=parse_json(body)) }
        "add.box" => { T.add(name="n", box=parse_json(body)) }
        "add.small" => { T.add(name="n", small=parse_json(body)) }
        "add.plain" => {
            let s: {str} = parse_json(body)
            T.add(name="n", roles=s)
        }
        "add.copy" => { T.add(name="n", roles=t.roles, two=t.two) }
        _ => fail(404, what)
    }
    return "done"
}
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''
def build(p, n, text, rel):
    f = f"{tempfile.mkdtemp()}/{n}"; open(f + ".zepto", "w").write(text); subprocess.run([p + "/bin/zepto", "build"] + ["--release"] * rel + [f + ".zepto", "-o", f], check=True); return f
new, old = build(sys.argv[1], "new", Z, "--release" in sys.argv), build(sys.argv[2], "old", Z.replace("two: (Small, str)", "two: (int, str)"), False)
class S:
    def __init__(self, exe, d):
        s = socket.socket(); s.bind(("127.0.0.1", 0)); self.port = s.getsockname()[1]; s.close(); self.p = subprocess.Popen([exe, str(self.port), d], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        for _ in range(1500):
            if self.p.poll() is not None: raise SystemExit("ENDED " + self.p.stderr.read().decode()[-600:])
            try: socket.create_connection(("127.0.0.1", self.port), 1).close(); break
            except OSError: time.sleep(.01)
    def __call__(self, m, path, body=None):
        c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=10); c.request(m, path, body, {"Content-Type": "text/plain" if "/do/" in path else "application/json"}); r = c.getresponse(); return r.status, r.read().decode()
    def end(self): self.p.terminate(); self.p.wait()
B = '{"roles": ["boss"]}'
# what, a right value, wrong values; "new": a rule that is new, so a plain value of it may pass while a wrong row is stored
C = [("small", "2", ["9"]), ("few", "[1]", ["[1, 2, 3]", "[]"]), ("few.append", "2", ["9"]), ("roles", '["admin"]', ['["boss"]', '["admin", "boss"]']), ("roles.add", '"member"', ['"boss"']), ("roles|=", '["member"]', ['["boss"]']),
 ("two", '[2, "x"]', ['[9, "x"]']), ("k", '{"V": {"n": 2}}', ['{"V": {"n": 9}}', '{"W": {"rs": ["boss"]}}']), ("ks", '[{"V": {"n": 2}}]', ['[{"V": {"n": 9}}]', '[{"V": {"n": 1}}, {"W": {"rs": ["boss"]}}]']), ("ks.append", '{"V": {"n": 2}}', ['{"V": {"n": 9}}']),
 ("box", '{"roles": ["admin"], "n": 2}', [B, '{"n": 9}', '{"l": [[1], [9]]}', '{"two": [9, "x"]}', '{"k": {"V": {"n": 9}}}']), ("box.roles", '["admin"]', ['["boss"]']), ("box.roles.add", '"member"', ['"boss"']), ("box.n", "2", ["9"]), ("box.k", '{"V": {"n": 2}}', ['{"V": {"n": 9}}']),
 ("box.l.append", "[2]", ["[2, 9]"]), ("box.two", '[2, "x"]', ['[9, "x"]']), ("boxes", '[{"roles": ["admin"]}]', [f"[{B}]"]), ("boxes.append", '{"roles": ["admin"]}', [B, '{"n": 9}']), ("boxes[0].n", "2", ["9"]), ("boxes[0].roles.add", '"member"', ['"boss"']),
 ("m[a]", '["admin"]', ['["boss"]']), ("m[a].add", '"member"', ['"boss"']), ("m.set", '["admin"]', ['["boss"]']), ("mk[a]", "[2]", ["[9]"]), ("mk[a].append", "2", ["9"]), ("o", "[2]", ["[9]"]), ("ob", '{"n": 2}', [B, '{"n": 9}']),
 ("add.roles", '["admin"]', ['["boss"]']), ("add.k", '{"V": {"n": 2}}', ['{"V": {"n": 9}}']), ("add.box", '{"n": 2}', [B, '{"n": 9}']), ("add.small", "2", ["9"]), ("add.plain", '["admin"]', ['["boss"]']),
 ("plain.small", "2", ["9"]), ("plain.box.n", "2", ["9"])]
P = [("plain.roles", '["admin"]', '["boss"]'), ("plain.box", '["admin"]', '["boss"]'), ("plain.k", "2", "9")]
bad = n = 0; say = {}
def look(ok, *what):
    global bad, n
    n += 1; bad += not ok
    if not ok or v: print("  " if ok else "??", *what)
for wrong_row in (False, True):
    d = tempfile.mkdtemp(); s = S(old, d); s("POST", "/add?name=a"); s("POST", "/add?name=b")
    if wrong_row: r = s("POST", "/bad?name=w"); assert r[0] < 300, r
    was = s("GET", "/rows"); s.end(); f0 = open(d + "/tables.jsonl", "rb").read(); s = S(new, d); look(s("GET", "/rows") == was, "rows after the start", was, s("GET", "/rows"))
    s.end(); look(open(d + "/tables.jsonl", "rb").read() == f0, "the file has other bytes", wrong_row); s = S(new, d)
    for what, good, wrongs in C:
        r = s("POST", f"/do/{what}/1", good); look(r == (200, "done"), wrong_row, "right value", what, good, r)
        for w in wrongs:
            before = s("GET", "/rows"); r = s("POST", f"/do/{what}/1", w); say[what, w, wrong_row] = r; after = s("GET", "/rows")
            look(r[0] >= 400 and before == after, wrong_row, "wrong value", what, w, r, "" if before == after else "ROWS CHANGED")
    for what, good, w in P:
        r = s("POST", f"/do/{what}/1", good); look(r[0] == 200, wrong_row, what, good, r)
        r = s("POST", f"/do/{what}/1", w); look((r[0] == 200) == wrong_row, wrong_row, "plain wrong", what, w, r)
    if wrong_row:
        r = s("POST", "/do/small/3", "2"); look(r[0] == 200, "change of the wrong row", r); r = s("POST", "/do/roles.add/3", '"admin"'); look(r[0] == 200, "add to the wrong row", r)
        r = s("POST", "/do/roles.add/3", '"boss"'); look(r[0] >= 400, "wrong into the wrong row", r); r = s("POST", "/do/small/3", '9'); look(r[0] >= 400, "old rule in the wrong row", r); r = s("POST", "/do/add.copy/3", "0"); look(r[0] == 409, "copy of the wrong row", r)
    a = s("GET", "/rows"); s.end(); s = S(new, d); look(s("GET", "/rows") == a, "after a restart", a, s("GET", "/rows")); s.end()
for (what, w, wr), r in say.items():
    if wr and say[what, w, False] != r: bad += 1; print("another answer with a wrong row stored:", what, w, say[what, w, False], r)
print(f"{n} looks, {bad} bad")
if v:
    for (what, w, wr), r in say.items():
        if not wr: print(f"   {what:20} {w:36} {r[0]} {r[1]}")
sys.exit(1 if bad or not n else 0)
