"""One table with everything that a start has to forgive or to refuse: a `unique` column that older versions did not compare, rules in a set, a tuple or a part of
an enum that they did not check, and migrates. The old package writes the rows (its program has no rules: the file does not say which there are); a model here says
what every answer of the new one has to be.
usage: old_rows.py NEW OLD [--n 30] [--seed 1] [--release] [--rt RT.elf] [--show SEED]
--rt: a runtime of tests/test_runtime.sh for this system: fsync fails now and then, and the start with migrates is killed at every named point"""
import argparse, errno, http.client, json, os, random, socket, subprocess, sys, tempfile, time
KILLS = "planned migrating half-written written kept renamed".split()
# type of the column, right values (no two equal), values that break a rule
U = [("big", ["big(1)", "big(2)", "big(3) * 100000000000000000000", "big(-7)", "big(0)"], []),
     ("big?", ["big(1)", "big(2)", "big(4)", "big(-7)", "big(0)"], []),
     ("(int, big)", ["(1, big(1))", "(1, big(2))", "(2, big(1))", "(0, big(0))", "(3, big(9))"], []),
     ("(int?, str)", ["(1, \"a\")", "(none, \"a\")", "(1, \"\")", "(0, \"a\")", "(none, \"b\")"], []),
     ("(Small, big)", ["(1, big(1))", "(1, big(2))", "(2, big(1))", "(3, big(1))"], ["(9, big(1))", "(0, big(1))"]),
     ("(Role, int?)", ["(\"admin\", 1)", "(\"admin\", none)", "(\"member\", 1)"], ["(\"boss\", 1)", "(\"boss\", none)"]),
     ("Deep", ["Big(big(1))", "Big(big(2))", "Nil", "Two(1, big(1))"], ["Two(9, big(1))", "Two(8, big(2))"])]
R = [("{Role}", ["{\"admin\"}", "{\"member\"}", "{\"admin\", \"member\"}", "empty()"], ["{\"boss\"}", "{\"admin\", \"boss\"}"]),
     ("(Small, str)", ["(1, \"\")", "(3, \"x\")"], ["(0, \"\")", "(9, \"x\")"]),
     ("Kind", ["Plain", "Level(2)", "Roles({\"admin\"})", "Pair(1, \"x\")"], ["Level(9)", "Roles({\"boss\", \"admin\"})", "Pair(0, \"\")"]),
     ("Box", ["Box({\"admin\"}, (1, \"\"))", "Box(empty(), (2, \"x\"))"], ["Box({\"boss\"}, (1, \"\"))", "Box(empty(), (7, \"\"))"]),
     ("[Box]", ["[]", "[Box({\"admin\"}, (1, \"\"))]"], ["[Box({\"boss\"}, (1, \"\"))]", "[Box(empty(), (1, \"\")), Box(empty(), (9, \"\"))]"]),
     ("{Role}?", ["none", "{\"admin\"}"], ["{\"boss\"}"]), ("{str: {Role}}", ["{\"a\": {\"admin\"}}", "{\"b\": empty()}"], ["{\"a\": {\"boss\"}}"])]
RULES = 'type Role = str("admin" | "member")\ntype Small = int(1..3)\n'; LOOSE = "type Role = str\ntype Small = int\n"
class Model:
    def __init__(self, seed):
        r = self.r = random.Random(seed); self.u, self.ug, self.uw = r.choice(U); self.t, self.g, self.w = r.choice(R)
        self.us = self.ug + self.uw; self.rs = self.g + self.w; self.rows = {}; self.next = 1; self.form = r.random() < .8; self.lax = False
    def wrongu(self, i): return i >= len(self.ug)
    def wrongr(self, j): return j >= len(self.g)
    def wrong(self): return any(self.wrongu(x[0]) or self.wrongr(x[1]) for x in self.rows.values())
    def pairs(self): v = [x[0] for x in self.rows.values()]; return len(set(v)) < len(v)
    def taken(self, i, but=0): return any(x[0] == i for k, x in self.rows.items() if k != but)
    def text(self, rules, migrates="", more=""):
        return f"""{rules}enum Kind {{ Plain, Level(n: Small), Pair(a: Small, b: str), Roles(of: {{Role}}) }}
enum Deep {{ Nil, Big(b: big), Two(n: Small, b: big) }}
struct Box {{ roles: {{Role}}, at: (Small, str) }}
fn empty() -> {{Role}} {{ return set() }}
fn us() -> [{self.u}] {{ return [{', '.join(self.us)}] }}
fn rs() -> [{self.t}] {{ return [{', '.join(self.rs)}] }}
fn un(v: {self.u}) -> int {{
    for i, x in enumerate(us()) {{ if x == v {{ return i }} }}
    return -1
}}
fn rn(v: {self.t}) -> int {{
    for i, x in enumerate(rs()) {{ if str(x) == str(v) {{ return i }} }}  # structs are the same only if they are the same one
    return -1
}}
table T {{ u: {self.u} unique, r: {self.t}, note: int = 0{more} }}
struct Body {{ r: {self.t} }}
{migrates}
fn row(id: int) -> T {{ return T.get(id) ?? fail(404, "no row") }}
route POST "/add/{{i}}/{{j}}" (i: int, j: int) -> int {{ return T.add(u=us()[i], r=rs()[j]{', more="new"' if more else ''}).id }}
route POST "/out/{{i}}" (i: int, body: Body) -> int {{ return T.add(u=us()[i], r=body.r{', more="new"' if more else ''}).id }}
route POST "/into/{{id}}" (id: int, body: Body) -> int {{
    row(id).r = body.r
    return id
}}
route GET "/json/{{j}}" (j: int) -> Body {{ return Body(rs()[j]) }}
route POST "/setu/{{id}}/{{i}}" (id: int, i: int) -> int {{
    row(id).u = us()[i]
    return id
}}
route POST "/setr/{{id}}/{{j}}" (id: int, j: int) -> int {{
    row(id).r = rs()[j]
    return id
}}
route POST "/both/{{id}}/{{i}}/{{j}}" (id: int, i: int, j: int) -> int {{
    let t = row(id)
    t.note += 1
    t.u, t.r = us()[i], rs()[j]
    return id
}}
route POST "/note/{{id}}" (id: int) -> int {{
    row(id).note += 1
    return id
}}
route POST "/undo/{{id}}/{{i}}/{{j}}" (id: int, i: int, j: int) -> int {{
    let t = row(id)
    try {{ t.r = rs()[j] }} catch e {{ }}
    try {{ t.u = us()[i] }} catch e {{ }}
    t.delete()
    fail(418, "back")
}}
route POST "/delete/{{id}}" (id: int) -> int {{
    row(id).delete()
    return id
}}
route GET "/rows" () -> str {{ return " ".join([f"{{t.id}}:{{un(t.u)}}:{{rn(t.r)}}:{{t.note}}{':{t.more}' if more else ''}" for t in T]) }}
fn main() {{ serve(port=int(args()[0]), data=args()[1]) }}
"""
    def show(self, more): return " ".join(f"{k}:{x[0]}:{x[1]}:{x[2]}" + (f":{x[3]}" if more else "") for k, x in sorted(self.rows.items()))
    def migrates(self):
        """Some migrates and what they do to the rows here; None if the program must not start"""
        r = self.r; z = []; rows = {k: list(x) + [""] for k, x in self.rows.items()}; stop = False; new = self.next; old = {k: x for k, x in rows.items()}  # a migrate for each row runs for the rows that were stored, not for those that another one adds
        k = [r.choice(["fill", "fill", "fillonce"])] + r.sample(["note", "fix", "one", "back", "taken", "wrong", "add", "notes", "rulefail", "swap"], r.choice([0, 1, 2, 3])); r.shuffle(k)
        def pair():  # `unique` is looked at after every migrate: only those rows may be equal that were it in the old file, with that value
            by = {}
            for i, x in rows.items(): by.setdefault(x[0], []).append(i)
            return any(len(ids) > 1 and not all(i in self.rows and self.rows[i][0] == v for i in ids) for v, ids in by.items())
        for n, m in enumerate(k):
            stop = stop or pair()
            q = f'migrate "{m} {n}" '
            if m == "fill": z.append(q + '(row: T) { row.more = "m" + str(row.id) }'); [x.__setitem__(3, f"m{i}") for i, x in old.items()]
            if m == "fillonce": z.append(q + '{ for t in T { t.more = "o" } }'); [x.__setitem__(3, "o") for x in rows.values()]
            if m == "note": z.append(q + "(row: T) { row.note += 100 }"); [x.__setitem__(2, x[2] + 100) for x in old.values()]
            if m == "notes": z.append(q + "{ for t in T.all() { t.note += t.id } }"); [x.__setitem__(2, x[2] + i) for i, x in rows.items()]
            if m == "fix":
                z.append(q + f"(row: T) {{ if rn(row.r) >= {len(self.g)} {{ row.r = rs()[0] }} }}"); [x.__setitem__(1, 0) for x in old.values() if self.wrongr(x[1])]
            if m == "one":  # of equal rows only the first one stays
                z.append(q + "{ for t in T { if any([o.id < t.id and o.u == t.u for o in T]) { t.delete() } } }"); had = set()
                for i in sorted(rows):
                    if rows[i][0] in had: del rows[i]
                    else: had.add(rows[i][0])
            if m == "back":  # changes a value and gives it back: an old pair may stay
                z.append(q + "(row: T) {\n    let was = row.u\n    row.u = us()[0]\n    row.u = was\n}")
            if m == "swap":  # the values of two rows change places
                z.append(q + "{\n    let l = T.all()\n    if len(l) > 1 {\n        let was = l[0].u\n        l[0].u = l[len(l) - 1].u\n        l[len(l) - 1].u = was\n    }\n}")
                if len(rows) > 1: a, b = min(rows), max(rows); rows[a][0], rows[b][0] = rows[b][0], rows[a][0]
            if m == "taken":  # a value that another row has
                i = r.randrange(len(self.ug)); z.append(q + f"{{\n    let l = T.all()\n    if len(l) > 0 {{ l[0].u = us()[{i}] }}\n}}")
                if rows: rows[min(rows)][0] = i
            if m == "add":
                i = r.randrange(len(self.ug)); z.append(q + f'{{ T.add(u=us()[{i}], r=rs()[0], more="a") }}'); rows[new] = [i, 0, 0, "a"]; new += 1
            if m in ("wrong", "rulefail"):  # rules are not checked while migrates run, and what older versions did not check may stay (KNOWN-ISSUES, Data)
                add = f'T.add(u=us()[0], r=rs()[{len(self.g)}], more="w")'; z.append(q + ("{ " + add + " }" if m == "wrong" else f'{{\n    try {{ {add} }} catch e {{ print("caught") }}\n}}')); rows[new] = [0, len(self.g), 0, "w"]; new += 1
        if not old: return "\n".join(z), k, {}, self.next  # none runs without a stored row
        return "\n".join(z), k, None if stop or pair() else rows, new
class S:
    def __init__(self, exe, d, kill=""):
        self.flag = d + ".flag"; self.c = None; s = socket.socket(); s.bind(("127.0.0.1", 0)); self.port = s.getsockname()[1]; s.close(); self.log = open(d + ".log", "w+")
        self.p = subprocess.Popen([exe, str(self.port), d], stdout=self.log, stderr=self.log, env=dict(os.environ, ZEPTO_TEST_FSYNC=self.flag, ZEPTO_TEST_KILL=kill)); self.up = False
        for _ in range(4000):
            if self.p.poll() is not None: return
            try: socket.create_connection(("127.0.0.1", self.port), 1).close(); self.up = True; return
            except OSError as e: time.sleep(1 if e.errno == errno.EADDRNOTAVAIL else .005)
    def __call__(self, path, m="POST", body=None):
        while not self.c:
            self.c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=20)
            try: self.c.connect()
            except OSError as e:
                if e.errno != errno.EADDRNOTAVAIL: raise
                self.c = None; time.sleep(1)
        self.c.request(m, path, body, {"Content-Type": "application/json"} if body else {}); r = self.c.getresponse(); return r.status, r.read().decode()
    def said(self): self.log.seek(0); return self.log.read()
    def end(self): self.p.terminate(); self.p.wait(); return self.said()
N = {}
def count(*k): N[" ".join(map(str, k))] = N.get(" ".join(map(str, k)), 0) + 1
def one(new, old, seed, rel, rt):
    m = Model(seed); r = m.r; d = tempfile.mkdtemp()
    def build(pk, n, text, *f):
        open(f"{d}/{n}.zepto", "w").write(text); b = subprocess.run([pk + "/bin/zepto", "build", *f, f"{d}/{n}.zepto", "-o", f"{d}/{n}"], capture_output=True, text=True, env=dict(os.environ, ZEPTO_RT=os.path.abspath(rt)) if rt and pk == new else None)
        return "" if b.returncode == 0 else (b.stdout + b.stderr).strip()[:400]
    e = build(old, "old", m.text(LOOSE)) or build(new, "new", m.text(RULES), *rel)
    if e: return "BUILD", e
    s = S(d + "/old", d + "/data")
    if not s.up: return "BUILD", "the old one does not start " + s.said()
    J = [s(f"/json/{j}", "GET")[1] for j in range(len(m.rs))]
    for _ in range(r.choice([4, 8, 12])):
        i = r.randrange(len(m.us)); j = r.randrange(len(m.rs)) if r.random() < .5 else r.randrange(len(m.g)); st, t = s(f"/add/{i}/{j}")
        if st == 200: m.rows[m.next] = [i, j, 0]; m.next += 1
        elif "already taken" not in t: return "BUILD", f"the old one: {st} {t}"
    if s("/rows", "GET")[1] != m.show(0): return "BUILD", f"the old one has other rows\n   is: {s('/rows', 'GET')[1]}\n   should be: {m.show(0)}"
    s.end(); data = d + "/data/tables.jsonl"; more = 0
    def start(exe):
        pairs, wrong = m.pairs(), m.wrong(); count("start", exe[:4], "pairs" * pairs, "wrong rows" * wrong)
        s = S(f"{d}/{exe}", d + "/data")
        if not s.up: return s, f"does not start ({exe}): {s.said()[:500]}\n{m.show(more)}"
        now = s("/rows", "GET")[1]
        if now != m.show(more): return s, f"after the start of {exe}\n   is: {now}\n   should be: {m.show(more)}"
        if pairs != ("did not compare such values" in s.said()): return s, f"equal values: {pairs}, but it said {s.said()[:300]!r}"
        m.lax = wrong; return s, ""
    def work(s, steps):
        for _ in range(steps):
            k = r.random(); id = r.choice(list(m.rows) or [1]) if r.random() < .93 else 77; i = r.randrange(len(m.us)); j = r.randrange(len(m.rs)); x = m.rows.get(id); want = None; then = None; body = None
            wu, wr = m.wrongu(i), m.wrongr(j)
            if k < .15: path = f"/add/{i}/{j}"; ok = not (wu or wr or m.taken(i)); then = lambda: (m.rows.__setitem__(m.next, [i, j, 0] + ["new"] * more), setattr(m, "next", m.next + 1))
            elif k < .25: path, body = f"/out/{i}", J[j]; ok = not (wu or wr or m.taken(i)); want = 400 if wr else None; then = lambda: (m.rows.__setitem__(m.next, [i, j, 0] + ["new"] * more), setattr(m, "next", m.next + 1))
            elif k < .33: path, body = f"/into/{id}", J[j]; ok = not wr; want = 400 if wr else None; then = lambda: x.__setitem__(1, j)
            elif k < .5: path = f"/setu/{id}/{i}"; ok = x and (not m.taken(i, id) or x[0] == i) and (not wu or m.lax); then = lambda: x.__setitem__(0, i)
            elif k < .65: path = f"/setr/{id}/{j}"; ok = not wr or m.lax; then = lambda: x.__setitem__(1, j)
            elif k < .75: path = f"/both/{id}/{i}/{j}"; ok = x and (not m.taken(i, id) or x[0] == i) and (not (wu or wr) or m.lax); then = lambda: (x.__setitem__(0, i), x.__setitem__(1, j), x.__setitem__(2, x[2] + 1))
            elif k < .85: path = f"/note/{id}"; ok = True; then = lambda: x.__setitem__(2, x[2] + 1)
            elif k < .92: path = f"/undo/{id}/{i}/{j}"; ok = False; want = 418
            else: path = f"/delete/{id}"; ok = True; then = lambda: m.rows.__delitem__(id)
            new_row = path[1:4] in ("add", "out")
            if not x and not new_row: ok = False; want = 400 if want == 400 else 404
            before = m.show(more); fails = rt and r.random() < .3
            if fails: open(s.flag, "w").write("1")
            st, t = s(path, body=body)
            if fails:
                if os.path.exists(s.flag): os.remove(s.flag)
                else:  # the change is gone; whether changes are checked for the new rules is decided at the start only
                    count("fsync failed", st)
                    if st != 500 or not ok: return f"fsync failed at {path}: {st} {t[:200]}, should be allowed: {bool(ok)}"
                    if s("/rows", "GET")[1] != before: return f"fsync failed at {path}, the rows are others\n   is: {s('/rows', 'GET')[1]}\n   should be: {before}"
                    continue
            if ok: then()
            else: want = want or 409
            now = s("/rows", "GET")[1]; count(path.split("/")[1], st)
            if st != (200 if ok else want) or now != m.show(more): return f"{path} {body or ''}: {st} {t[:200]}, should be {200 if ok else want}; wrong rows are {'' if m.lax else 'not '}let through\n   was: {before}\n   is: {now}\n   should be: {m.show(more)}"
        return ""
    def long(s):  # so many changes that the next start writes the file anew
        if r.random() < .8 or not m.rows: return
        id = min(m.rows); count("much history")
        for _ in range(1200): s(f"/note/{id}")
        m.rows[id][2] += 1200
    for n in range(2):
        s, e = start("new")
        if e: return "BAD", e
        e = work(s, 30); long(s); s.end()
        if e: return "BAD", e + s.said()[-300:]
    for tries in range(6):
        text, kinds, rows, nxt = m.migrates(); z = m.text(RULES, text, ", more: str"); e = build(new, "new2", z, *rel)
        if e: return "BUILD", e + "\n" + text
        file = open(data, "rb").read()
        if rows is not None: break
        s = S(d + "/new2", d + "/data"); count("start that must fail")
        if s.up: g = s("/rows", "GET")[1]; s.end(); return "BAD", f"starts, but must not: {kinds}\n   before: {m.show(0)}\n   is: {g}\n{text}\n{s.said()[:300]}"
        if open(data, "rb").read() != file: return "BAD", f"does not start, but the file has changed: {kinds}"
    else: return "right, only starts that must fail", 0
    for k in KILLS if rt else []:
        s = S(d + "/new2", d + "/data", k); count("killed", k, s.p.poll())
        if s.up: s.end()
    m.rows, m.next, more = rows, nxt, 1
    for n in range(3):
        s, e = start("new2")
        if e: return "BAD", f"{kinds}\n{e}\n{text}"
        e = work(s, 30); long(s); s.end()
        if e: return "BAD", f"{kinds} {e} {s.said()[-300:]}"
    return "right", 0
if __name__ == "__main__":
    o = argparse.ArgumentParser(); o.add_argument("new"); o.add_argument("old"); o.add_argument("--n", type=int, default=30); o.add_argument("--seed", type=int, default=1); o.add_argument("--release", action="store_true"); o.add_argument("--rt"); o.add_argument("--show", type=int); a = o.parse_args()
    if a.show is not None: print(Model(a.show).text(RULES)); sys.exit()
    c = {}
    for s in range(a.seed, a.seed + a.n):
        k, t = one(a.new, a.old, s, ["--release"] * a.release, a.rt); c[k] = c.get(k, 0) + 1
        if k in ("BAD", "BUILD"): print(f"== seed {s} {k} {Model(s).u} {Model(s).t}: {t}", flush=True)
    print(f"{os.path.basename(a.new)} seeds {a.seed}..{a.seed + a.n - 1}: " + ", ".join(f"{n} {k}" for k, n in sorted(c.items()))); print("  ", ", ".join(f"{k}: {n}" for k, n in sorted(N.items())))
    sys.exit(1 if set(c) & {"BAD", "BUILD"} or not c.get("right") else 0)
