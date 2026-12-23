"""Folders with equal values in a `unique` column, written by an older package that did not compare them, opened by a new one.
usage: uniques_old.py NEW OLD [--n 30] [--seed 1] [--release] [--pairs] [--rt RT.elf]    --pairs: unique(p, q) in place of the column
--rt: a runtime of tests/test_runtime.sh for this system: fsync fails now and then (the change must be gone), and the start that changes the file is killed at every named point
The new program must start, name the rows, keep them, and let no new equal value in. What is equal says `==` in the program itself."""
import argparse, errno, http.client, os, random, socket, subprocess, sys, tempfile, time
import uniques
RT = None; KILLS = "planned migrating half-written written kept renamed".split()
def program(seed, pairs):
    m = uniques.Make(seed, nan=False); r = random.Random(seed)
    late = lambda t: "big" in t or ("?" in t and "(" in t)
    while True:
        m.enums = []; a, q = m.type(), m.type(1)
        if pairs and "?" in a and "(" in a and "big" not in a + q + str(m.enums) or not pairs and (late(a) or r.random() < .1): break
    if not pairs: q = "int"
    vals = lambda t, n: "[" + ", ".join(m.value(t) for _ in range(n)) + "]"; z = []; qs = vals(q, 5) if pairs else "[" + ", ".join(map(str, range(40))) + "]"
    for i, vs in enumerate(m.enums): z.append(f"enum E{i} {{ " + ", ".join(v + ("(" + ", ".join(f"x{j}: {t}" for j, t in enumerate(ps)) + ")" if ps else "") for v, ps in vs) + " }")
    n = 24; z.append(f"table T {{ a: {a}{'' if pairs else ' unique'}, q: {q}, note: int = 0{', unique(a, q)' if pairs else ''} }}")
    same = "(v == r.a and w == r.q)" if pairs else "v == r.a"
    z.append(f"""fn nan() -> float {{ return inf() - inf() }}
fn inf() -> float {{ return 1e308 * 10.0 }}
fn as() -> [{a}] {{ return {vals(a, n)} }}
fn qs() -> [{q}] {{ return {qs} }}
fn eq(r: T, i: int) -> bool {{
    let v = as()[i % {n}]
    let w = qs()[i % len(qs())]
    return {same}
}}
route POST "/add/{{i}}" (i: int) -> str {{
    let free = not any([eq(r, i) for r in T])
    let got = true
    try {{ T.add(a=as()[i % {n}], q=qs()[i % len(qs())]) }} catch e {{
        got = false
        if "already taken" not in e {{ return "ANOTHER " + e }}
    }}
    return f"{{free}} {{got}} add {{as()[i % {n}]}} {{qs()[i % len(qs())]}}"
}}
route POST "/set/{{id}}/{{i}}" (id: int, i: int) -> str {{
    let r = T.get(id) ?? fail(404, "no row")
    let v = as()[i % {n}]
    let w = {'r.q' if pairs else 'r.q'}
    let was = r.a
    let free = v == was or not any([o.id != id and v == o.a{' and w == o.q' if pairs else ''} for o in T])
    let got = true
    try {{ r.a = v }} catch e {{
        got = false
        if "already taken" not in e {{ return "ANOTHER " + e }}
    }}
    return f"{{free}} {{got}} set {{id}} from {{was}} to {{v}}"
}}
route POST "/note/{{id}}" (id: int) -> str {{
    let r = T.get(id) ?? fail(404, "no row")
    try {{ r.note += 1 }} catch e {{ return f"true false note {{id}} {{e}}" }}
    return "true true"
}}
route POST "/undo/{{id}}/{{i}}" (id: int, i: int) -> str {{  # changes that are taken back
    let r = T.get(id) ?? fail(404, "no row")
    for k in range(3) {{ try {{ r.a = as()[(i + k) % {n}] }} catch e {{ }} }}
    fail(418, "back")
}}
route POST "/delete/{{id}}" (id: int) -> str {{
    let r = T.get(id) ?? fail(404, "no row")
    r.delete()
    return "true true"
}}
route GET "/rows" -> str {{ return "\\n".join([str(r) for r in T]) }}
route GET "/pairs" -> str {{ return str(any([a.id < b.id and a.a == b.a{' and a.q == b.q' if pairs else ''} for a in T for b in T])) }}
MORE
fn main() {{ serve(port=int(args()[0]), data=args()[1]) }}
""")
    return "\n".join(z)
class S:
    def __init__(self, exe, d, kill=""):
        self.flag = d + ".flag"; self.c = None
        s = socket.socket(); s.bind(("127.0.0.1", 0)); self.port = s.getsockname()[1]; s.close(); self.log = open(d + ".log", "w+"); self.p = subprocess.Popen([exe, str(self.port), d], stdout=self.log, stderr=self.log, env=dict(os.environ, ZEPTO_TEST_FSYNC=self.flag, ZEPTO_TEST_KILL=kill)); self.up = False
        for _ in range(4000):
            if self.p.poll() is not None: return
            try: socket.create_connection(("127.0.0.1", self.port), 1).close(); self.up = True; return
            except OSError as e: time.sleep(1 if e.errno == errno.EADDRNOTAVAIL else .005)
    def __call__(self, path, m="POST"):  # one connection for all: a new one for each uses up the ports of a Mac
        while not self.c:
            self.c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=20)
            try: self.c.connect()
            except OSError as e:
                if e.errno != errno.EADDRNOTAVAIL: raise
                self.c = None; time.sleep(1)  # another program has used up the ports
        self.c.request(m, path); r = self.c.getresponse(); return r.status, r.read().decode()
    def said(self): self.log.seek(0); return self.log.read()
    def end(self): self.p.terminate(); self.p.wait(); return self.said()
KILLED = {}; FAILED = {}
def one(new, old, seed, pairs, rel):
    z = program(seed, pairs); d = tempfile.mkdtemp(); r = random.Random(seed + 7)
    def build(pk, n, text, *f):
        open(f"{d}/{n}.zepto", "w").write(text); b = subprocess.run([pk + "/bin/zepto", "build", *f, f"{d}/{n}.zepto", "-o", f"{d}/{n}"], capture_output=True, text=True, env=dict(os.environ, ZEPTO_RT=os.path.abspath(RT)) if RT and pk == new else None); return "" if b.returncode == 0 else (b.stdout + b.stderr).strip()[:300]
    e = build(old, "old", z.replace("MORE", ""))
    if e: return "refused by the old one", e
    n1 = z.replace("MORE", ""); n2 = z.replace("note: int = 0", "note: int = 0, more: str = \"m\"").replace("MORE", 'migrate "notes" (row: T) { row.note = row.note + 100 }\nmigrate "again" { for r in T { if r.id % 2 == 0 { r.more = "x" } } }')
    e = build(new, "new", n1, *rel) or build(new, "new2", n2, *rel)
    if e: return "BUILD", e
    s = S(d + "/old", d + "/data")
    for i in range(24): s(f"/add/{r.randrange(24) if i > 14 else i}")
    for i in range(4): s(f"/delete/{r.randrange(1, 20)}")
    doubles = s("/pairs", "GET")[1] == "true"; rows = s("/rows", "GET")[1]; s.end(); steps = 0
    for exe in ("new", "new", "new2", "new2"):
        for k in KILLS if RT else []:
            s = S(f"{d}/{exe}", d + "/data", k); KILLED[k, s.p.poll()] = KILLED.get((k, s.p.poll()), 0) + 1
            if s.up: s.end()
        s = S(f"{d}/{exe}", d + "/data")
        if not s.up: return ("BAD with old pairs" if doubles else "BAD without pairs"), f"does not start ({exe}): " + s.said()[:400]
        now = s("/rows", "GET")[1]; strip = lambda t: "\n".join(x.split(", note=")[0] for x in t.split("\n"))
        if strip(now) != strip(rows): return "BAD", f"other rows after the start of {exe}:\n{rows}\n{now}"
        p = s("/pairs", "GET")[1] == "true"; said = s.said()
        if p != ("did not compare such values" in said): return "BAD", f"pairs: {p}, message: {said[:300]!r}"
        for _ in range(26):
            k = r.random(); id = r.randrange(1, 40); i = r.randrange(24)
            path = f"/add/{i}" if k < .3 else f"/set/{id}/{i}" if k < .65 else f"/note/{id}" if k < .8 else f"/undo/{id}/{i}" if k < .9 else f"/delete/{id}"
            fails = RT and r.random() < .35
            before = s("/rows", "GET")[1] if "undo" in path or fails else ""
            if fails: open(s.flag, "w").write("1")
            st, t = s(path)
            if fails:
                hit = not os.path.exists(s.flag); hit or os.remove(s.flag)
                if hit:
                    FAILED[st] = FAILED.get(st, 0) + 1; after = s("/rows", "GET")[1]
                    if st not in (500, 503) or after != before: return "BAD", f"fsync failed at {path}: {st} {t[:200]}\n{before}\n{after}"
                    continue
            steps += st == 200
            if st == 418 and s("/rows", "GET")[1] != before: return "BAD", "undo left something " + path
            if st == 200 and t.split()[0] != t.split()[1] or st not in (200, 404, 418): return "BAD", f"{path}: should be, is: {st} {t[:300]} {s.said()[-300:]}\n{s('/rows', 'GET')[1][:900]}"
        if not p and s("/pairs", "GET")[1] == "true": return "BAD", "a new pair"
        rows = s("/rows", "GET")[1]; s.end()
    return ("right, with pairs" if doubles else "right, no pairs"), steps
if __name__ == "__main__":
    o = argparse.ArgumentParser(); o.add_argument("new"); o.add_argument("old"); o.add_argument("--n", type=int, default=30); o.add_argument("--seed", type=int, default=1); o.add_argument("--rt"); o.add_argument("--release", action="store_true"); o.add_argument("--pairs", action="store_true"); o.add_argument("--show", type=int); a = o.parse_args()
    if a.show is not None: print(program(a.show, a.pairs)); sys.exit()
    c = {}; steps = 0; RT = a.rt
    for s in range(a.seed, a.seed + a.n):
        k, t = one(a.new, a.old, s, a.pairs, ["--release"] * a.release); c[k] = c.get(k, 0) + 1; steps += t if isinstance(t, int) else 0
        if "BAD" in k or k == "BUILD" or k == "refused by the old one" and c[k] == 1: print(f"seed {s} {k}: {t}")
    print(f"{os.path.basename(a.new)} seeds {a.seed}..{a.seed + a.n - 1}{' pairs' * a.pairs}: {steps} steps,", ", ".join(f"{n} {k}" for k, n in sorted(c.items())))
    if RT: print("fsync failed, answers:", FAILED, " killed (point, exit status):", KILLED)
