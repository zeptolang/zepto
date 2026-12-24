#!/usr/bin/env python3
"""Tables that are full: the same random transactions against two services on copies of one data file, one with the least limit that
accepts the file, so that there is no room for any index or only for some, and one with 1 GB. Every answer has to be the same, and all
rows after a new start. An answer "out of memory" of the full service is
right only if the transaction makes a row larger; it is left out then for the other one.
  full.py PACKAGE [--seeds 6] [--seed 1] [--rows 160000] [--steps 150] [--release] [--rt RT.elf] [--more MB]
--more: so much above the least limit. The last line is FULL OK or FULL WRONG."""
import argparse, http.client, json, os, random, re, shutil, socket, subprocess, sys, tempfile, time

ap = argparse.ArgumentParser(); ap.add_argument("package"); ap.add_argument("--seeds", type=int, default=6); ap.add_argument("--seed", type=int, default=1); ap.add_argument("--rows", type=int, default=160000)
ap.add_argument("--steps", type=int, default=150); ap.add_argument("--release", action="store_true"); ap.add_argument("--rt"); ap.add_argument("--more", type=int, default=0); a = ap.parse_args()
USERS = 3000

PROG = r'''
table U {
    name: str
    code: int unique
    boss_id: U.id?
}
table P {
    u_id: U.id cascade
    v_id: U.id?
    next_id: P.id? cascade
    n: int
    k: int
    f: float
    s: str
    unique(u_id, n)
    unique(s, k, n)
}
table Q { p_id: P.id, k: int }
table W { p_id: P.id? cascade, q_id: Q.id?, k: int }

fn ids(l: [P]) -> str { return f"{len(l)}:{[p.id for p in l[:40]]}" }

fn one(o: [int]) -> str {
    let a = o[1]
    let b = o[2]
    let c = o[3]
    let fl = if b == 77 { huge * 10.0 - huge * 10.0 } else { float(b) }
    match o[0] {
        0 => { let p = P.get(a)
            if p == none { return "no" }
            p.delete()
            return "gone" }
        1 => { let u = U.get(a)
            if u == none { return "no" }
            u.delete()
            return "gone" }
        2 => { let p = P.get(a)
            if p == none { return "no" }
            p.n = b
            return "set" }
        3 => { let p = P.get(a)
            if p == none { return "no" }
            p.u_id = b
            return "set" }
        4 => { let p = P.get(a)
            if p == none { return "no" }
            p.next_id = if c == 0 { none } else { b }
            return "set" }
        5 => { let p = P.get(a)
            if p == none { return "no" }
            p.v_id = if c == 0 { none } else { b }
            p.k = c
            return "set" }
        6 => { let u = U.get(a)
            if u == none { return "no" }
            if c % 2 == 0 { u.code = b } else { u.name = f"n{b}" }
            return "set" }
        7 => { let u = U.get(a)
            if u == none { return "no" }
            u.boss_id = if c == 0 { none } else { b }
            return "set" }
        8 => { let p = P.get(a)
            if p == none { return "no" }
            p.f = fl
            return "set" }
        9 => { let q = Q.get(a)
            if q == none { return "no" }
            if c % 3 == 0 { q.delete() } else { q.p_id = b }
            return "q" }
        10 => { let w = W.get(a)
            if w == none { return "no" }
            if c % 3 == 0 { w.delete() } else if c % 3 == 1 { w.p_id = b } else { w.q_id = b }
            return "w" }
        11 => return ids(P.all(u_id=a))
        12 => return ids(P.all(k=b, u_id=a))
        13 => return ids(P.all(s=f"s{b % 7}", k=c, u_id=a))
        14 => { let p = P.find(n=b)
            return if p == none { "none" } else { f"{p.id}" } }
        15 => { let p = P.find(k=c, s=f"s{b % 7}")
            return if p == none { "none" } else { f"{p.id} {p.n}" } }
        16 => return f"{P.count(f=fl)} {P.count(f=fl, k=c)} {P.count(next_id=a)} {P.count(next_id=none)} {P.count(v_id=a, k=c)}"
        17 => { let u = U.find(code=b)
            return if u == none { "none" } else { f"{u.id} {U.count(code=b)}" } }
        18 => return f"{[u.id for u in U.all(boss_id=a)]} {[q.id for q in Q.all(p_id=b)]} {[w.id for w in W.all(p_id=b)]} {W.count(q_id=a)} {W.count(q_id=none, k=c)}"
        19 => { let p = P.get(a)
            if p == none { return "no" }
            for x in P.all(next_id=a) { x.next_id = none }
            for x in Q.all(p_id=a) { x.p_id = 1 }
            p.delete()
            return "gone" }
        20 => { P.add(u_id=a, n=b, k=c, f=fl, s=f"s{b % 7}")
            return "added" }
        22 => { Q.add(p_id=b, k=c)
            return "added" }
        23 => { W.add(p_id=b, q_id=none, k=c)
            return "added" }
        24 => { P.add(u_id=1, n=b, k=c, f=fl, s="s1", next_id=b)
            return "added" }
        _ => { fail("stop") }
    }
}
let huge = 1e308

route POST "/do" (ops: [[int]] = body, end: int = body) -> [str] {
    let out: [str] = []
    for o in ops {
        if end == 2 { out.append(one(o)) } else { try { out.append(one(o)) } catch e {
            if "out of memory" in e { fail(500, e) }
            out.append(e)
        } }
    }
    if end == 1 { fail(400, "|".join(out)) }
    return out
}
route GET "/sum" () -> str {
    let h = 7
    for p in P { h = (h * 31 + p.id * 7 + p.u_id * 3 + p.n + p.k * 11 + (p.next_id ?? 5) * 13 + (p.v_id ?? 9) * 17 + len(p.s) + (if p.f == p.f { int(p.f) } else { 99 })) % 1000000007 }
    for u in U { h = (h * 31 + u.id * 7 + u.code * 3 + (u.boss_id ?? 5) + len(u.name)) % 1000000007 }
    for q in Q { h = (h * 31 + q.id * 7 + q.p_id) % 1000000007 }
    for w in W { h = (h * 31 + w.id * 7 + (w.p_id ?? 3) * 5 + (w.q_id ?? 4)) % 1000000007 }
    return f"{len(P)} {len(U)} {len(Q)} {len(W)} {h}"
}
route POST "/users" (n: int) -> int {
    for i in range(1, n + 1) { U.add(name=f"n{i}", code=i, boss_id=if i < 40 or i % 3 > 0 { none } else { 1 + i // 40 }) }
    return len(U)
}
route POST "/rows" (n: int, users: int) -> int {
    for _ in range(n) {
        let i = len(P) + 1
        P.add(u_id=1 + i * 7919 % users, v_id=if i % 4 > 0 { none } else { 1 + i * 31 % (users // 2) }, next_id=if i % 5 > 0 or i < 50 { none } else { i - 1 - i * 13 % 47 }, n=i, k=i % 11, f=float(i % 500), s=f"s{i % 7}")
        if i % 40 == 0 { Q.add(p_id=i - 7, k=i % 3) }
        if i % 30 == 0 { W.add(p_id=i - 3, q_id=if i % 60 == 0 { 1 + i // 80 } else { none }, k=i % 5) }
    }
    return len(P)
}
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''

class Service:
    def __init__(self, exe, d, mb):
        s = socket.socket(); s.bind(("127.0.0.1", 0)); self.port = s.getsockname()[1]; s.close(); self.log = open(d + ".log", "w+")
        self.p = subprocess.Popen([exe, str(self.port), d], stdout=self.log, stderr=self.log, env={**os.environ, "ZEPTO_MEMORY": f"{mb}M"}); self.up = False; self.c = None
        for _ in range(6000):
            if self.p.poll() is not None: return
            try: socket.create_connection(("127.0.0.1", self.port), 1).close(); self.up = True; return
            except OSError: time.sleep(.005)
    def ask(self, m, path, body=None):
        if not self.c: self.c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=120)
        self.c.request(m, path, json.dumps(body) if body is not None else None, {"Content-Type": "application/json"} if body is not None else {}); r = self.c.getresponse(); return r.status, r.read().decode()
    def said(self): self.log.flush(); return open(self.log.name).read()
    def end(self): self.p.terminate(); return self.p.wait()

def build(d, name):
    open(f"{d}/{name}.zepto", "w").write(PROG); env = {**os.environ, **({"ZEPTO_RT": os.path.abspath(a.rt)} if a.rt else {})}
    r = subprocess.run([a.package + "/bin/zepto", "build", *(["--release"] if a.release else []), f"{d}/{name}.zepto", "-o", f"{d}/{name}"], capture_output=True, text=True, env=env)
    if r.returncode: print((r.stdout + r.stderr)[:3000]); sys.exit(2)
    return f"{d}/{name}"

def hot(r, e):
    """Few rows that refer to each other and to which nearly nobody else refers: whether anyone does is known without a look at the rows."""
    top = a.rows - 700 - 100 * e; froms = [top + 5 * i for i in range(12)]; to = [top + 5 * i + 2 for i in range(9)]; l = []  # top: a multiple of 5; only these have a next_id
    for _ in range(r.choice([1, 2, 2, 3, 4, 6])):
        p, q, w = r.choice(to + froms), 10 * e + r.randint(1, 10), 10 * e + r.randint(1, 10)
        l.append(r.choice([[4, r.choice(froms), p, 1], [4, r.choice(froms), p, 1], [9, q, p, 1], [9, q, p, 1], [10, w, p, 1], [10, w, p, 1], [0, p, 0, 0], [0, p, 0, 0], [0, p, 0, 0], [0, r.choice(froms), 0, 0],
            [0, r.randint(1, top), 0, 0], [9, r.randint(1000, 4000), 0, 0], [10, r.randint(1000, 4000), 0, 0], [19, p, 0, 0], [18, 1, p, 0], [21, 0, 0, 0], [22, 0, p, 1], [23, 0, p, 1]]))
    return {"ops": l, "end": r.choice([0, 0, 0, 1, 1, 2])}
def after_start(r, e):
    """What has to be known of a row although it was not there, or was another one, when the service first looked at all of them."""
    x = 20 * (a.rows // 40 + 50 * e + r.randint(0, 20)); u = USERS - 40 * e - r.randint(1, 15); far = lambda: r.randint(20000, 50000)  # x has a v_id and a next_id
    other = lambda: USERS - 40 * e - r.randint(16, 39); t = [([[o, 1, 9, 3]], 0) for o in (14, 15) if r.random() < .5]  # indexes of other columns take some room
    t += [([[5, x, u, 1]], 0)]  # now x is the only one whose v_id is u, and u has rows of its own that would go with it
    t += r.choice([[([[0, x, 0, 0], [1, other(), 0, 0]], 1), ([[1, u, 0, 0]], 0)],  # x goes and comes back; the first look at all v_id is between the two
                   [([[5, x, other(), 1], [1, other(), 0, 0]], 1), ([[1, u, 0, 0]], 0)],  # x refers to another one for a while
                   [([[1, other(), 0, 0]], 0), ([[5, x, other(), 1]], 0), ([[5, x, u, 1]], 0), ([[1, u, 0, 0]], 0)]])
    t += r.choice([[([[0, far(), 0, 0]], 0), ([[24, 0, x + 2, 1]], 0), ([[0, x + 2, 0, 0]], 0)],  # a new one goes with the one that it refers to
                   [([[0, far(), 0, 0]], 0), ([[4, x, x + 3, 1]], 0), ([[0, x + 3, 0, 0]], 0)]])
    return [{"ops": o, "end": x} for o, x in t]
def ops(r, small, step):  # small: nothing makes a row larger
    if step % 25 == 0: ops.first = after_start(r, step // 25)
    if ops.first and step % 25 < 13:
        t = ops.first.pop(0)
        if not small or t["ops"][0][0] != 24: return t
    if r.random() < .6:
        t = hot(r, step // 25)
        if small: t["ops"] = [o for o in t["ops"] if o[0] < 22] or [[21, 0, 0, 0]]
        return t
    row = lambda: r.choice([r.randint(1, a.rows), r.randint(1, a.rows), r.randint(a.rows - 60, a.rows), r.randint(1, 60), 5 * r.randint(1, a.rows // 5)]); user = lambda: r.choice([r.randint(1, USERS), r.randint(1, 80), 50 * r.randint(1, USERS // 50), 50 * r.randint(1, USERS // 50) - 1])
    l = []
    for _ in range(r.choice([1, 1, 2, 4, 9])):
        o = r.choice([0, 0, 0, 1, 2, 2, 3, 4, 5, 6, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] + [20] * (r.random() < .3)); c = r.randint(0, 12)
        x = user() if o in (1, 6, 7, 11, 12, 13, 20) else r.randint(1, a.rows // 40) if o == 9 else r.randint(1, a.rows // 30) if o == 10 else row()
        y = {2: lambda: r.choice([row(), a.rows + r.randint(1, 50)]), 3: user, 4: row, 5: user, 6: user, 7: user, 8: lambda: r.choice([77, r.randint(1, 600)]), 9: row, 10: lambda: r.randint(1, a.rows // 40), 16: lambda: r.choice([77, r.randint(1, 500)]), 17: user}.get(o, row)()
        l.append([o, x, y, c])
        if o in (0, 2, 3, 4, 5, 8) and r.random() < .4: l.append([r.choice([0, 2, 3, 4, 19]), x, r.choice([row(), user()]), c])  # the same row again
    if small: l = [[o if o not in (10, 20) else 0, x, y, 0 if o in (4, 5, 7) or o == 6 else c] for o, x, y, c in l]
    return {"ops": l, "end": r.choice([0, 0, 0, 0, 1, 2])}

# Without an index the first row that is found names another one of those that keep a row from going.
same = lambda x: (x[0], re.sub(r"(\w+) \d+ cannot be deleted: \w+ \d+ refers to it", "NO DELETE", x[1]))
wrong = 0
with tempfile.TemporaryDirectory(prefix="full-") as d:
    new = build(d, "p")
    s = Service(new, d + "/base", 1024); assert s.ask("POST", f"/users?n={USERS}")[0] == 200
    left = a.rows
    while left: n = min(left, 20000); x = s.ask("POST", f"/rows?n={n}&users={USERS}"); assert x[0] == 200, x; left -= n
    s.end(); shutil.copytree(d + "/base", d + "/try") if os.path.isdir(d + "/base") else shutil.copy(d + "/base", d + "/try")
    for mb in range(16, 400):
        s = Service(new, d + "/try", mb)
        if s.up: s.end(); break
    else: print("no limit accepts the rows", s.said()[-400:]); sys.exit(2)
    print(f"{a.rows} rows; the least limit is {mb} MB; tested with {mb + a.more} MB", flush=True); mb += a.more
    for seed in range(a.seed, a.seed + a.seeds):
        r = random.Random(seed); pair = []
        for i in (0, 1):
            shutil.rmtree(f"{d}/w{i}", ignore_errors=True); shutil.copytree(d + "/base", f"{d}/w{i}") if os.path.isdir(d + "/base") else shutil.copy(d + "/base", f"{d}/w{i}")
        start = lambda: [Service(new, f"{d}/w0", mb), Service(new, f"{d}/w1", 1024)]; pair = start(); no = must = done = undone = 0; first = ''; told = False; most = 0; bad = None
        for step in range(a.steps):
          try:
            t = ops(r, seed % 2 == 0, step); at = len(pair[0].said()); b0 = time.time(); x = pair[0].ask("POST", "/do", t); most = max(most, time.time() - b0)
            if x[0] == 500 and "out of memory" in pair[0].said()[at:] + x[1]:
                no += 1
                if any(o in (4, 5, 7, 10, 20, 22, 23, 24) or o == 6 and c % 2 for o, _, _, c in t["ops"]): continue  # it makes a row larger
                must += 1; first = first or f"step {step}: {json.dumps(t)} {x[1][:200]}"; continue
            y = pair[1].ask("POST", "/do", t); done += x[0] == 200; undone += x[0] != 200
            if same(x) != same(y): bad = f"step {step}: {json.dumps(t)}\n  full:  {x[0]} {x[1][:600]}\n  other: {y[0]} {y[1][:600]}\n  {pair[0].said()[-300:]}"; break
            if step % 25 == 24:  # what the service has learned about the rows is gone
                told = told or "goes through all rows" in pair[0].said(); pair[0].end(); os.remove(f"{d}/w0.log"); pair[0] = Service(new, f"{d}/w0", mb)
                if not pair[0].up: pair[0] = Service(new, f"{d}/w0", mb + 8)
            if step % 50 == 49:
                x, y = [p.ask("GET", "/sum") for p in pair]
                if x != y: bad = f"after step {step} the rows differ: {x} {y}"; break
          except (OSError, http.client.HTTPException) as e: bad = f"step {step}: {json.dumps(t)}: {e!r}, ended with {pair[0].p.poll()} {pair[1].p.poll()}: {pair[0].said()[-300:]}"; break
        if not bad:
            told = told or "goes through all rows" in pair[0].said(); x = [p.ask("GET", "/sum") for p in pair]; [p.end() for p in pair]; pair = start()
            if not pair[0].up: pair[0] = Service(new, f"{d}/w0", mb + 8)
            z = [p.ask("GET", "/sum") for p in pair]
            if not x[0] == x[1] == z[0] == z[1]: bad = f"after a new start: {x} {z}"
        [p.end() for p in pair]; wrong += bool(bad or must)
        print(f"seed {seed}: {done} done, {undone} undone, {no} refused for memory, {must} of these make no row larger{' (' + first + ')' if must else ''}, the slowest {most * 1000:.0f} ms{', went through all rows' if not bad and told else ''}{'; WRONG ' + bad if bad else ''}", flush=True)
print("FULL WRONG" if wrong else "FULL OK"); sys.exit(wrong > 0)
