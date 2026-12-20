"""References between tables (poll_id: Poll.id cascade) against a model, over random operations, failing routes and kills.

    python3 tests/web/test_refs.py path/to/zepto [seed]
"""
import os, random, signal, subprocess, sys, tempfile
from webtest import Server

SRC = """
table A { up: A.id? cascade, n: int = 0 }

table B { a: A.id cascade, n: int = 0 }

table C { b: B.id cascade, a: A.id?, n: int = 0 }

table D { c: C.id, n: int = 0 }

struct New { kind: str, x: int?, y: int? }

fn make(n: New) {
    match n.kind {
        "A" => { A.add(up=n.x) }
        "B" => { B.add(a=n.x ?? 0) }
        "C" => { C.add(b=n.x ?? 0, a=n.y) }
        _ => { D.add(c=n.x ?? 0) }
    }
}

fn kill(kind: str, id: int) {
    match kind {
        "A" => { (A.get(id) ?? fail(404, "none")).delete() }
        "B" => { (B.get(id) ?? fail(404, "none")).delete() }
        "C" => { (C.get(id) ?? fail(404, "none")).delete() }
        _ => { (D.get(id) ?? fail(404, "none")).delete() }
    }
}

route GET "/health" () -> str { return "ok" }

route GET "/all" () -> [[(int, int?, int?)]] {
    return [[(r.id, r.up, none) for r in A], [(r.id, r.a, none) for r in B], [(r.id, r.b, r.a) for r in C], [(r.id, r.c, none) for r in D]]
}

route POST "/new" (body: New) { make(body) }

route POST "/kill/{kind}/{id}" (kind: str, id: int) { kill(kind, id) }

route POST "/kill-and-fail/{kind}/{id}" (kind: str, id: int) {
    kill(kind, id)
    fail(418, "undo all of it")
}

route POST "/try/{kind}/{id}" (kind: str, id: int) -> str {
    try { kill(kind, id) } catch e { return "caught" }
    return "deleted"
}

route POST "/move/{id}" (id: int, x: int?, y: int?) {
    let c = C.get(id) ?? fail(404, "none")
    c.n += 1
    c.a = y
    c.b = x ?? 0
}

fn main() { serve(port=int(args()[0]), data=args()[1]) }
"""
zepto, seed = os.path.abspath(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 1
d = tempfile.mkdtemp(prefix="refs-"); open(d + "/main.zepto", "w").write(SRC)
subprocess.run([zepto, "build", d + "/main.zepto", "-o", d + "/prog"], check=True)
REF = {"A": [("A", True, 0)], "B": [("A", True, 0)], "C": [("B", True, 0), ("A", False, 1)], "D": [("C", False, 0)]}   # table, cascade, which value
rnd, T, last = random.Random(seed), {k: {} for k in "ABCD"}, dict.fromkeys("ABCD", 0)

def exists(kind, vals): return all(vals[i] is None and (kind == "A" or i == 1) or vals[i] in T[to] for to, _, i in REF[kind])

def deleted(kind, id):
    """The rows that go with this one, or None if one that stays refers to them."""
    gone, held = [(kind, id)], []
    for k, i in gone:
        for o in T:
            for to, cascade, v in REF[o]:
                if to == k:
                    for r, vals in T[o].items():
                        if vals[v] == i:
                            if not cascade: held.append((o, r))
                            elif (o, r) not in gone: gone.append((o, r))
    return None if any(h not in gone for h in held) else gone

def stop(*what): print("FAIL", "seed", seed, "step", step, *what); s.stop(); sys.exit(1)

s, count, step = Server([d + "/prog"]).start(), {}, 0
for step in range(1500):
    kind = rnd.choice("AAABBBCCCCD"); pick = lambda k: rnd.choice([*T[k], last[k] + 1, 0]) if rnd.random() < .9 or not T[k] else rnd.choice([*T[k]])
    op = rnd.choice(["new"] * 6 + ["kill", "kill-and-fail", "try", "move"])
    if op == "new":
        vals = [pick(REF[kind][0][0]), pick("A") if kind == "C" and rnd.random() < .5 else None]
        if kind == "A" and rnd.random() < .4: vals[0] = None
        r, good = s.post("/new", json={"kind": kind, "x": vals[0], "y": vals[1]}), exists(kind, vals)
        if r.status != (204 if good else 409): stop(op, kind, vals, r.status, r.text)
        if good: last[kind] += 1; T[kind][last[kind]] = vals
    elif op == "move":
        id, vals = pick("C"), [pick("B"), pick("A") if rnd.random() < .6 else None]
        r = s.post(f"/move/{id}?x={vals[0]}" + (f"&y={vals[1]}" if vals[1] is not None else ""))
        good = id in T["C"] and exists("C", vals)
        if r.status != (404 if id not in T["C"] else 204 if good else 409): stop(op, id, vals, r.status, r.text)
        if good: T["C"][id] = vals
    else:
        id = pick(kind); gone = deleted(kind, id) if id in T[kind] else None; r = s.post(f"/{op}/{kind}/{id}")
        want = {"kill": 404 if id not in T[kind] else 204 if gone else 409, "kill-and-fail": 404 if id not in T[kind] else 418 if gone else 409, "try": 200}[op]
        if r.status != want or op == "try" and ("deleted" in r.text) != bool(gone): stop(op, kind, id, gone, r.status, r.text)
        if gone and op != "kill-and-fail":
            for k, i in gone: del T[k][i]
        if gone: count["with others"] = count.get("with others", 0) + (len(gone) > 1)
        elif id in T[kind]: count["held"] = count.get("held", 0) + 1
    if rnd.random() < .02:
        s.proc.send_signal(signal.SIGKILL); s.proc.wait(); s.start(); count["kills"] = count.get("kills", 0) + 1
    if step % 7 == 0 or step == 1499:
        got = s.get("/all").json(); want = [[[i, *v] for i, v in sorted(T[k].items())] for k in "ABCD"]
        if got != want: stop("the rows differ:", got, want)
s.stop()
print(f"references: 1500 operations as in the model, {count}")
if count.get("with others", 0) < 20 or count.get("held", 0) < 20 or not count.get("kills"): sys.exit("FAIL the operations were too tame")
