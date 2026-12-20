"""Random requests against tests/web/store.zepto, compared with a model in Python. The service is
stopped and killed in between, and must come back with exactly the same data.

    python3 tests/web/test_store.py SERVICE [seed] [steps]        SERVICE: the compiled store.zepto
"""
import os, random, signal, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from webtest import Server

r = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
s = Server([os.path.abspath(sys.argv[1])]).start()
items, events, last, last_e = {}, {}, 0, 0

def show(i): return {"id": i, **items[i]}
def same(what, got, want):
    if got != want: print("DIFFERENT", what, "\n got ", str(got)[:600], "\n want", str(want)[:600]); s.close(); sys.exit(1)
def compare():
    same("items", s.get("/items").json(), [show(i) for i in sorted(items)])
    same("events", s.get("/events").json(), [{"id": i, **events[i]} for i in sorted(events)])

steps = int(sys.argv[3]) if len(sys.argv) > 3 else 1500
for step in range(steps):
    k = r.random(); i = r.choice(list(items) or [1]) if r.random() < .9 else r.randint(1, last + 3)
    names = {v["name"] for v in items.values()}
    if k < .25:
        n, g, t = r.choice("abcdefghijklmnopqrstuvwxyz") + str(r.randint(0, 9)), r.choice([None, 1, 2, 3]), r.sample(["x", "y", "zz"], r.randint(0, 3))
        a = s.post("/items", json={"name": n, "group": g, "tags": t})
        if n in names: same("duplicate", a.status, 409)
        else:
            last += 1; last_e += 1; items[last] = {"name": n, "group": g, "tags": t, "counts": {}, "n": 0}; events[last_e] = {"item_id": last, "what": "new"}
            same("new", (a.status, a.json()), (201, show(last)))
    elif k < .45:
        p = {f: v for f, v in {"name": r.choice("abc") + str(r.randint(0, 9)), "group": r.choice([None, 1, 2]), "n": r.randint(0, 1000)}.items() if r.random() < .5}
        a = s.patch(f"/items/{i}", json=p)
        if i not in items: same("patch 404", a.status, 404)
        elif "name" in p and p["name"] in names - {items[i]["name"]}: same("patch 409", a.status, 409)
        else: items[i].update(p); same("patch", (a.status, a.json()), (200, show(i)))
    elif k < .6:
        t = r.choice(["x", "q", "long", "toolong", 5]); a = s.post(f"/items/{i}/tags", json={"tag": t})
        want = 400 if t in ("toolong", 5) else 404 if i not in items else 409 if len(items[i]["tags"]) == 5 else 200
        same("tag status", a.status, want)
        if want == 200: items[i]["tags"].append(t); items[i]["counts"][t] = items[i]["counts"].get(t, 0) + 1; same("tag", a.json(), show(i))
    elif k < .8:
        how = r.choice(["", "fail", "crash", "unique"]); a = s.post(f"/mess/{i}?how={how}")
        taken = i in items and items[i]["name"] + "~" in names
        if i not in items: want = 404
        elif taken or "renamed" in names: want = 409
        else: want = {"fail": 418, "crash": 500, "unique": 409 if len(items) > 1 else 200, "": 200}[how]
        same(f"mess {how}", a.status, want)
        if want == 200:
            items[i]["n"] += 1; items[i]["tags"] = []; last += 1; last_e += 1
            for e in [e for e in events if events[e]["item_id"] == i]: del events[e]
            events[last_e] = {"item_id": last, "what": "mess"}
            same("mess", a.json(), {"n": items[i]["n"], "events": 0, "by_name": 1})
    elif k < .88:
        a = s.delete(f"/items/{i}"); same("delete", a.status, 204 if i in items else 404); items.pop(i, None)
    elif k < .97:
        g, t = r.choice([1, 2, 3, 9]), r.choice(["", "x", "zz"])
        same("filter", s.get(f"/items?group={g}&tag={t}").json(), [show(j) for j in sorted(items) if items[j]["group"] == g and (not t or t in items[j]["tags"])])
    elif k < .985: s.restart(); compare()
    else:
        os.killpg(s.proc.pid, signal.SIGKILL); s.proc.wait()
        if r.random() < .5:     # the machine died while a line was written
            with open(s.dir + "/tables.jsonl", "a") as f: f.write('[["Item", {"id": 1, "na')
        s.start(); compare()
compare()
if items:                       # many clients at once
    i = max(items); got = s.parallel([lambda: s.post(f"/inc/{i}").json() for _ in range(60)])
    same("60 increments at once", sorted(got), list(range(items[i]["n"] + 1, items[i]["n"] + 61)))
size = os.path.getsize(s.dir + "/tables.jsonl"); s.restart(); print(f"{steps} steps agree, {len(items)} items, file {size} -> {os.path.getsize(s.dir + '/tables.jsonl')} bytes"); s.close()
