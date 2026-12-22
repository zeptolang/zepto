#!/usr/bin/env python3
"""Random transactions on model/main.zepto against a simple model of its tables, over HTTP: answers, all rows, what the
program has kept of older rows, undone transactions, and what is there after a stop, a kill and a new start.
  model.py SERVICE [--seeds 1-8] [--steps 400] [--port 8650] [--dir D] [--hurt]
--each: as --hurt, but complete: each transaction is asked for again and again, and the first, the second, ... request for memory fails,
alone, also when a spare node is missing already, with some that follow, and with all, until there are not that many. Each turn finds the same rows: if one has changed something, the service starts anew with the file from
before. For some transactions it does so always, and then the indexes are built in the transaction.
--hurt: SERVICE has the runtime of ../workers/view.sh, and HURT is set: now and then there is no memory, and it says so. Then the
transaction is undone completely, or what the program has caught did not happen, and the next try goes on from there.
Seeds run side by side, each with its own port and folder. The last line is MODEL OK or MODEL FAILED."""
import argparse, copy, http.client, itertools, json, os, random, shutil, signal, struct, subprocess, sys, tempfile, threading, time

class Refused(Exception): pass

def need(ok, status):
    if not ok: raise Refused(status)

class Model:
    def __init__(self): self.teams, self.docs, self.last, self.kept, self.held, self.born = {}, {}, [0, 0], [], [], []; self.asked = 0

    def doc(self, i): need(i in self.docs, 404); return self.docs[i]

    def unique(self, me, key=None, pair=None):
        for d in self.docs.values():
            if d is me: continue
            need(key is None or d["key"] != key, 409); need(pair is None or (d["team_id"], d["title"]) != pair, 409)

    def one(self, o):
        k, i, n, m, s, t = (o.get(x, 0 if x in "inm" or x == "id" else "") for x in ("k", "id", "n", "m", "s", "t"))
        if k.startswith("team"):
            if k == "team":
                need(all(x["name"] != s for x in self.teams.values()), 409)
                self.last[0] += 1; self.teams[self.last[0]] = {"id": self.last[0], "name": s, "note": t}
                return str(self.last[0])
            need(i in self.teams, 500); x = self.teams[i]
            if k == "team name": need(all(y is x or y["name"] != s for y in self.teams.values()), 409); x["name"] = s
            if k == "team note": x["note"] = t * n
            if k == "team gone": del self.teams[i]; self.docs = {j: d for j, d in self.docs.items() if d["team_id"] != i}
            return "ok"
        if k == "doc":
            need(i in self.teams, 409); self.unique(None, s, (i, t))
            self.last[1] += 1; self.born.append(self.last[1])
            self.docs[self.last[1]] = {"id": self.last[1], "key": s, "team_id": i, "owner": n, "title": t, "opt": None, "tags": [s, t], "by": {},
                                       "parts": [{"name": t, "qty": n, "marks": []}], "seen": [], "state": "New", "total": 0, "flags": [], "pair": [0, []], "maybe": [], "tally": {}, "nums": [], "ints": {}}
            self.born[-1] = (self.docs[self.last[1]], copy.deepcopy(self.docs[self.last[1]])); return str(self.last[1])
        if k == "bad doc": raise Refused(409)
        if k == "empty": self.docs = {}; return "ok"
        if k == "find":
            return str([j for j, d in self.docs.items() if d["owner"] == n]) + self.number(lambda d: d["key"] == s) + self.number(lambda d: (d["team_id"], d["title"]) == (i, t))
        if k == "count": return str([len(self.docs), len(self.teams), sum(d["team_id"] == i for d in self.docs.values())])
        if k == "fail": raise Refused(418)
        if k.startswith("next "):
            self.asked += 1; i += self.asked % 2; k = {"next tag": "tag", "next mark": "mark", "next by": "by", "next see": "see", "next qty": "part qty", "next owner": "owner more"}[k]
            if k == "part qty": n = 0
        d = self.doc(i)
        if k == "gone": del self.docs[i]
        elif k == "key": self.unique(d, key=s); d["key"] = s
        elif k == "owner": d["owner"] = n
        elif k == "move": need(n in self.teams, 409); self.unique(d, pair=(n, d["title"])); d["team_id"] = n
        elif k == "title": self.unique(d, pair=(d["team_id"], t)); d["title"] = t
        elif k == "opt": d["opt"] = s * n if n else None
        elif k == "tag": d["tags"].append(s)
        elif k == "tag at": need(n < len(d["tags"]), 500); d["tags"][n] = s * m
        elif k == "tags": d["tags"] = [f"{s}{j}" for j in range(n)]
        elif k == "same tag": need(n < len(d["tags"]), 500)
        elif k == "swap": need(n < len(d["tags"]), 500); d["tags"][0], d["tags"][n] = d["tags"][n], d["tags"][0]
        elif k == "reverse": d["tags"].reverse()
        elif k == "touch": need(n < len(d["parts"]), 500); d["parts"][n]["marks"].append(s); d["tags"].append(s)
        elif k == "there": need(n < len(d["parts"]), 500)
        elif k == "tally": d["tally"][s] = n
        elif k == "num": d["nums"].append(n)
        elif k == "num at": need(n < len(d["nums"]), 500); d["nums"][n] = m
        elif k == "num pop": need(d["nums"], 500); return str(d["nums"].pop())
        elif k == "int": d["ints"][n] = m
        elif k == "int pop": need(n in d["ints"], 500); return str(d["ints"].pop(n))
        elif k == "by at": need(d["by"].get(s), 500); d["by"][s][0] = n
        elif k == "nothing": need(n < len(d["parts"]), 500)
        elif k == "part swap": need(n < len(d["parts"]), 500); d["parts"][0], d["parts"][n] = d["parts"][n], d["parts"][0]
        elif k == "flag": d["flags"].append(n % 2 == 0)
        elif k == "flag at": need(n < len(d["flags"]), 500); d["flags"][n] = m % 2 == 0
        elif k == "pair": d["pair"] = [n, [m, n]]
        elif k == "maybe": d["maybe"].append(n or None)
        elif k == "maybe at": need(n < len(d["maybe"]), 500); d["maybe"][n] = m or None
        elif k == "by again": need(s in d["by"], 500); d["by"][s] = d["by"].pop(s)
        elif k == "untag": need(d["tags"], 500); return d["tags"].pop()
        elif k == "sort": d["tags"].sort()
        elif k == "by": d["by"][s] = [n]
        elif k == "by more": need(s in d["by"], 500); d["by"][s].append(n)
        elif k == "by less": need(s in d["by"], 500); return str(d["by"].pop(s))
        elif k == "part": d["parts"].append({"name": s, "qty": n, "marks": [t]})
        elif k == "part qty": need(n < len(d["parts"]), 500); d["parts"][n]["qty"] += m
        elif k == "part mark": need(n < len(d["parts"]), 500); d["parts"][n]["marks"].append(s); d["parts"][n]["qty"] += 1
        elif k == "part gone": need(n < len(d["parts"]), 500); return d["parts"].pop(n)["name"]
        elif k == "see": d["seen"] += [s] * (s not in d["seen"])
        elif k in ("see more", "see all"): d["seen"] += [x for x in dict.fromkeys((s, t) if k == "see more" else (t,)) if x not in d["seen"]]
        elif k == "see none": d["seen"] = []
        elif k == "tags more": d["tags"] += [s, t]
        elif k == "tags none": d["tags"].clear()
        elif k == "by join": d["by"].update({s: [n], t: [m, n]})
        elif k == "by none": d["by"] = {}
        elif k == "mark": need(d["parts"], 500); d["parts"][0]["marks"].append(s)
        elif k == "owner more": d["owner"] += m
        elif k == "unsee": need(s in d["seen"], 500); d["seen"].remove(s)
        elif k == "state": d["state"] = "New" if n == 0 else {"Named": [s]} if n == 1 else {"Pair": [m, [s, t]]}
        elif k == "total": d["total"] = d["total"] * 1000000007 + n
        elif k == "by many": d["by"].update({f"{s}{j}": [j] for j in range(n * 9)})
        elif k == "by has": return str([f"{s}{j}" in d["by"] for j in range(n * 9)]).lower()
        elif k == "hold": self.held.append(d)
        elif k == "keep": self.kept = (self.kept + [d["title"], "-" if d["opt"] is None else d["opt"]] + d["tags"])[-200:]
        else: raise Exception(k)
        return "ok"

    def number(self, f): return next((f" {j}" for j, d in self.docs.items() if f(d)), " none")

    def run(self, ops):
        teams, docs, last = copy.deepcopy(self.teams), [(d, copy.deepcopy(d)) for d in self.docs.values()], self.last[:]; self.born = []; out = []
        for o in ops:
            tried = o["k"].startswith("try ")
            try: out.append(self.one({**o, "k": o["k"].removeprefix("try ")}))
            except Refused as e:
                if tried: out.append("caught"); continue
                for d, was in docs + self.born: d.clear(); d.update(was) # the same objects: self.held may have them
                self.teams, self.docs, self.last = teams, {d["id"]: d for d, _ in docs}, last
                return e.args[0], None
        return 200, out

    def holding(self): return [[d["id"], d["title"], d["tags"], list(d["by"].items())] for d in self.held]

WORDS = ["a", "b", "", "é", "x y", "line\nbreak", "\"q\"", "ten chars.", "w" * 40, "long " * 60, "z" * 9000]
OPS = ("doc doc doc gone key owner owner move title title opt opt tag tag tag,at tags untag sort by by by,more by,more by,less part part part,qty part,qty "
       "part,mark part,mark part,gone by,many by,has same,tag swap reverse touch touch nothing there there part,swap tally tally tally num num num,at num,at num,pop num,pop int int int int,pop int,pop by,at by,at flag flag flag,at flag,at pair maybe maybe,at by,again see see see,more see,more see,all see,none tags,more tags,none by,join by,none next,tag next,mark next,by next,see next,qty next,owner unsee state state total keep find count team team,name team,note").split()

def op(r, m):
    k = r.choice(OPS).replace(",", " ")
    if r.random() < .004: k = "team gone"
    if r.random() < .03: k = "hold"
    if r.random() < .01: k = "empty"
    if r.random() < .03: k = "bad doc"
    if len(m.teams) < 3: k = "team"
    elif len(m.docs) < 5: k = "doc"
    teams, docs = list(m.teams) or [1], list(m.docs) or [1]
    word = lambda: r.choice(WORDS[:-2] if r.random() < .9 else WORDS) + (str(r.randrange(30)) if r.random() < .5 else "")
    o = {"k": k, "id": r.choice(teams if k.startswith("team") or k in ("doc", "count", "find") else docs), "n": r.randrange(6), "m": r.randrange(5), "s": word(), "t": word()}
    if r.random() < .01: o["id"] = r.randrange(1, 60)
    if k == "move": o["n"] = r.choice(teams)
    if k in ("by", "by more", "by less", "by again", "by at", "tally", "see", "see more", "see all", "unsee", "next by", "by many", "by has"): o["s"] = r.choice("abcdefghij") * r.choice((1, 1, 30))
    if k.startswith(("num", "int", "flag")): o["n"], o["m"] = r.choice((0, 0, 1)), r.choice((0, 0, 1)) # what is taken out is often 0, and only a length tells
    if k == "team note" or k == "opt": o["n"] = r.choice((0, 1, 2, 50))
    if a.hurt and (k in ("hold", "keep") or k.startswith("next ")): o["k"] = k = "count" # global variables are not undone
    if r.random() < .8 and not (a.hurt and k in ("by many", "by again", "empty", "swap", "part swap", "touch", "there")): o["k"] = "try " + k # (of several changes the first ones would stay)
    return o

running = []
def stopped(*_): # by a signal: no service stays behind
    for s in running:
        if s.p and s.p.poll() is None: s.p.kill()
    os._exit(1)

class Server:
    def __init__(self, a, port, folder): self.a, self.port, self.folder, self.p, self.c = a, port, folder, None, None

    def start(self):
        running.append(self)
        if self.a.each: self.at(0)
        self.p = subprocess.Popen([self.a.service, str(self.port), self.folder], stderr=open(self.folder + ".err", "ab"), env={**os.environ, "HURT_AT": self.folder + ".at"} if self.a.each else None)
        for _ in range(7500):
            try: return self.ask("GET", "/health")
            except (ConnectionError, http.client.HTTPException, OSError):
                if self.p.poll() is not None: raise Exception(f"the service ended with {self.p.returncode}")
                self.c = None; time.sleep(.004)
        raise Exception("the service does not answer")

    def ask(self, method, path, body=None):
        if not self.c: self.c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=a.wait)
        self.c.request(method, path, None if body is None else json.dumps(body), {"Content-Type": "application/json"} if body is not None else {})
        r = self.c.getresponse(); b = r.read()
        return r.status, b

    def at(self, k, many=0, spare=0): # the k-th request for memory from here on fails, and so many with it
        with open(self.folder + ".at", "r+b" if os.path.exists(self.folder + ".at") else "wb") as f: f.write(struct.pack("<qqq", k, many, spare))

    def stop(self, sig): self.p.send_signal(sig); self.p.wait(60); self.c = None

def play(a, seed, port, bad):
    r = random.Random(seed); folder = tempfile.mkdtemp(dir=a.dir); s = Server(a, port, folder); m = Model(); step = most = 0; counts = {}; last = []
    def same(what, got, want):
        if got == want: return
        if isinstance(got, list) and isinstance(want, list): # only what differs
            both = [i for i in range(max(len(got), len(want))) if got[i:i + 1] != want[i:i + 1]]
            what += f", {len(got)} and {len(want)}, after {last}"; got, want = [got[i:i + 1] for i in both[:2]], [want[i:i + 1] for i in both[:2]]
        raise Exception(f"seed {seed}, step {step}, {what}:\n  got  {str(got)[:700]}\n  want {str(want)[:700]}")
    def hurts():
        if not a.hurt: return 0
        with open(folder + ".err", "rb") as f: return f.read().count(b"HURT\n")
    def rows(path):
        while True:
            n = hurts(); status, b = s.ask("GET", path)
            if status == 200: return json.loads(b)
            if status != 500 or hurts() == n: raise Exception(f"{path}: {status} {b}")
    def look(kept):
        same("docs", [ordered(x) for x in rows("/docs")], [ordered(x) for x in m.docs.values()])
        same("teams", rows("/teams"), list(m.teams.values()))
        if a.hurt: return
        if kept: same("held", [[a, b, c, list(d.items())] for a, b, c, d in json.loads(s.ask("GET", "/held")[1])], m.holding())
        if kept: same("kept", json.loads(s.ask("GET", "/kept")[1]), m.kept)
    def ordered(d): return {**d, "by": list(d["by"].items()), "ints": [(int(k), v) for k, v in d["ints"].items()]}
    basics = ["title", "try gone", "try title", "key,try gone", "gone,fail", "try move,try key", "title,find,gone", "try title,find,fail"]
    look_up = [{"k": "find", "id": 1, "n": 1, "m": 0, "s": "a", "t": "a"}, {"k": "count", "id": 1, "n": 0, "m": 0, "s": "", "t": ""}]
    try:
        s.start()
        for step in range(a.steps):
            ops = [op(r, m) for _ in range(r.choice((1, 1, 2, 5, 12)))]
            if r.random() < .15: ops.append({"k": "fail"})
            if m.docs and r.random() < .02: ops = [{"k": "empty"}, {"k": r.choice(("bad doc", "try bad doc"))}, {"k": "fail"}] # nothing may be given up that undoing needs
            if a.each and basics and len(m.docs) > 4: ops = [{**op(r, m), "k": k, "id": r.choice(list(m.docs)), "n": r.choice(list(m.teams)), "s": f"new {len(basics)}", "t": f"new {len(basics)}"} for k in basics.pop(0).split(",")]
            if m.teams and r.random() < .05: # a row that is added, held, changed and undone
                i = m.last[1] + 1; ops = [{"k": "doc", "id": next(iter(m.teams)), "s": f"held {step}", "t": f"held {step}"}, {"k": "hold", "id": i}] + [{**op(r, m), "id": i, "k": k, "n": 2, "s": "a"} for k in r.sample(("tag", "title", "tags", "by", "opt", "gone"), 3)] + [{"k": "fail"}] * (r.random() < .7)
            fresh = a.each and m.docs and r.random() < .15
            if fresh: # indexes that nobody has searched yet, and rows that the transaction has changed before
                i = r.choice(list(m.docs)); o = {**op(r, m), "id": i}; ops = [{**o, "k": r.choice(("gone", "try gone", "owner", "key", "try title"))}, {**o, "k": "find", "n": m.docs[i]["owner"], "s": m.docs[i]["key"]}, {**o, "k": "find"}] + [{"k": "fail"}] * (r.random() < .3)
            for turn in itertools.count(1):
                if a.each and turn == 1:
                    first = copy.deepcopy(m); shutil.copy(folder + "/tables.jsonl", folder + ".was")
                if a.each and turn > 1 and (fresh or changed):
                    s.stop(signal.SIGKILL); shutil.copy(folder + ".was", folder + "/tables.jsonl"); s.start(); m = copy.deepcopy(first); counts["starts"] = counts.get("starts", 0) + 1
                    if not fresh and m.docs: m.run(look_up); s.ask("POST", "/run", look_up) # all indexes are there again
                elif fresh: s.stop(signal.SIGKILL); s.start()
                changed = False
                before = copy.deepcopy(m) if a.hurt else None; n = hurts()
                if a.each:
                    if turn % 4 == 2: s.at(0, 0, 1); s.ask("GET", "/health") # when this one ends a spare node is taken away
                    s.at((turn + 3) // 4, (1 << 40, 1, 1, r.choice((2, 2, 2, 5, 20, 40, 41, 45, 60, 100)))[turn % 4])
                status, out = m.run(ops); got, b = s.ask("POST", "/run", ops)
                if a.each: s.at(0); most = max(most, turn)
                last = [(o["k"], o.get("id")) for o in ops] + [got, b[:300]]
                if hurts() == n: break
                counts["hurt"] = counts.get("hurt", 0) + 1
                if got == 200: # an operation that found no memory, and was caught, did not happen
                    said = json.loads(b); less = [{"k": "try fail"} if o["k"].startswith("try ") and x.startswith("caught ") else o for o, x in zip(ops, said)]
                    m = before; status, out = m.run(less); look(False)
                    changed = (m.docs, m.teams, m.last) != (first.docs, first.teams, first.last) if a.each else 0
                    if a.each: continue
                    break
                if got != 500 and got != status: # refused because something that was caught did not happen
                    tries = [i for i, o in enumerate(ops) if o["k"].startswith("try ")]; some = [{i} for i in tries] + [{i for i in tries if r.random() < .3} for _ in range(100)]
                    if all(copy.deepcopy(before).run([{"k": "try fail"} if i in x else o for i, o in enumerate(ops)])[0] != got for x in some): break
                m = before; look(False) # and again
            counts[status] = counts.get(status, 0) + 1
            same(f"status of {ops}, answered with {b[:200]}", got, status)
            if status == 200: same(f"answer to {ops}", ["caught" if x.startswith("caught ") else x for x in json.loads(b)], out)
            if step % 7 == 0: look(True)
            if r.random() < .02:
                s.stop(r.choice((signal.SIGTERM, signal.SIGKILL))); s.start(); m.kept, m.held, m.asked = [], [], 0; look(True); counts["starts"] = counts.get("starts", 0) + 1
        look(True)
        print(f"seed {seed}: {a.steps} transactions agree, {len(m.docs)} rows at the end, {counts}" + f", at most {most} turns" * a.each)
    except Exception as e:
        bad.append(seed); print(f"FOUND: {type(e).__name__}: {e}\n  " + open(folder + ".err").read()[-400:])
    finally:
        if s.p and s.p.poll() is None: s.p.kill(); s.p.wait()
        shutil.rmtree(folder, ignore_errors=True); [os.remove(folder + x) for x in (".err", ".at", ".was") if os.path.exists(folder + x)]

ap = argparse.ArgumentParser(); ap.add_argument("service"); ap.add_argument("--seeds", default="1-8"); ap.add_argument("--steps", type=int, default=400)
ap.add_argument("--port", type=int, default=8650); ap.add_argument("--dir"); ap.add_argument("--hurt", action="store_true"); ap.add_argument("--each", action="store_true"); ap.add_argument("--wait", type=float, default=15); a = ap.parse_args(); a.service = os.path.abspath(a.service); a.hurt |= a.each
signal.signal(signal.SIGTERM, stopped); signal.signal(signal.SIGINT, stopped)
lo, hi = map(int, a.seeds.split("-")); bad = []
ts = [threading.Thread(target=play, args=(a, s, a.port + s - lo, bad)) for s in range(lo, hi + 1)]
for t in ts: t.start()
for t in ts: t.join()
print("MODEL FAILED" if bad else "MODEL OK"); sys.exit(bool(bad))
