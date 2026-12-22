#!/usr/bin/env python3
"""zepto diff on the real services: no difference for unchanged programs (also with other line numbers, comments and an
unused function), and planted changes of behaviour, each of which must be reported for its route.

  python3 selfreplay/tests/plant.py --recs DIR --bench ../bench/bench [--only m01]

DIR/SERVICE/rec are recordings from native/rt/test_replay/proof.py --save DIR (runtime branch); ZEPTO_RT names the runtime.
A change that the recorded requests cannot show is listed as such: it was planted without looking."""
import argparse, concurrent.futures, os, re, shutil, subprocess, sys, tempfile, time
ap = argparse.ArgumentParser(); ap.add_argument("--recs", required=True); ap.add_argument("--bench", required=True); ap.add_argument("--only", default="")
ap.add_argument("--jobs", type=int, default=4); A = ap.parse_args()
here = os.path.dirname(os.path.abspath(__file__)); sh = os.path.join(os.path.dirname(here), "replay.sh")

CHANGES = [ # service, old text, new text, routes (or tables) that must be named, what it is
 ("m01", "return NoteList([out(n) for n in rows[offset:offset + limit]])", "return NoteList([out(n) for n in rows[offset + 1:offset + limit]])", ["GET /notes"], "the first row of a page is skipped"),
 ("m02", "[:150]", "[:140]", ["GET /posts/{id}"], "a shorter description in the page"),
 ("m02", "return json_response(comment_json(c, false), 201)", "return json_response(comment_json(c, true), 201)", ["POST /api/posts/{id}/comments"], "the answer shows the e-mail address"),
 ("m02", 'fail(404, "no such post") }\n    let c = Comment', 'fail(400, "no such post") }\n    let c = Comment', ["POST /api/posts/{id}/comments"], "another status for a missing post"),
 ("m04", "due_on=day + 21", "due_on=day + 20", ["POST /loans"], "books are due a day earlier"),
 ("m04", "return [o for o in out if o.available > 0]", "return [o for o in out if o.available > 1]", ["GET /books"], "the last copy counts as lent"),
 ("m05", "for j in found[:limit]]", "for j in found[:limit + 1]]", ["GET /jobs"], "a page has one row too many"),
 ("m05", "status=201, type=", "status=200, type=", ["POST /jobs"], "200 instead of 201"),
 ("m06", "dest.balance += body.amount\n", "dest.balance += body.amount - body.amount // 100\n", ["POST /transfers"], "a fee is lost: only the table shows it"),
 ("m06", "if t.sender != me.username and t.receiver != me.username {", "if t.sender != me.username {", ["GET /transfers/{id}"], "the receiver may not see a transfer"),
 ("m07", "totals[m] = totals.get(m, 0) + e.amount", "totals[m] = totals.get(m, 0) + e.amount // 100 * 100", ["GET /reports/monthly"], "cents are cut off in a report"),
 ("m08", "        e.days = body.days\n", "        if body.days > e.days { e.days = body.days }\n", ["PATCH /employees/{id}"], "days can only grow"),
 ("m08", 'if m != none {\n            if Employee.get(m!) == none { fail(400, "no such manager") }', 'if m != none {\n            if Employee.get(m!) == none { fail(404, "no such manager") }', ["PATCH /employees/{id}"], "another status in a rare case"),
 ("m09", "let discount = (subtotal * pct) // 100", "let discount = (subtotal * pct + 99) // 100", ["POST /orders"], "a discount is rounded up"),
 ("m09", "found.sort(key=p => p.price)", "found.sort(key=p => (p.price, -p.id))", ["GET /products"], "another order of products with one price"),
 ("m10", "        r.clicks += 1\n", "", ["GET /s/{slug}"], "clicks per referrer are not counted"),
 ("m10", "return redirect(link.url)", "return redirect(link.url, status=301)", ["GET /s/{slug}"], "a permanent redirect"),
 ("m11", "    bs.sort(key=b => b.start)\n", "    bs.sort(key=b => b.start, reverse=true)\n", ["GET /rooms/{id}/screen"], "the screen shows the last booking first"),
 ("m12", "if body.seats <= free {", "if body.seats < free {", ["POST /events/{id}/guests"], "the last seats are not given away"),
 ("m12", '"note", "status"]]', '"notes", "status"]]', ["GET /events/{id}/guests.csv"], "another name in the head of a CSV file"),
 ("m13", "return PageList(total=len(found), pages=items)", "return PageList(total=len(items), pages=items)", ["GET /api/pages"], "the total is that of the page"),
 ("m14", "used=sum([f.size for f in rows])", "used=len(rows)", ["GET /files"], "the used space is wrong"),
 ("s03", "age: int(0..150)", "age: int(18..150)", ["POST /signup"], "a stricter rule for a field"),
 ("s06", "r.set_cookie(name, value)", "r.set_cookie(name, value, max_age=60)", ["GET /set"], "a cookie ends after a minute"),
 ("s07", "        fail(404, \"no such note\")", "        return Note(\"none\")", ["PATCH /notes/{i}"], "an answer instead of 404"),
 ("s09", "timeout=5.0)\n    if r.status != 200 {\n        fail(502, f\"upstream returned {r.status}\")", "timeout=5.0)\n    if r.status != 200 {\n        fail(503, f\"upstream returned {r.status}\")", ["GET /quote/{symbol}"], "another status when the other server fails"),
 ("s09", "/quote?symbol={quote_url(sym)}", "/quotes?symbol={quote_url(sym)}", ["POST /batch"], "another URL is fetched: the recording has no answer"),
 ("s10", "    ticks += 1\n", "    ticks += 2\n", ["GET /stats"], "every counts twice"),
 ("torture", "if hits[\"tick\"] % 5 == 0", "if hits[\"tick\"] % 6 == 0", ["every (main.zepto"], "every stores at other times"),
 ("torture", 'send(f"{i} {len(Tick)} {len(Note)}", event="tick")', 'send(f"{i} {len(Tick)}", event="tick")', ["GET /live"], "events with another text"),
]
w = tempfile.mkdtemp(prefix="replay-plant-")

def source(name):
    return os.path.join(A.bench, "services", name, "src") if name not in ("torture", "middle", "hard") else os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../native/rt/test_replay", name)

def changed(name, tag, f):
    d = f"{w}/{tag}"; shutil.copytree(source(name), d); n = 0
    for r, _, fs in os.walk(d):
        for x in fs:
            if x.endswith(".zepto"):
                p = os.path.join(r, x); s = open(p).read(); t = f(s)
                if s != t: open(p, "w").write(t); n += 1
    return d if n else None

def diff(name, new):
    p = subprocess.run(["sh", sh, "diff", source(name), new, f"{A.recs}/{name}/rec"], capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr

def same(name):
    a = diff(name, source(name))
    d = changed(name, name + "-same", lambda s: "# Another comment at the top.\n\nfn never_called_here(x: int) -> int { return x + 1 }\n\n".replace("here", str(abs(hash(s)) % 10**9)) + s)
    return name, a, diff(name, d)

def plant(i):
    pre, old, new, want, what = CHANGES[i]
    name = [n for n in names if n.startswith(pre)][0]
    d = changed(name, f"plant{i}", lambda s: s.replace(old, new, 1))
    if not d: return i, name, "NOT PLANTED", ""
    code, out = diff(name, d)
    named = re.findall(r"^(\S.*?): .*\(first in run", out, re.M)
    if code == 1 and all(any(n.startswith(r) for n in named) for r in want): return i, name, "found", out
    return i, name, "NOT SEEN" if code == 0 else f"WRONG (exit {code}, {named})", out

names = sorted(n for n in os.listdir(A.recs) if n.startswith(A.only) and os.path.isdir(f"{A.recs}/{n}/rec")); t0 = time.time(); bad = 0
with concurrent.futures.ThreadPoolExecutor(A.jobs) as ex:
    false = 0
    for name, a, b in ex.map(same, names):
        ok = all(r[0] == 0 or name == "hard" and r[0] == 3 and "NOT JUDGED" in r[1] for r in (a, b)); false += not ok  # (what ran out of memory because of others is not judged)
        if not ok: print(f"{name}: a difference in an unchanged program\n{a[1][:1500]}\n{b[1][:1500]}")
    print(f"unchanged programs: {false} of {len(names)} with false differences ({time.time() - t0:.0f} s)", flush=True)
    runs = [i for i, c in enumerate(CHANGES) if any(n.startswith(c[0]) for n in names)]
    found = 0
    for i, name, r, out in ex.map(plant, runs):
        found += r == "found"
        head = next((l for l in out.splitlines() if "first in run" in l), "")
        print(f"{r:9} {name:15} {CHANGES[i][4]:52} {head[:150]}", flush=True)
        if r.startswith("WRONG") or r == "NOT PLANTED": print(out[:1500])
print(f"planted changes: {found} of {len(runs)} found, {false} false differences  {time.time() - t0:.0f} s")
if not os.environ.get("KEEP"): shutil.rmtree(w)
sys.exit(false > 0)
