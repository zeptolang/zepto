#!/usr/bin/env python3
"""For the changes of plant.py that diff did not see: could the recorded requests show them at all? The unchanged program with
a line that speaks up where the old and the new text would do something else plays the same recording back.
  python3 selfreplay/tests/probe.py --recs DIR --bench ../bench/bench"""
import argparse, glob, os, shutil, subprocess, sys, tempfile
ap = argparse.ArgumentParser(); ap.add_argument("--recs", required=True); ap.add_argument("--bench", required=True); A = ap.parse_args()
root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); P = ' { eprint("PROBE") }\n    '
PROBES = [
 ("m02", 'let desc = ', 'if len(list(post.text)) > 140' + P + 'let desc = ', "a shorter description in the page"),
 ("m02", 'if Post.get(id) == none { fail(404, "no such post") }\n    let c', 'if Post.get(id) == none' + P + 'if Post.get(id) == none { fail(404, "no such post") }\n    let c', "another status for a missing post"),
 ("m04", "if available { return", 'if available and any([o.available == 1 for o in out])' + P + "if available { return", "the last copy counts as lent"),
 ("m06", "dest.balance += body.amount\n", "if body.amount >= 100" + P + "dest.balance += body.amount\n", "a fee is lost"),
 ("m06", "if t.sender != me.username and t.receiver != me.username {", "if t.sender != me.username and t.receiver == me.username" + P + "if t.sender != me.username and t.receiver != me.username {", "the receiver may not see a transfer"),
 ("m08", 'if Employee.get(m!) == none { fail(400, "no such manager") }\n            if in', 'if Employee.get(m!) == none' + P + 'if Employee.get(m!) == none { fail(400, "no such manager") }\n            if in', "another status in a rare case"),
 ("m09", "let discount = ", "if subtotal * pct % 100 != 0" + P + "let discount = ", "a discount is rounded up"),
 ("m12", "if body.seats <= free {", "if body.seats == free" + P + "if body.seats <= free {", "the last seats are not given away"),
 ("m02", 'let desc = ', 'if len(post.text) >= 0' + P + 'let desc = ', "CONTROL: always"),
 ("m06", "dest.balance += body.amount\n", "if body.amount >= 1" + P + "dest.balance += body.amount\n", "CONTROL: always"),
 ("m09", "let discount = ", "if subtotal >= 0" + P + "let discount = ", "CONTROL: always"),
 ("m12", "if body.seats <= free {", "if body.seats > 0" + P + "if body.seats <= free {", "CONTROL: always"),
 ("s09", "timeout=5.0)\n    if r.status != 200 {\n        fail(502, f\"upstream returned", "timeout=5.0)\n    if r.status != 200" + P + "if r.status != 200 {\n        fail(502, f\"upstream returned", "another status when the other server fails"),
]
w = tempfile.mkdtemp(prefix="replay-probe-"); bad = 0
for i, (pre, old, new, what) in enumerate(PROBES):
    name = [n for n in os.listdir(A.recs) if n.startswith(pre)][0]; d = f"{w}/{i}"; shutil.copytree(f"{A.bench}/services/{name}/src", d); n = 0
    for p in glob.glob(d + "/**/*.zepto", recursive=True):
        s = open(p).read(); t = s.replace(old, new, 1); n += s != t; open(p, "w").write(t)
    c = subprocess.run([os.environ.get("ZEPTO_ZC", root + "/build/zc"), "build", d, "-o", d + "/app", "--rt", os.environ["ZEPTO_RT"]], capture_output=True, text=True)
    if n != 1 or c.returncode: print("NOT BUILT", name, what, n, c.stderr[:400]); bad += 1; continue
    hits = 0; last = None
    for log in sorted(glob.glob(f"{A.recs}/{name}/rec/*.zrec")):
        who = open(log, "rb").read(32)[24:]
        if who == last: continue
        last = who; shutil.rmtree(w + "/data", ignore_errors=True)
        r = subprocess.run([d + "/app"], env={"ZEPTO_REPLAY": log, "ZEPTO_REPLAY_DATA": w + "/data", "ZEPTO_REPLAY_OUT": "/dev/null", "ZEPTO_REPLAY_MODE": "loose"}, capture_output=True, text=True)
        hits += r.stderr.count("PROBE")
    print(f"{hits:4} times  {name:15} {what}"); bad += (hits > 0) != what.startswith("CONTROL")
shutil.rmtree(w); sys.exit(bad > 0)
