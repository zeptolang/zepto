#!/usr/bin/env python3
"""coverage.py STATS.json...   adds up the runs of rename.py: how many names were tried in each kind, and which of the first ones never"""
import collections, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import names
KINDS = "struct enum variant table alias column field payload method fn localfn param rparam lparam mparam global local loop comp catch bind".split()
total, tried, refused = collections.Counter(), collections.defaultdict(collections.Counter), collections.defaultdict(set)
for f in sys.argv[1:]:
    s = json.load(open(f)); total.update(s["count"])
    for k, n in s["tried"].items():
        kind, name = k.split(":", 1)
        if " " not in kind: tried[kind][name] += n
    for k in s["refused"]:
        kind, name = k.split(":", 1); refused[kind].add(name)
hot, first = set(names.hot()), set(names.first())
print(dict(total)); print(f"{'kind':8} {'changes':>8} {'names':>6} {'of the ' + str(len(hot)) + ' hot':>14} {'of the ' + str(len(first)) + ' first':>16}   first ones never accepted")
for k in KINDS:
    t = tried[k]; never = sorted(first - set(t))
    print(f"{k:8} {sum(t.values()):8} {len(t):6} {len(hot & set(t)):14} {len(first & set(t)):16}   " + (" ".join(never) if len(never) < 14 else f"{len(never)} of them") + (f"  (refused: {len(refused[k] & set(never))})" if never else ""))
