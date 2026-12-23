#!/usr/bin/env python3
"""A sort takes twice the memory if there is plenty, because that is faster. Near the limit it has to do with less, and nobody sees
which way it was: here is room for the list and as much again, but not for more. usage: sorts.py path/to/zepto [--release]"""
import os, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
want = {"floats": 519660602, "odd": 870489161, "ints": 203116060}
bad = 0
with tempfile.TemporaryDirectory() as d:
    subprocess.run([os.path.abspath(sys.argv[1]), "build", here + "/sorts.zepto", "-o", d + "/p"] + sys.argv[2:], check=True)
    for how, limit in ("main", "36M"), ("main", "1G"), ("route", "72M"), ("route", "1G"):
        for kind, h in want.items():
            r = subprocess.run([d + "/p", how, kind, "2000000"], capture_output=True, text=True, timeout=300, env={**os.environ, "ZEPTO_MEMORY": limit})
            if (r.returncode, r.stdout) != (0, f"{h}\n" if how == "main" else f"200 {h}\n"):
                bad += 1
                print(f"FAIL sorts: {how} {kind} with {limit}: exit {r.returncode}, {r.stdout[-300:]!r} {r.stderr[-300:]!r}")
if bad: sys.exit(1)
print("SORTS OK")
