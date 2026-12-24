#!/usr/bin/env python3
"""A map or set that is read out of a struct and outlives it does not keep the struct in memory, and a map beside a long list not the list. usage: outlives.py path/to/zepto [--release]"""
import os, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
want = {"map": "5000010\n5000009 {0: 0, 1: 1, 2: 4, 3: 9, 4: 16, 5: 25, 6: 36, 7: 49, 8: 64, 9: 81}\n",
        "set": "5000010\n5000001 {'n0', 'n1', 'n2', 'n3', 'n4', 'n5', 'n6', 'n7', 'n8', 'n9'}\n", "given": "10000145\n", "walk": "256\n", "growing": "4000010\n",
        "once": "5000003\n{'0', '1', '2'}\n",
        "deep": "12060\n", "deep_text": "111836\n"}
bad = 0
if "--release" in sys.argv and open(os.path.dirname(os.path.realpath(sys.argv[1])) + "/../lib/zepto/TARGET").read().strip() == "darwin/amd64":
    print("left out: --release, it does not know Intel Macs"); sys.exit()
with tempfile.TemporaryDirectory() as d:
    subprocess.run([os.path.abspath(sys.argv[1]), "build", here + "/outlives.zepto", "-o", d + "/p"] + sys.argv[2:], check=True)
    for case, out in want.items():
        r = subprocess.run([d + "/p", case], capture_output=True, text=True, timeout=300, env={**os.environ, "ZEPTO_MEMORY": "64M"})
        if (r.returncode, r.stdout) != (0, out): bad = 1; print(f"FAIL outlives {case}: exit {r.returncode}, {r.stdout[-300:]!r} {r.stderr[-200:]!r}")
if bad: sys.exit(1)
print("OUTLIVES OK")
