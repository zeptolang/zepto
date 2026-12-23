#!/usr/bin/env python3
"""A map, set or list that is read out of a struct and outlives it does not keep the struct in memory. usage: outlives.py path/to/zepto [--release]"""
import os, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
want = "5000010\n5000009 {0: 0, 1: 1, 2: 4, 3: 9, 4: 16, 5: 25, 6: 36, 7: 49, 8: 64, 9: 81}\n5000010\n5000001 {'n0', 'n1', 'n2', 'n3', 'n4', 'n5', 'n6', 'n7', 'n8', 'n9'}\n5000010\n5000003 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]\n"
with tempfile.TemporaryDirectory() as d:
    subprocess.run([os.path.abspath(sys.argv[1]), "build", here + "/outlives.zepto", "-o", d + "/p"] + sys.argv[2:], check=True)
    r = subprocess.run([d + "/p"], capture_output=True, text=True, timeout=300, env={**os.environ, "ZEPTO_MEMORY": "60M"})
if (r.returncode, r.stdout) != (0, want): sys.exit(f"FAIL outlives: exit {r.returncode}, {r.stdout[-300:]!r} {r.stderr[-500:]!r}")
print("OUTLIVES OK")
