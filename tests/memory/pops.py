#!/usr/bin/env python3
"""Maps whose pop finds no memory, which the program catches: every other key is still there. usage: pops.py path/to/zepto"""
import os, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
with tempfile.TemporaryDirectory() as d:
    subprocess.run([os.path.abspath(sys.argv[1]), "build", here + "/pops.zepto", "-o", d + "/p"], check=True)
    r = subprocess.run([d + "/p"], capture_output=True, text=True, timeout=300, env={**os.environ, "ZEPTO_MEMORY": "64M"})
# three pops of each map failed, nothing is wrong, and what was popped and what is left are all the 600,000 entries
if (r.returncode, r.stdout) != (0, "[3, 3] 0 600000 600000\n"): sys.exit(f"FAIL pops: exit {r.returncode}, {r.stdout[-300:]!r} {r.stderr[-500:]!r}")
print("POPS OK")
