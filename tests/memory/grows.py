#!/usr/bin/env python3
"""A text that grows and finds no memory, which the program catches: it is as before. usage: grows.py path/to/zepto"""
import os, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
with tempfile.TemporaryDirectory() as d:
    subprocess.run([os.path.abspath(sys.argv[1]), "build", here + "/grows.zepto", "-o", d + "/p"] + sys.argv[2:], check=True)
    r = subprocess.run([d + "/p"], capture_output=True, text=True, timeout=300, env={**os.environ, "ZEPTO_MEMORY": "48M"})
if (r.returncode, r.stdout) != (0, "[1, 600, 602, 602, 604, 604, 606] [5, 15, 25] [60, 65468]\n"): sys.exit(f"FAIL grows: exit {r.returncode}, {r.stdout[-300:]!r} {r.stderr[-500:]!r}")
print("GROWS OK")
