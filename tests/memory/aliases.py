#!/usr/bin/env python3
"""No part of a row that a program holds is the part in the row: every way of aliases/main.zepto, each in a new service.
  aliases.py SERVICE [PORT]        (STRESS=50 with the runtime of `build.sh rt ... stress`)
The last line is ALIASES OK or ALIASES FAILED."""
import http.client, os, re, shutil, subprocess, sys, tempfile, time, urllib.parse
port = int(sys.argv[2]) if len(sys.argv) > 2 else 8630
ways = re.findall(r'way == "(.*?)"', open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "aliases/main.zepto")).read()); bad = 0
def ask(method, path):
    c = http.client.HTTPConnection("127.0.0.1", port, timeout=20); c.request(method, path); r = c.getresponse(); b = r.read().decode("utf8", "replace"); c.close(); return b
for w in ways:
    d = tempfile.mkdtemp(); p = subprocess.Popen([os.path.abspath(sys.argv[1]), str(port), d], stderr=subprocess.DEVNULL)
    try:
        for _ in range(200):
            try: ask("GET", "/health"); break
            except OSError: time.sleep(.02)
        ask("POST", "/make"); before = ask("GET", "/show"); a = ask("POST", "/way?way=" + urllib.parse.quote(w)); b = ask("GET", "/show")
        if w == "sd new": before = before.replace("{'k': [1]}", "{'k': [1], 'fresh': []}", 1) # setdefault itself is a change
        if not before == a == b: bad += 1; print(f"FOUND: {w}:\n  before {before[:200]}\n  then   {a[:200]}\n  later  {b[:200]}")
    except (OSError, http.client.HTTPException) as e: bad += 1; print(f"FOUND: {w}: {e!r}, the service ended with {p.poll()}")
    finally: p.kill(); p.wait(); shutil.rmtree(d)
print(f"{len(ways)} ways, {bad} change the row"); print("ALIASES FAILED" if bad else "ALIASES OK"); sys.exit(bad > 0)
