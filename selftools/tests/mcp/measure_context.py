#!/usr/bin/env python3
"""zepto context on many programs: size against the source, time, and what is left out at each budget.
   measure_context.py ZC PATH...     prints one line per program; exit code 1 if a budget was exceeded or two runs differ"""
import os, re, resource, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

def estimate(s):  # the rule of selftools/context.zepto, written a second time
    w = sum(1 + (len(x) - 1) // 10 for x in re.findall(r"[A-Za-z]+", s)); d = sum((len(x) + 2) // 3 for x in re.findall(r"[0-9]+", s))
    p = len(re.findall(r"[!-/:-@\[-`{-~]", s)); n = len(re.findall(r"\n\s*", s)); u = len(s.encode()) - len(s)
    return w + d + 1.25 * p + 3.3 * n + .5 * sum(len(c.encode()) for c in s if ord(c) > 127)

def one(path):
    files = [path] if os.path.isfile(path) else sorted(os.path.join(d, f) for d, _, fs in os.walk(path) for f in fs if f.endswith(".zepto"))
    source = sum(estimate(open(f, encoding="utf8", errors="replace").read()) for f in files); row, bad = [], []
    for budget in (1000, 4000, 16000):
        outs = []
        for _ in range(2):
            t = time.perf_counter(); r = subprocess.run([zc, "context", "--budget", str(budget), path], capture_output=True, text=True); t = time.perf_counter() - t
            outs.append(r.stdout)
            if r.returncode: bad.append(f"{path}: exit {r.returncode}: {r.stderr[:300]}")
        n = estimate(outs[0]); head = outs[0].split("\n###")[0]
        if n > budget: bad.append(f"{path}: {n:.0f} tokens for {budget}")
        if outs[0] != outs[1]: bad.append(f"{path}: two runs differ at {budget}")
        left = re.search(r"Left out: (.*?)\. ", head); named = re.search(r"(\d+) are only named", head); nobody = re.search(r"Bodies left out: (\d+)", head)
        row.append(f"{n:5.0f} {'whole program' if 'All of it' in head else (left[1] if left else 'all declarations') + (', ' + named[1] + ' only named' if named else '') + (', ' + nobody[1] + ' without body' if nobody else '')}")
    return f"{os.path.basename(path.rstrip('/')) if not path.endswith('/src') else os.path.basename(os.path.dirname(path)):16} {len(files):3} files {source:7.0f} tokens, {t * 1000:4.0f} ms | " + " | ".join(row), bad

if __name__ == "__main__":
    zc = os.path.abspath(sys.argv[1]); bad = []
    with ThreadPoolExecutor(3) as pool:
        for line, b in pool.map(one, sys.argv[2:]): print(line); bad += b
    print("\n".join(bad) or "every budget kept, two runs always equal"); sys.exit(bool(bad))
