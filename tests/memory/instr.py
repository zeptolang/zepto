#!/usr/bin/env python3
"""Instructions and cycles of the same programs in two folders (macOS counts them for each process): what a busy machine does
not change. instr.py DIR_A DIR_B [ROUNDS]; the smallest of the rounds counts."""
import math, os, re, subprocess, sys
a, b, n = sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 3
def once(p):
    e = subprocess.run(["/usr/bin/time", "-l", p], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True).stderr
    return [int(re.search(r"(\d+)\s+" + w, e)[1]) for w in ("instructions retired", "cycles elapsed")]
logs = [[], []]
for f in sorted(os.listdir(a)):
    r = [once(os.path.join(d, f)) for _ in range(n) for d in (a, b)]
    x, y = [min(z) for z in zip(*r[::2])], [min(z) for z in zip(*r[1::2])]
    for i in (0, 1): logs[i].append(math.log(y[i] / x[i]))
    print(f"{f:12} {x[0] / 1e6:10.1f} M {y[0] / 1e6:10.1f} M instructions, {y[0] / x[0]:.3f}   cycles {y[1] / x[1]:.3f}", flush=True)
print(f"geometric mean: instructions {math.exp(sum(logs[0]) / len(logs[0])):.4f}, cycles {math.exp(sum(logs[1]) / len(logs[1])):.4f}")
