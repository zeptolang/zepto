#!/usr/bin/env python3
"""dead_texts.py path/to/zepto: a large text that nobody needs any more does not stay in memory because its address is left in the frame: in
the array that a print, an f-string or a + of several parts was called with, or in the place of a slice. Each program makes a text of 40 MB
three times and must do with the memory that one time needs. Only the ordinary build, and not every shape: a register that is not used any
more can still hold a text."""
import os, subprocess, sys, tempfile
LOOP = 'fn main() {\n    let n = 0\n    for k in range(3) {\n        let s = "q,q,q"\n        for i in range(23) { s += s }\n        %s\n    }\n    print("end", n)\n}\n'
CALL = 'fn f() -> int {\n    let s = "q,q,q"\n    for i in range(23) { s += s }\n    %s\n    return len(s)\n}\nfn main() {\n    let n = f()\n    n += f()\n    print("end", n)\n}\n'
SHAPES = {
    "print": LOOP % 'print("s", s)', "print with a slice": LOOP % 'print(f"<{s}>{k}-{s[:3]}")', "print in a function": CALL % 'print("s", s)',
    "f-string": LOOP % 'let t = f"<{s}>{k}"\n        n += len(t)', "+": LOOP % 'let t = s + str(k) + "y"\n        n += len(t)',
    "slice": LOOP % 'let t = s[1:4]\n        n += len(t)', "longer slice": LOOP % 'let t = s[1:101]\n        n += len(t)',
    "slice of a slice": LOOP % 'let t = s[16:3000]\n        let u = t[2:90]\n        n += len(t) + len(u)',
    "slice in a function": CALL % 'print(s[1:101])',
}
zepto, bad = os.path.abspath(sys.argv[1]), 0
with tempfile.TemporaryDirectory() as d:
    for name, text in SHAPES.items():
        with open(d + "/a.zepto", "w") as f: f.write(text)
        subprocess.run([zepto, "build", d + "/a.zepto", "-o", d + "/a"], check=True, capture_output=True, timeout=120)
        p = subprocess.run([d + "/a"], capture_output=True, timeout=120, env={"PATH": "/usr/bin:/bin", "ZEPTO_MEMORY": os.environ.get("LIMIT", "120") + "M"})
        if p.returncode or not p.stdout.split(b"\n")[-2:][0].startswith(b"end "):
            bad += 1; print("FAILED", name, p.stderr[-200:].decode("utf-8", "replace").strip().split("\n")[0])
print("dead texts:", "ok" if not bad else f"{bad} wrong")
sys.exit(bad != 0)
