#!/usr/bin/env python3
"""escmem.py ZC: a list or a map that lies in a frame (compiler/ir/escape.zepto) must not keep alive what the heap would let go: the collector reads the
frame as long as the function runs. Small programs, each with the step and without it; compared is what was alive at most after a collection."""
import os, re, subprocess, sys, tempfile
ZC = os.path.abspath(sys.argv[1]); ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
RT = os.path.abspath(os.environ.get("ZEPTO_RT") or f"{ROOT}/native/rt/rt_arm64.elf")
BIG = "[i] * 500000"                                                  # 4 MB
AFTER = f"    let r = [{BIG} for i in range(12)]\n    print(len(r)"   # as much again, while the first ones may go
PROGRAMS = {
    "a list grows out of its place": f"    let q = [{BIG} for i in range(8)]\n    q.append([])\n    while len(q) > 0 {{ q.pop() }}\n{AFTER}, len(q))",
    "a list is cleared": f"    let q = [{BIG} for i in range(8)]\n    q.clear()\n{AFTER}, len(q))",
    "a queue is cleared": f"    let q = [{BIG} for i in range(8)]\n    q.pop(0)\n    q.clear()\n{AFTER}, len(q))",
    "a queue grows": f"    let q = [{BIG} for i in range(8)]\n    q.pop(0)\n    for i in range(9) {{ q.append([i]) }}\n    q.clear()\n{AFTER}, len(q))",
    "a list is emptied by pop": f"    let q = [{BIG} for i in range(8)]\n    while len(q) > 0 {{ q.pop() }}\n{AFTER}, len(q))",
    "a queue is not needed any more": f"    let q = [{BIG} for i in range(8)]\n    q.pop(0)\n    print(len(q))\n{AFTER})",
    "a list is not needed any more": f"    let q = [{BIG} for i in range(8)]\n    print(len(q))\n{AFTER})",
    "a map grows out of its place": f"    let q = {{i: {BIG} for i in range(4)}}\n    q[9] = []\n    for i in range(4) {{ q.remove(i) }}\n{AFTER}, len(q))",
    "a map with keys of text grows": f"    let q = {{str(i): {BIG} for i in range(4)}}\n    q[\"9\"] = []\n    for i in range(4) {{ q.remove(str(i)) }}\n{AFTER}, len(q))",
    "a map is cleared": f"    let q = {{i: {BIG} for i in range(4)}}\n    q.clear()\n{AFTER}, len(q))",
    "a map with keys of text is cleared": f"    let q = {{str(i): {BIG} for i in range(4)}}\n    q.clear()\n{AFTER}, len(q))",
    "a map is not needed any more": f"    let q = {{str(i): {BIG} for i in range(4)}}\n    print(len(q))\n{AFTER})",
    "one character of a long text": "\n".join(f"    let c{i} = (str({i} + len(args())) * 6000000)[:1]" for i in range(8)) + f"\n    print(c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)\n{AFTER})",
    "the pieces of a text": "\n".join(f"    let f{i} = (str({i} + len(args())) * 6000000 + \",b\").split(\",\")\n    print(len(f{i}[0]), f{i}[1])" for i in range(8)) + f"\n{AFTER})",
    "a loop with a split is left": f"    for i in range(3) {{\n        let f = (str(i) * 40000000 + \",b\").split(\",\")\n        print(len(f[0]), f[1])\n    }}\n{AFTER})",
    "a loop with a split in a loop": f"    let last = \"\"\n    for i in range(3) {{\n        for j in range(2) {{\n            let f = (str(i) * 40000000 + \",b\").split(\",\")\n            last = f[1]\n        }}\n        let r = [{BIG} for i in range(12)]\n        print(len(r), last)\n    }}",
    "a long piece of a small part of a large text": "    let seen: {str: int} = {}\n    for i in range(12) {\n        let file = (\"x\" * 60 + f\"{i:04d}\\tb\\n\") * 150000\n        let line = file[:66]\n        let p = line.split(\"\\t\")\n        seen[p[0]] = i\n    }\n    print(len(seen))",
    # The first function has more values than registers and leaves the addresses of large lists in its frame; the second runs for long on the same
    # words of the stack and never fills its places.
    "places that are never filled": "    print(leave(len(args())))\n    print(long(len(args()) + 50))\n}\n\nfn leave(n: int) -> int {\n"
        + "\n".join(f"    let a{i} = [n + {i}] * 500000" for i in range(40)) + "\n    return " + " + ".join(f"len(a{i}) + a{i}[n]" for i in range(40)) + """
}

fn long(n: int) -> int {
    let r: [[int]] = []
    let t = 0
    for i in range(n) {
        r.append([i] * 500000)
        if i > 1000 {
            let f = str(i).split(",")
            let g = (str(i) + "-").split("-")
            let u = (str(i) + ";" + str(t)).split(";")
            t += len(f[0]) + len(g[0]) + len(u[0]) + len(f) + len(g) + len(u)
        }
    }
    return len(r) + t""",
}
bad = 0
with tempfile.TemporaryDirectory() as d:
    for name, body in PROGRAMS.items():
        open(f"{d}/p.zepto", "w").write(f"fn main() {{\n{body}\n}}\n")
        alive, out = [], []
        for mode in "01":
            b = subprocess.run([ZC, "build", f"{d}/p.zepto", "-o", f"{d}/p{mode}"], env={**os.environ, "ZEPTO_ESCAPE": mode, "ZEPTO_RT": RT}, capture_output=True, text=True)
            if b.returncode: sys.exit(f"{name}: {b.stderr}")
            subprocess.run([ZC, "emit-ir", f"{d}/p.zepto", "-o", f"{d}/p.ir"], env={**os.environ, "ZEPTO_ESCAPE": mode, "ZEPTO_RT": RT}, check=True)
            if any(w in open(f"{d}/p.ir").read() for w in (" list_new_in ", " map_empty_at ", " strSlice_at ", " str_split__at ")) != (mode == "1"): sys.exit(f"{name}: nothing to compare, nothing has a place with this compiler")
            r = subprocess.run([f"{d}/p{mode}"], env={**os.environ, "ZEPTO_GC_STATS": "1"}, capture_output=True, text=True, timeout=60)
            out.append(r.stdout); alive.append(int(re.search(r"(\d+) bytes alive at most", r.stderr)[1]) / 1e6)
        ok = out[0] == out[1] and alive[1] <= alive[0] + 6
        bad += not ok
        print(f"{'ok  ' if ok else 'FAIL'} {name}: at most {alive[0]:.0f} MB alive without the step, {alive[1]:.0f} MB with it{'' if out[0] == out[1] else ', and other output'}", flush=True)
sys.exit(bad > 0)
