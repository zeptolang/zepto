#!/usr/bin/env python3
"""check_password(p, none) must take as long as with a hash, else the time of a login tells who has an account. Measured is the CPU
time of a process that checks 12 passwords, the least of 5 runs in turn, so that a busy machine does not matter.
    python3 tests/native/login_time.py ZEPTO        (`ZEPTO build --native FILE -o OUT`)       the last line is LOGIN TIME OK or FAILED"""
import os, subprocess, sys, tempfile
SRC = """fn main() {
    let hash: str? = if args()[0] == "hash" { hash_password("secret123") } else { none }
    for i in range(12) {
        assert not check_password("wrong", hash)
    }
}
"""
def cpu(exe, how):
    p = subprocess.Popen([exe, how]); _, st, ru = os.wait4(p.pid, 0); p.returncode = st
    if st: sys.exit(f"{how}: status {st}\nLOGIN TIME FAILED")
    return ru.ru_utime + ru.ru_stime
with tempfile.TemporaryDirectory() as d:
    open(d + "/t.zepto", "w").write(SRC)
    b = subprocess.run([os.path.abspath(sys.argv[1]), "build", "--native", d + "/t.zepto", "-o", d + "/t"], capture_output=True, text=True)
    if b.returncode: sys.exit(b.stdout + b.stderr + "LOGIN TIME FAILED")
    t = {"none": [], "hash": []}
    for _ in range(5):
        for how in t: t[how].append(cpu(d + "/t", how))
none, some = min(t["none"]) / 12, min(t["hash"]) / 13  # the second also makes the hash
ok = 0.8 < none / some < 1.25
print(f"without a hash {none * 1000:.1f} ms, with one {some * 1000:.1f} ms of CPU for each check"); print("LOGIN TIME", "OK" if ok else "FAILED"); sys.exit(not ok)
