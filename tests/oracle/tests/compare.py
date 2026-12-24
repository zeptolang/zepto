# Runs programs through Zepto and through the oracle, one after the other. compare.py [-v] FILE-or-FOLDER ...
import subprocess, sys, os, shutil, tempfile
H = os.path.dirname(os.path.abspath(__file__))
O = os.path.join(H, "../_build/oracle"); Z = os.environ.get("ZEPTO") or os.path.join(H, "../../../build/zepto/bin/zepto")
W = tempfile.mkdtemp(prefix="oracle-cmp-")
def run(tool, f):
    d = os.path.join(W, "d"); shutil.rmtree(d, ignore_errors=True); os.mkdir(d)
    p = os.path.join(d, "main.zepto"); shutil.copy(f, p)
    i = f[:-6] + ".in"; data = open(i, "rb").read() if os.path.exists(i) else b""
    for _ in range(4):
        def go(cmd):
            try: r = subprocess.run([tool, cmd, "main.zepto"], cwd=d, input=data if cmd == "run" else b"", capture_output=True, timeout=60)
            except subprocess.TimeoutExpired: return None
            return r
        r = go("run")
        if r is None: return "timeout", b"", b""
        if r.returncode in (-9, 137): continue
        if tool == O:
            k = {2: "refused", 77: "unsupported", 70: "FAULT"}.get(r.returncode, "ran")
            if k == "refused" and not r.stderr.startswith(b"refused:"): k = "ran"
        else: # zepto: a program that check refuses never ran
            k = "ran"
            if r.returncode:
                c = go("check"); k = "refused" if c is None or c.returncode else "ran"
        return k + (" " + ("0" if r.returncode == 0 else "error") if k == "ran" else ""), r.stdout, r.stderr
    return "killed", b"", b""
if __name__ == "__main__":
    a = sys.argv[1:]; v = "-v" in a; a = [x for x in a if x != "-v"]
    fs = []
    for x in a: fs += sorted(os.path.join(x, f) for f in os.listdir(x) if f.endswith(".zepto")) if os.path.isdir(x) else [x]
    n = {"same": 0, "unsupported": 0, "differ": 0}
    for f in fs:
        o = run(O, f)
        if o[0] == "unsupported": n["unsupported"] += 1; print("unsupported", os.path.relpath(f), o[2].decode()[-40:].strip()) if v else None; continue
        z = run(Z, f)
        import re
        norm = lambda b: re.sub(rb"(index out of range \[-?\d+\]) with length \d+", rb"\1", b)  # words of errors do not count
        if o[0] == z[0] and norm(o[1]) == norm(z[1]): n["same"] += 1; continue
        n["differ"] += 1
        print("DIFFERS", os.path.relpath(f), "| zepto", z[0], "| oracle", o[0])
        zl, ol = z[1].decode("utf8", "replace").split("\n"), o[1].decode("utf8", "replace").split("\n")
        for i in range(max(len(zl), len(ol))):
            p, q = zl[i] if i < len(zl) else "<end>", ol[i] if i < len(ol) else "<end>"
            if p != q: print(f"   line {i+1}: zepto  {p[:230]}\n   {' ' * len(str(i+1))}      oracle {q[:230]}"); break
        for t, e in (("zepto", z[2]), ("oracle", o[2])):
            e = e.decode("utf8", "replace").strip().split("\n")
            if e[0]: print("   ", t + ":", " / ".join(e[-2:])[:260])
    print(n); shutil.rmtree(W)
