# Small snippets, one per line (\n inside a line = new line), through both; "TOP " before a line = whole program.
import sys, os, tempfile
sys.argv, a = [sys.argv[0]], sys.argv[1:]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compare as c
PRE = "struct S { a: int, o: int? }\nenum E { A, B(n: int) }\nfn f(a: int, b: int = 2) -> int { return a - b }\nfn t(s: str, v: int) -> int { print(s, end=\" \"); return v }\n"
t = tempfile.mktemp(suffix=".zepto"); only = "-d" in a
for l in sys.stdin:
    l = l.rstrip("\n")
    if not l: continue
    src = l.replace("\\n", "\n").replace("\\\\", "\\")
    src = src[4:] if src.startswith("TOP ") else PRE + "fn main() { " + src + " }\n"
    open(t, "w").write(src)
    z, o = c.run(c.Z, t), c.run(c.O, t)
    same = z[:2] == o[:2]
    if same and only: continue
    def show(r):
        e = [x for x in r[2].decode("utf8", "replace").strip().split("\n") if x]
        m = next((x for x in e if "error" in x), e[0] if e else "")
        return r[0] + " | " + r[1].decode("utf8", "replace").strip()[:200].replace("\n", " / ") + (" | " + m[-130:] if r[0] != "ran 0" else "")
    print(("=  " if same else "## ") + l[:170])
    if same: print("     ", show(z))
    else: print("     Z:", show(z)); print("     O:", show(o))
os.remove(t)
