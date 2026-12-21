"""Format programs and check that nothing but their look changes: the compiler makes the same module of them (ir.py).

    python3 tests/fmt_check.py build/zepto FILE.zepto ...
"""
import collections, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import ir

zepto, files = sys.argv[1], sys.argv[2:]
tmp = Path(tempfile.mkdtemp())

def run(*a):
    return subprocess.run([zepto, *map(str, a)], capture_output=True, text=True)

def compiled(p):  # the exit status, and the module without the lines of its instructions
    try: return 0, ir.emit(zepto, p).same()
    except ir.Failed as e: return e.code, ""

def comments(s):
    return sorted(m.strip("#/ ") for m in re.findall(r"(?m)^\s*(?:#|//).*$|  +#.*$", s) for m in [m.strip()])

def mess_up(s, r):
    out = []
    for l in s.split("\n"):
        if '"""' in s:
            return s
        out.append(r.choice(["", "\t", "   ", " " * 9]) + l.strip() + r.choice(["", "  ", "\t"]))
    return "\n".join(out)

def one(args):
    i, name = args
    src = Path(name).read_text()
    d = tmp / str(i); d.mkdir()
    a, b, c = d / "main.zepto", d / "f" , d / "m"
    b.mkdir(); c.mkdir()
    a.write_text(src); (b / "main.zepto").write_text(src); (c / "main.zepto").write_text(mess_up(src, random.Random(i)))
    code, before = compiled(a)
    f = run("fmt", b / "main.zepto")
    if f.returncode:
        return ("does not parse" if code and "internal" not in f.stderr else "FMT FAILED"), name, f.stderr[:300]
    text = (b / "main.zepto").read_text()
    if compiled(b / "main.zepto") != (code, before):
        return "MEANING CHANGED", name, ""
    if comments(text) != comments(src):
        return "COMMENTS CHANGED", name, str(set(comments(src)) ^ set(comments(text)))[:300]
    run("fmt", c / "main.zepto")
    if (c / "main.zepto").read_text() != text:
        return "DEPENDS ON LAYOUT", name, ""
    return "ok" + (" (has type errors)" if code else ""), name, "same" if text == src else "changed"

with ThreadPoolExecutor(4) as ex:
    res = list(ex.map(one, enumerate(files)))
n = collections.Counter(r[0] for r in res)
for k, name, info in res:
    if not k.startswith("ok"):
        print(k, name, info)
print(dict(n), "already in the standard style:", sum(r[2] == "same" for r in res))
sys.exit(any(k.isupper() for k in n))
