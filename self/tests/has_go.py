"""Prints the programs, of the files and folders named, whose source declares `import go "..."`: found in
the tokens of `ZEPTO emit --tokens` (an `import` that starts a line, then `go` and a string), so that the
same words inside a string or a comment do not count.   usage: has_go.py ZEPTO PATH... | @LIST"""
import os, subprocess, sys

zepto, paths = sys.argv[1], sys.argv[2:]
if len(paths) == 1 and paths[0].startswith("@"):
    paths = open(paths[0][1:]).read().splitlines()


def declares(path):
    out = subprocess.run([zepto, "emit", "--tokens", path], capture_output=True).stdout.decode("utf-8", "replace")
    toks = [l.split(" ", 5) for l in out.split("\n") if l and not l.startswith((" ", "comment", "error"))]
    for i, t in enumerate(toks[:-2]):
        fresh = i == 0 or toks[i - 1][0] == "nl"
        if fresh and t[0] == "ident" and t[5] == '"import"' and toks[i + 1][5] == '"go"' and toks[i + 2][0] == "str":
            return True
    return False


def files(d):  # the .zepto files that count, as zepto finds them: no names that start with . or _
    for root, dirs, names in os.walk(d):
        dirs[:] = sorted(x for x in dirs if not x.startswith((".", "_")) and not os.path.islink(os.path.join(root, x)))
        for n in sorted(names):
            p = os.path.join(root, n)
            if n.endswith(".zepto") and not n.startswith((".", "_")) and not os.path.islink(p):
                yield p


for p in paths:
    if any(declares(f) for f in (files(p) if os.path.isdir(p) else [p])):
        print(p)
