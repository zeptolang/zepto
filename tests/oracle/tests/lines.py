# Every differing line of the output of FILES (compare.py shows only the first). lines.py FILE...
import sys, difflib
sys.path.insert(0, __file__.rsplit("/", 1)[0]); import compare as c
for f in sys.argv[1:]:
    z, o = c.run(c.Z, f), c.run(c.O, f); a, b = (x[1].decode("utf8", "replace").split("\n") for x in (z, o))
    d = [l for l in difflib.unified_diff(a, b, lineterm="", n=0) if l[:2] not in ("--", "++", "@@")]
    print("==", f.split("/")[-1], z[0], "/", o[0], len(d)); [print("  ", l[:170]) for l in d]
