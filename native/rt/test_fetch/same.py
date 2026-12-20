"""same.py INPUT A B: the lines of two outputs that differ (the first ones), and how many agree."""
import sys
def show(l):
    f = l.split(" ")
    if f[0] == "ERR": return "ERR " + bytes.fromhex(f[1].replace("-", "")).decode("utf-8", "replace")
    if f[0] == "OK": return "OK %s type=%s body=%s %s" % (f[1], *[bytes.fromhex(x.replace("-", ""))[:80] for x in f[2:4]], [bytes.fromhex(x.replace("-", "")) for x in f[4:]])
    return " ".join(x if x in ("NO", "0") else repr(bytes.fromhex(x.replace("-", ""))) if all(c in "0123456789abcdef-" for c in x) else x for x in f)
i, a, b = [open(p).read().splitlines() for p in sys.argv[1:4]]
if "xn--" in "".join(bytes.fromhex(x).decode("latin1") for l in a[:2000] for x in l.split(" ") if len(x) > 1 and len(x) % 2 == 0 and all(c in "0123456789abcdef" for c in x)):
    # addresses: known differences. Names with other letters are refused later; a space in the query is sent as %20.
    skip = 0
    for k in range(len(a)):
        f, g = a[k].split(" "), b[k].split(" ")
        if a[k][:5] != "WRITE" and len(f) == 5 == len(g):
            if any(x >= 0x80 for x in bytes.fromhex(f[2].replace("-", ""))): f[1] = g[1] = "-"
            line = bytes.fromhex(f[1].replace("-", "")).split(b"\r\n")[0]
            if line.count(b" ") > 2:
                h = bytes.fromhex(f[1]).replace(line, b"GET " + line[4:-9].replace(b" ", b"%20") + b" HTTP/1.1")
                f[1] = h.hex()
            if f != a[k].split(" "): skip += 1
            a[k], b[k] = " ".join(f), " ".join(g)
        elif a[k].startswith("WRITE idna") and len(g) == 5: a[k] = b[k]; skip += 1
    print("%d lines with a known difference" % skip)
redirects = [k for k in range(min(len(a), len(b))) if a[k] != b[k] and bytes.fromhex(a[k][4:] if a[k][:4] == "ERR " else "").startswith(b"failed to parse Location header")]
if redirects: print("%d answers refused by Go for their Location header (a mistake of Go, see README.md)" % len(redirects))
for k in redirects: a[k] = b[k]
bad = [k for k in range(max(len(a), len(b), len(i))) if k >= len(a) or k >= len(b) or a[k] != b[k]]
n = int(sys.argv[4]) if len(sys.argv) > 4 else 8
for k in bad[:n]:
    print("---", k, i[k][:7], repr(bytes.fromhex(i[k].split(" ")[-1].replace("-", "")))[:300])
    for o in (a, b): print("   ", show(o[k])[:300] if k < len(o) else "(no line)")
print("%d of %d lines the same" % (len(i) - len(bad), len(i)))
sys.exit(bool(bad))
