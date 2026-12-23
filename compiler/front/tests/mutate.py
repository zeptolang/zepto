"""Writes spoiled copies of programs that compile, each with one small change that is usually a type error,
for comparing the error messages of two checkers (diff.sh).   usage: mutate.py ZEPTO OUTDIR FILE... | @LIST
The places are found with `zc tokens`, of the compiler in lib/zepto beside ZEPTO; the choice is random but fixed by the name of the file.
MUTANTS=N in the environment makes N copies per kind of change and file (default 1)."""
import hashlib, os, random, subprocess, sys

zepto, out, files = sys.argv[1], sys.argv[2], sys.argv[3:]
if len(files) == 1 and files[0].startswith("@"):  # @LIST: a file with one path per line
    files = open(files[0][1:]).read().splitlines()
os.makedirs(out, exist_ok=True)
zc = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(zepto))), "lib", "zepto", "zc")


def tokens(path):
    text = subprocess.run([zc, "tokens", path], capture_output=True).stdout.decode("utf-8", "replace")
    toks = []
    for line in text.split("\n"):  # not splitlines: a token may hold \x0c or \u2028 as it is
        if line == "" or line.startswith(" ") or line.startswith("comment") or line.startswith("error"):
            continue
        kind, _, _, off, end, _ = line.split(" ", 5)
        toks.append((kind, int(off), int(end), None))
    return toks


# each kind: which tokens it applies to, and what it puts in place of the token's text
KINDS = {
    "name": (lambda t, s, prev, nxt: t[0] == "ident", lambda s: s + "_q"),
    "int": (lambda t, s, prev, nxt: t[0] == "int" and prev != ".", lambda s: '"s"'),
    "str": (lambda t, s, prev, nxt: t[0] == "str" and s.startswith('"'), lambda s: "7"),
    "bool": (lambda t, s, prev, nxt: s in ("true", "false"), lambda s: "1"),
    "eq": (lambda t, s, prev, nxt: s == "==", lambda s: "<"),
    "plus": (lambda t, s, prev, nxt: s == "+", lambda s: "*"),
    "method": (lambda t, s, prev, nxt: s == ")" and nxt not in ("{", "=>", "->"), lambda s: ").nope()"),
    "arg": (lambda t, s, prev, nxt: s == "(" and prev not in ("fn", "") and nxt != ")", lambda s: "(1, "),
    "unwrap": (lambda t, s, prev, nxt: t[0] == "ident" and nxt in (")", ",", "]") and prev not in (".", "fn"), lambda s: s + "!"),
    "field": (lambda t, s, prev, nxt: t[0] == "ident" and nxt == "." , lambda s: s + ".q"),
}

per_kind = int(os.environ.get("MUTANTS", "1"))  # places per kind of change and file
n = 0
for path in files:
    if subprocess.run([zepto, "check", path], capture_output=True).returncode != 0:
        continue
    src = open(path, "rb").read()
    toks = tokens(path)
    texts = [src[o:e].decode("utf-8", "replace") for _, o, e, _ in toks]
    rnd = random.Random(hashlib.sha256(path.encode()).hexdigest())
    for kind, (fits, change) in KINDS.items():
        sites = [i for i, t in enumerate(toks) if fits(t, texts[i], texts[i - 1] if i > 0 else "", texts[i + 1] if i + 1 < len(texts) else "")]
        for i in rnd.sample(sites, min(per_kind, len(sites))):
            _, o, e, _ = toks[i]
            n += 1
            mutant = src[:o] + change(texts[i]).encode() + src[e:]
            with open(os.path.join(out, f"{n:05d}-{kind}.zepto"), "wb") as f:
                f.write(mutant)
print(n, "mutants")
