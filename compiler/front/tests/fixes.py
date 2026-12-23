#!/usr/bin/env python3
"""The exact fixes of `check --json` (compiler/front/fix.zepto), applied until none is left.

usage: fixes.py ZC PATH OUT              repairs a copy of PATH (a .zepto file or a folder) and lists the fixes;
                                         exit status 0 if the result compiles
       fixes.py ZC --spoil FILE... | @LIST   LIST: a file with one path per line
--spoil puts the mistakes that models make into programs that compile and lets the fixes undo them. For each kind
it prints how many came back as they were and how many keep an error without a fix. If a fix changed anything but
such a mistake, or a mistake into something else than what stood there, the program is WRONG: it is shown, and the
exit status is 1. That no fix is given where one would be wrong (`!a == b`) is tested in unit.zepto.
"""
import concurrent.futures, json, os, pathlib, re, shutil, subprocess, sys, tempfile


def check(zc, path):
    r = subprocess.run([zc, "check", "--json", str(path)], capture_output=True, text=True, timeout=120)
    if r.returncode and not r.stdout.strip():  # not about the program: `import go`, a path that cannot be read
        return [{"file": "", "message": r.stderr.strip()}]
    return json.loads(r.stdout) if r.stdout.strip() else []


def edit(data, fixes):
    """data with all fixes of one file. Columns count bytes from 1; the text up to the end goes away."""
    starts = [0] + [i + 1 for i, c in enumerate(data) if c == 10]

    def at(line, col):
        i = starts[line - 1] + col - 1
        assert starts[line - 1] <= i < (starts + [len(data) + 1])[line], f"there is no {line}:{col}"
        return i

    spans = sorted((at(f["line"], f["col"]), at(f["end_line"], f["end_col"]), f["text"]) for f in fixes)
    for a, b in zip(spans, spans[1:]):
        assert a[1] <= b[0], f"two fixes overlap: {a} {b}"
    for a, b, text in reversed(spans):
        assert a <= b, (a, b)
        data = data[:a] + text.encode() + data[b:]
    return data


def repair(zc, path):
    """Edits path in place until no fix is left. Returns the errors that remain, and those that had a fix."""
    path, made = pathlib.Path(path), []
    while True:  # the lexer reports one `||` for each declaration, so this may take many rounds
        errors = check(zc, path)
        by_file = {}
        for e in errors:
            if "fix" in e:
                by_file.setdefault(e["file"], []).append(e)
        if not by_file:
            return errors, made
        for name, es in by_file.items():
            f = path / name if path.is_dir() else path
            f.write_bytes(edit(f.read_bytes(), [e["fix"] for e in es]))
            made += es
        assert len(made) < 10000, f"{path}: there are always more fixes"


def tokens(zc, path, data):
    """(kind, start, end, text, inside an f-string) of each token."""
    r = subprocess.run([zc, "tokens", str(path)], capture_output=True)
    starts, out = [0] + [i + 1 for i, c in enumerate(data) if c == 10], []
    for l in r.stdout.decode("utf-8", "replace").split("\n") if r.returncode == 0 else []:
        m = re.match(r"( *)(\w+) (\d+):(\d+) \d+:\d+ (\d+) (\d+) ", l)
        if m:
            a = starts[int(m[3]) - 1] + int(m[4]) - 1
            b = a + int(m[6]) - int(m[5])
            out.append((m[2], a, b, data[a:b].decode("utf-8", "replace"), m[1] != ""))
    return out


def closing(ts, i):
    depth = 0
    for j in range(i, len(ts)):
        if ts[j][0] == "op":
            depth += (ts[j][3] in "([{") - (ts[j][3] in ")]}")
            if depth == 0:
                return j


def top(data, t, word):
    return t[0] == "keyword" and t[3] == word and (t[1] == 0 or data[t[1] - 1] == 10)


# Each kind of mistake: a function that gives lists of edits (start, end, new text), one list per spoiled copy.
def and_or(data, ts):
    yield [(a, b, "&&" if t == "and" else "||") for k, a, b, t, _ in ts if k == "keyword" and t in ("and", "or")]


def glued(data, ts):  # a&&b
    yield [(p[2], n[1], "&&" if t[3] == "and" else "||") for p, t, n in zip(ts, ts[1:], ts[2:])
           if t[0] == "keyword" and t[3] in ("and", "or") and p[0] != "nl" and n[0] != "nl"]


def bang(data, ts):
    yield [(t[1], n[1], "!") for p, t, n in zip(ts, ts[1:], ts[2:]) if t[0] == "keyword" and t[3] == "not" and n[3] != "in" and p[3] != "is"]


def small(data, ts):
    new = {"true": "True", "false": "False", "none": "None"}
    yield [(a, b, new[t]) for k, a, b, t, _ in ts if k == "keyword" and t in new]


def delete(data, ts):  # the statement x.pop(k)
    es = []
    for i, (k, a, b, t, inside) in enumerate(ts):
        if k == "ident" and t == "pop" and not inside and ts[i - 1][3] == "." and ts[i + 1][3] == "(":
            end, start = closing(ts, i + 1), i - 1
            while ts[start - 1][0] != "nl" and ts[start - 1][3] not in ("{", "}"):
                start -= 1
            words = {x[3] for x in ts[start:i - 1] if x[0] != "str"}
            if end > i + 2 and not words & {"let", "return", "=", "+=", "("} and (ts[end + 1][0] == "nl" or ts[end + 1][3] == "}"):
                es += [(ts[start][1], ts[start][1], "del "), (ts[i - 1][1], ts[i + 1][2], "["), (ts[end][1], ts[end][2], "]")]
    yield es


def forward(data, ts):  # declares every function before the first line of code, as C does
    heads = [data[t[1]:data.index(b"\n", t[1])].decode() for t in ts if top(data, t, "fn")]
    heads = [h[:-1].rstrip() for h in heads if h.endswith("{") and not h.startswith("fn main(")]
    first = min((t[1] for t in ts if any(top(data, t, w) for w in ("fn", "struct", "enum", "let"))), default=0)
    if heads:
        yield [(first, first, h + "\n") for h in sorted(heads)]


def twice(data, ts):
    found = [data[t[1]:ts[closing(ts, i + 2)][2]].decode() for i, t in enumerate(ts) if top(data, t, "struct") and ts[i + 2][3] == "{"]
    if found:
        yield [(len(data), len(data), "\n" + s) for s in sorted(found)] + [(len(data), len(data), "\n")]


KINDS = [and_or, glued, bang, small, delete, forward, twice]


def undone(data, edits, now):
    """Whether now is data in which each edit still stands or is undone. Spaces do not count."""
    bare = lambda b: re.sub(rb"\s", b"", b)
    at, pattern = 0, b""
    for a, b, text in edits:
        pattern += re.escape(bare(data[at:a])) + b"(?:" + re.escape(bare(text.encode())) + b"|" + re.escape(bare(data[a:b])) + b")"
        at = b
    return re.fullmatch(pattern + re.escape(bare(data[at:])), bare(now)) is not None


def spoil(zc, path):
    data, out = pathlib.Path(path).read_bytes(), []
    if check(zc, path):
        return out
    ts = tokens(zc, path, data)
    plain = lambda ts: [t[3] for t in ts if t[0] != "nl"]
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "main.zepto"
        for kind in KINDS:
            for edits in kind(data, ts):
                bad, edits = data, sorted(edits)
                for a, b, text in reversed(edits):
                    bad = bad[:a] + text.encode() + bad[b:]
                if bad == data:
                    continue
                f.write_bytes(bad)
                left, made = repair(zc, f)
                now = f.read_bytes()
                if not left and plain(tokens(zc, f, now)) == plain(ts):
                    how = "as before"
                else:
                    how = "with an error without a fix" if left and undone(data, edits, now) else "WRONG"
                out.append((kind.__name__, how, path))
    return out


def main(args):
    if len(args) > 2 and args[1] == "--spoil":
        zc, files = os.path.abspath(args[0]), args[2:]
        if files[0].startswith("@"):
            files = [l for l in open(files[0][1:]).read().split("\n") if l]
        with concurrent.futures.ThreadPoolExecutor(5) as pool:
            rows = [r for rs in pool.map(lambda f: spoil(zc, f), files) for r in rs]
        for kind in KINDS:
            of = [how for k, how, _ in rows if k == kind.__name__]
            print(f"{kind.__name__:8} {len(of):5} spoiled:", ", ".join(f"{of.count(h)} {h}" for h in ("as before", "with an error without a fix", "WRONG") if h in of))
        wrong = [r for r in rows if r[1] == "WRONG"]
        for k, _, path in wrong:
            print("WRONG:", k, path)
        return 1 if wrong or not rows else 0
    if len(args) != 3:
        sys.exit(__doc__)
    zc, src, out = args
    (shutil.copytree if os.path.isdir(src) else shutil.copy)(src, out)
    left, made = repair(zc, out)
    for e in made:
        f = e["fix"]
        print(f"{e['file']}:{f['line']}:{f['col']} to {f['end_line']}:{f['end_col']}: {f['text']!r}  ({e['message']})")
    print(f"{len(made)} fixes, {len(left)} errors left")
    return 1 if left else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
