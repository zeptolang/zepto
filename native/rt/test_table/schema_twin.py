"""A program twice: as the Go compiler builds it, and its declarations in harness_schema. Both open copies of the same data
folder, and what they say, how they end and every file afterwards must be the same.

As a command it stands in for the compiler in the tests of the Go build:

    TWIN=folder python3 tests/web/test_schema_cases.py native/rt/test_table/schema_zepto

The program that it builds first compares the two on copies of the folder, adds a line to $TWIN/log, and then is the Go
program. ZEPTO_HOME is a folder with the last compiler written in Go, 0.2.6, as build/zepto and, on macOS, build/zepto-mac.
The folder $TWIN holds the programs by the hash of their source and lies inside the folder that the container sees.
"""
import fcntl, hashlib, json, os, pickle, re, shutil, subprocess, sys, tempfile, threading
from pathlib import Path
from schema_decl import declarations, source_parts

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]                                      # this repository
HOME = Path(os.environ.get("ZEPTO_HOME", ROOT.parent.parent / "zepto")).resolve()
TWIN = Path(os.environ.get("TWIN", ROOT / "build/twin")).resolve()
MAC = sys.platform == "darwin"
CHECKER = HOME / ("build/zepto-mac" if MAC else "build/zepto")
DX, HEAVY = (ROOT.parent / "bin" / x for x in ("dx", "heavy"))


def key_of(files): return hashlib.sha1(json.dumps([files, (HOME / "build/zepto").stat().st_size], sort_keys=True).encode()).hexdigest()[:16]


def build_all(programs, heavy=True):
    """programs: list of {path: text}. Returns the folders $TWIN/KEY with `go` and decl.json."""
    out, missing = [], []
    for files in programs:
        d = TWIN / key_of(files); out.append(d)
        if (d / "decl.json").exists() or d in missing: continue
        if (d / "go").exists(): # a build that was stopped later
            declare(d); continue
        shutil.rmtree(d, ignore_errors=True); missing.append(d)
        for name, text in files.items():
            p = d / "src" / name; p.parent.mkdir(parents=True, exist_ok=True); p.write_text(text)
    if not missing: return out
    sh = f'''cd "$0" && export ZEPTO_RUNTIME_TESTS=1 CGO_ENABLED=0 {"GOOS=darwin GOARCH=arm64" if MAC else ""} && cat list-{os.getpid()} | xargs -P 5 -I K sh -c 'cd K/src && set -- * && {{ [ $# = 1 ] || set -- .; }} && "{HOME}/build/zepto" build "$1" -o ../go 2>../error || echo K failed' '''
    (TWIN / f"list-{os.getpid()}").write_text("".join(d.name + "\n" for d in missing))
    cmd = ["sh", "-c", sh, str(TWIN)]
    r = subprocess.run([str(HEAVY if heavy and len(missing) > 8 else DX), *cmd] if MAC else cmd, capture_output=True, text=True, cwd=TWIN)
    os.remove(TWIN / f"list-{os.getpid()}")
    for d in missing:
        if not (d / "go").exists(): raise SystemExit(f"{d}: does not compile: " + ((d / "error").read_text() if (d / "error").exists() else r.stdout + r.stderr))
        declare(d)
    return out


def declare(d):
    files = sorted(p for p in (d / "src").rglob("*.zepto"))
    path = files[0] if len(files) == 1 else d / "src"
    go = subprocess.run([str(CHECKER), "emit", str(path)], capture_output=True, text=True, check=True).stdout
    decl = declarations([f.read_text() for f in files], go)
    decl["file"] = files[0].name
    decl["serve"] = next(i for i, l in enumerate(files[0].read_text().split("\n"), 1) if "serve(" in l) if len(files) == 1 else 1
    (d / "decl.tmp").write_text(json.dumps(decl)); (d / "decl.tmp").rename(d / "decl.json")


def build(src, name="p.zepto"): return build_all([{name: src}])[0]


# --- comparing ---

EPOCH = re.compile(rb'^\["zepto-data", 2, \{"file": "([0-9a-f]{16})"')


def folder(d):
    """The files of a folder with their contents; names with a time get a number instead, in the order of the contents."""
    out, kept = {}, []
    for p in sorted(Path(d).iterdir()):
        if re.fullmatch(r"tables\.jsonl\.before-\d+(-\d+)?", p.name): kept.append(p.read_bytes())
        else: out[p.name] = EPOCH.sub(b"EPOCH", p.read_bytes(), count=1) if p.name in ("tables.jsonl", "tables.jsonl.new") else p.read_bytes()
    for i, b in enumerate(sorted(kept)): out[f"before {i}"] = b
    return out


def run(cmd, d, env=None, timeout=120):
    """Runs a program on a copy of the folder d, as `d`: (exit status, stdout, stderr, the files afterwards, the copy)."""
    box = tempfile.mkdtemp(prefix="twin-"); shutil.copytree(d, box + "/d", symlinks=True)
    p = subprocess.run([str(c) for c in cmd], cwd=box, capture_output=True, timeout=timeout, env={**{k: v for k, v in os.environ.items() if k != "ZEPTO_TEST_KILL"}, **(env or {})})
    err = re.sub(r"(kept as tables\.jsonl\.before-)\d+(-\d+)?", r"\1TIME", p.stderr.decode("utf-8", "replace"))
    if p.returncode < 0: err = re.sub(r"fatal error: all goroutines are asleep.*", "", err, flags=re.S) # Go while it waits for its own SIGKILL
    code, out = p.returncode, p.stdout.decode("utf-8", "replace")
    m = re.search(r"runtime error: listen tcp: address 99999: invalid port\n    at [^\n]*\n(    at [^\n]*\n)*$", err) # it has opened its data
    if m: code, out, err = 0, out + "opened\n", err[:m.start()]
    return code, out, err, folder(box + "/d"), box


def run_go(d, data, env=None):
    """What the Go program does with a folder. It is kept in $TWIN/cache: the same files give the same result."""
    h = hashlib.sha1(repr((d.name, env, sorted(folder(data).items()))).encode()).hexdigest(); c = TWIN / "cache" / h[:2] / h
    def epoch(): p = Path(data, "tables.jsonl"); m = p.exists() and EPOCH.match(p.read_bytes()); return m[1] if m else b"none"
    if c.exists(): # only the epoch of the file may be another one: it is in the copy that is kept
        *x, files, old = pickle.loads(c.read_bytes()); box = tempfile.mkdtemp(prefix="twin-"); os.mkdir(box + "/d")
        for n, b in files.items(): Path(box, "d", n).write_bytes(b.replace(old, epoch()))
        return (*x, folder(box + "/d"), box)
    x = run([d / "go", "99999", "d"], data, env)
    c.parent.mkdir(parents=True, exist_ok=True); tmp = c.with_suffix(f".{os.getpid()}-{threading.get_ident()}")
    tmp.write_bytes(pickle.dumps((*x[:3], {p.name: p.read_bytes() for p in Path(x[4], "d").iterdir()}, epoch()))); tmp.rename(c)
    return x


def harness(): return os.environ.get("HARNESS", str(TWIN / "harness"))


def compare(d, data, env=None, again=True):
    """None if both builds do the same with a folder, or what differs. again: they are started a second time."""
    a, b = run_go(d, data, env), run([harness(), d / "decl.json", "d"], data, env)
    try:
        for what, x, y in zip(("exit status", "stdout", "stderr", "files"), a, b):
            if x != y:
                if what == "stderr" and sorted(x.splitlines()) == sorted(y.splitlines()) and "has already run on this data" in x: continue # Go goes over a map there
                return {"what": what, "go": a[:3], "native": b[:3], "files": [{k: v.decode("utf-8", "replace")[:3000] for k, v in z[3].items()} for z in (a, b)]}
        new = [EPOCH.match((Path(x[4]) / "d/tables.jsonl").read_bytes()) for x in (a, b) if x[0] == 0]
        if len(new) == 2 and (None in new or new[0][1] == new[1][1] and not (Path(data) / "tables.jsonl").exists()): return {"what": "epoch"}
        if again and (a[0] == 0 or env):
            x = compare(d, a[4] + "/d", None, False)
            if x: return {**x, "what": "second start: " + x["what"]}
            x = compare(d, b[4] + "/d", None, False)
            if x: return {**x, "what": "second start on the file of the other: " + x["what"]}
        return None
    finally:
        for x in (a, b): shutil.rmtree(x[4], ignore_errors=True)


def log(entry):
    with open(TWIN / "log", "a") as f:
        fcntl.flock(f, fcntl.LOCK_EX); f.write(json.dumps(entry) + "\n")


def main():
    a = sys.argv[1:]
    if a[0] == "run": # KEY PORT DIR
        d, data = TWIN / a[1], a[3]
        if os.path.isdir(data):
            env = {"ZEPTO_TEST_KILL": os.environ["ZEPTO_TEST_KILL"]} if "ZEPTO_TEST_KILL" in os.environ else None
            log({"program": a[1], "kill": bool(env), "bad": compare(d, data, env)})
        os.execv(d / "go", [str(d / "go"), *a[2:]])
    if a[0] != "build": os.execv(CHECKER, [str(CHECKER), *a])
    path, out = Path(a[1]), a[a.index("-o") + 1]
    files = {path.name: path.read_text()} if path.is_file() else {str(p.relative_to(path)): p.read_text() for p in path.rglob("*.zepto")}
    code = subprocess.run([str(CHECKER), "check", str(path)], capture_output=True, text=True)
    if code.returncode: sys.stderr.write(code.stderr); sys.exit(code.returncode)
    d = build_all([files], heavy=False)[0]
    Path(out).write_text(f'#!/bin/sh\nexec env TWIN="{TWIN}" python3 "{HERE}/schema_twin.py" run {d.name} "$@"\n'); os.chmod(out, 0o755)


if __name__ == "__main__": main()
