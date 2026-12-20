"""Two programs on one folder, folders that cannot be used, a file that may not grow: the C runtime beside the Go build.
  folder.py ACC_GO REAL      in the container"""
import resource; resource.setrlimit(resource.RLIMIT_CORE, (0, 0))  # no core files of crashes
import json, os, re, resource, shutil, signal, subprocess, sys, tempfile, time
GO, C = sys.argv[1], sys.argv[2]
BOX = tempfile.mkdtemp(prefix="folder-"); bad = 0
add = lambda n, note="": json.dumps([{"k": "add", "t": "Team", "v": {"name": n, "note": note}}]).encode() + b"\n"


def serve(d, **kw): p = subprocess.Popen([C, "serve", d], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kw); return p, p.stdout.readline()
def ask(p, l): p.stdin.write(l); p.stdin.flush(); return p.stdout.readline()
def once(who, d):
    cmd, env = ([GO, "0", d], {"ACC_ONCE": "1"}) if who == "go" else ([C, "once", d], {})
    p = subprocess.run(cmd, capture_output=True, env=dict(os.environ, **env), timeout=20)
    return p.returncode, p.stdout.strip(), "\n".join(l for l in p.stderr.decode().replace(d, "DIR").split("\n") if l and not l.startswith(("    at ", "serving", "goroutine")))
def check(ok, what, *more):
    global bad
    print("ok  " if ok else "BAD ", what, *(str(m)[:300] for m in more), sep="  " if ok else "\n      "); bad += not ok


d = BOX + "/two"; p, _ = serve(d)
ask(p, add("a"))
for who in ("go", "c"):
    r = once(who, d); check(r[0] == 1 and "another program is running" in r[2], f"a second program ({who}) is refused while the C runtime works", r)
check(ask(p, add("b")) == b"200 2\n", "the first goes on")
p.kill(); p.wait()
check(once("go", d)[1] == once("c", d)[1] and once("c", d)[1].count(b'"id"') == 2, "both read what is there after it")
g = subprocess.Popen([GO, "0", d], stderr=subprocess.PIPE); time.sleep(.5)
r = once("c", d); check(r[0] == 1 and "another program is running" in r[2], "the C runtime is refused while Go works", r); g.kill(); g.wait()
whole = open(d + "/tables.jsonl", "rb").read()


def case(name, prepare, same_file=True):
    out = []
    for who in ("go", "c"):
        x = f"{BOX}/x/{who}"; shutil.rmtree(x, ignore_errors=True); os.makedirs(x); open(x + "/tables.jsonl", "wb").write(whole)
        y = prepare(x) or x
        r = once(who, y)
        try: f = re.sub(rb'"file": "[0-9a-f]{16}"', b"", open(x + "/tables.jsonl", "rb").read(), count=1)
        except OSError as e: f = type(e).__name__
        if os.path.isdir(x): os.chmod(x, 0o755)
        left = sorted(os.listdir(x)) if os.path.isdir(x) else None
        out.append((r, f, left))
    check(out[0] == out[1], name, out[0], *([out[1]] if out[0] != out[1] else []))


case("as it is", lambda x: None)
case("a folder that cannot be written", lambda x: os.chmod(x, 0o555))
case("the same without a file", lambda x: (os.remove(x + "/tables.jsonl"), os.chmod(x, 0o555))[0])
case("a file that cannot be written", lambda x: os.chmod(x + "/tables.jsonl", 0o444))
case("a file that cannot be read", lambda x: os.chmod(x + "/tables.jsonl", 0))
case("a folder that cannot be read", lambda x: os.chmod(x, 0o300))
case("the file is a folder", lambda x: (os.remove(x + "/tables.jsonl"), os.mkdir(x + "/tables.jsonl"))[0])
case("the folder is a file", lambda x: x + "/tables.jsonl")
case("a folder in the way of the new file", lambda x: (os.remove(x + "/tables.jsonl"), os.makedirs(x + "/tables.jsonl.new/z"))[0])
case("rests of an earlier rewriting", lambda x: (open(x + "/tables.jsonl.new", "w").write("x"), open(x + "/tables.jsonl.keep", "w").write("x"), None)[2])
case("folders that are not there yet", lambda x: x + "/a/b/c")
case("a dangling link", lambda x: (os.remove(x + "/tables.jsonl"), os.symlink("nowhere", x + "/tables.jsonl"))[0])
case("a half-written last line", lambda x: open(x + "/tables.jsonl", "ab").write(b'[["Team", {"id": 9') and None)

# the file may not grow: whole transactions stay, and later it goes on
d = BOX + "/full"; lim = 3000
p, _ = serve(d, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (lim, resource.RLIM_INFINITY)))
got = [ask(p, add(f"n{i}", "x" * (i % 5) * 60)) for i in range(60)]
ok = [i for i, l in enumerate(got) if l.startswith(b"200")]; no = [l for l in got if not l.startswith(b"200")]
resource.prlimit(p.pid, resource.RLIMIT_FSIZE, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
last = ask(p, add("later")); p.kill(); p.wait()
names = [r["name"] for r in json.loads(once("go", d)[1].split(b"\n")[0])]
check(names == [f"n{i}" for i in ok] + ["later"] and last.startswith(b"200") and no, f"a file that may not grow: {len(ok)} stored, {len(no)} refused", no[0])
print("FOLDER OK" if not bad else f"FOLDER: {bad} BAD"); shutil.rmtree(BOX, ignore_errors=True); sys.exit(bad != 0)
