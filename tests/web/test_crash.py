"""What the service does when the disk fails, and what it refuses to start on.

    python3 tests/web/test_crash.py path/to/zepto

- a full disk: the change is refused with 500 and undone, no half line stays in the file, and the
  next change after there is room again is stored (the limit is the file size limit of the process);
- an fsync that fails (the runtime of tests/test_runtime.sh, ZEPTO_TEST_RT, fails it while a file named by
  ZEPTO_TEST_FSYNC exists; without that runtime this part is left out): the answers
  that waited become 500, the service goes back to what is on the disk; if the refused lines cannot be
  cut off for good either, the requests that waited get no answer, changes answer 503 and
  reads keep working until the disk takes a write again; nothing that was refused comes back;
- a second service on the same data folder does not start;
- two rows with the same unique value in the file: the service does not start and names both.
"""
import os, shutil, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from hunt_lib import hooks
from webtest import Server

hooked = hooks()
tmp = tempfile.mkdtemp(prefix="crash-")
binary, flag = os.path.join(tmp, "store"), os.path.join(tmp, "fail")
subprocess.run([os.path.abspath(sys.argv[1]), "build", Path(__file__).resolve().parent / "store.zepto", "-o", binary], check=True, env=hooked)
os.environ["ZEPTO_TEST_FSYNC"] = flag
s = Server([binary]).start()
f = Path(s.dir, "tables.jsonl")
checks = 0

def check(ok, what, *more):
    global checks
    checks += 1
    if not ok: print("FAILED:", what, *more); s.close(); sys.exit(1)

def names(): return [i["name"] for i in s.get("/items").json()]
def add(name): return s.post("/items", json={"name": name})

# --- a full disk ---
check(add("a").status == 201 and add("b").status == 201, "two items")
if hasattr(__import__("resource"), "prlimit"):
    import resource
    size = f.stat().st_size
    resource.prlimit(s.proc.pid, resource.RLIMIT_FSIZE, (size + 20, resource.RLIM_INFINITY))
    full = [add(f"full{i}").status for i in range(3)]
    check(all(x == 500 for x in full), "a change that does not fit on the disk is refused with 500", full)
    check(names() == ["a", "b"], "the refused changes are undone", names())
    check(f.stat().st_size == size and f.read_bytes().endswith(b"]]\n"), "no half line stays in the file", f.read_bytes()[-80:])
    resource.prlimit(s.proc.pid, resource.RLIMIT_FSIZE, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    again = add("c")
    check(again.status == 201 and again.json()["id"] == 3, "with room again the next change is stored, under the next id", again.status, again.text)
    s.restart()
    check(names() == ["a", "b", "c"], "after a restart", names())
else:
    check(add("c").status == 201, "a third item"); print("no prlimit here: the full disk was not tested")

# --- an fsync that fails ---
if hooked:
    Path(flag).write_text("1") # one fsync fails, that of the cut does not
    check(add("lost").status == 500, "an answer whose change is not on the disk is 500")
    check(names() == ["a", "b", "c"] and b"lost" not in f.read_bytes(), "the change is undone, also in the file", names())
    Path(flag).write_text("") # every fsync fails: a power loss may bring the lines back that were cut off
    lost = s.parallel([lambda i=i: add(f"lost{i}").status for i in range(8)])
    check(0 in lost, "an answer that nobody can give is not given: the connection is closed", lost)
    check(all(x in (0, 503) for x in lost), "no change is confirmed or denied while the disk fails", lost)
    got = s.get("/items")
    check(got.status == 200 and [i["name"] for i in got.json()] == ["a", "b", "c"], "reads keep working and show what is on the disk", got.status, got.text)
    check(add("refused").status == 503, "changes answer 503 while the disk fails")
    check(s.post("/inc/1").status == 503 and s.get("/items/1").json()["n"] == 0, "also changes of rows")
    os.unlink(flag)
    back = add("d")
    check(back.status == 201 and back.json()["id"] == 4, "the disk works again: the change is stored", back.status, back.text)
    check(names() == ["a", "b", "c", "d"], "nothing that was refused came back", names())
    check("cannot store the data" in s.output(), "the failure is in the log", s.output())
else:
    check(add("d").status == 201, "a fourth item")
s.restart()
check(names() == ["a", "b", "c", "d"], "after a restart", names())

# --- a second service on the same folder ---
before = {p.name: p.read_bytes() for p in Path(s.dir).iterdir()}
p = subprocess.run([binary, "1", s.dir], capture_output=True, text=True, timeout=30)
check(p.returncode == 1 and "another program is running on this data folder" in p.stderr and p.stderr.endswith("The program did not start and the data was not changed.\n"),
      "a second service on the same data folder does not start", p.returncode, p.stderr)
check({p.name: p.read_bytes() for p in Path(s.dir).iterdir()} == before and add("e").status == 201, "and the first one goes on")

# --- a unique value twice in the file ---
s.stop()
good = f.read_bytes()
f.write_bytes(good + b'[["Item", {"id": 90, "name": "b", "group": null, "tags": [], "counts": {}, "n": 0}]]\n')
p = subprocess.run([binary, "1", s.dir], capture_output=True, text=True, timeout=30)
check(p.returncode == 1 and "rows 2 and 90 of `Item` have the same `name` (\"b\"), and the column is `unique`" in p.stderr, "a unique value twice in the file", p.returncode, p.stderr)
check(f.read_bytes().startswith(good), "and the file is left alone")
f.write_bytes(good)
s.start()
check(names() == ["a", "b", "c", "d", "e"], "the service starts on the good file", names())
s.close(); shutil.rmtree(tmp)
print(f"crash: {checks} checks pass")
