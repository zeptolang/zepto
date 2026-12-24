"""`zepto backup` copies the data of a running service, and `zepto repair` leaves out what cannot be read.

    python3 tests/web/test_backup.py path/to/zepto

While clients add items and count, the data folder is copied again and again. A service started on
a copy must show a state that the first service was in: every item that was confirmed before the copy
began, each with its event (one request stores both), and counters that are neither behind what was
confirmed before the copy nor ahead of what was sent.
"""
import json, os, shutil, subprocess, sys, tempfile, threading, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from webtest import Server

zepto = os.path.abspath(sys.argv[1])
work = tempfile.mkdtemp(prefix="backup-")
subprocess.run([zepto, "build", str(Path(__file__).resolve().parent / "store.zepto"), "-o", work + "/store"], check=True)
checks, failed = 0, 0

def check(ok, what, *more):
    """A failure is said and counted, and the rest is checked all the same."""
    global checks, failed
    checks += 1
    if not ok: failed += 1; print("FAILED:", what, *more)

def tool(*args): return subprocess.run([zepto, *args], capture_output=True, text=True, timeout=120)

def state(folder):
    """What a service shows that is started on a copy of the data."""
    out = []
    def run():      # in a thread of its own: webtest names the log of a service after the thread
        c = Server([work + "/store"]); shutil.rmtree(c.dir); c.dir = folder
        c.start(); out.extend([c.get("/items").json(), c.get("/events").json()]); c.stop(); c.log.close(); os.unlink(c.log.name)
    t = threading.Thread(target=run); t.start(); t.join()
    return out[0], out[1]

s = Server([work + "/store"]).start()
s.post("/items", json={"name": "counter"})
confirmed, sent, counted, stop = [], [0], [0], threading.Event()     # names of confirmed items; increments sent and confirmed
def adds(k):
    n = 0
    while not stop.is_set():
        name = f"k{k}n{n}"; n += 1
        if s.post("/items", json={"name": name}).status == 201: confirmed.append(name)
def counts():
    while not stop.is_set():
        sent[0] += 1
        if s.post("/inc/1").status == 200: counted[0] += 1
threads = [threading.Thread(target=adds, args=(k,)) for k in range(3)] + [threading.Thread(target=counts) for _ in range(2)]
[t.start() for t in threads]
copies = []
for i in range(8):
    had, n0 = len(confirmed), counted[0]
    p = tool("backup", s.dir, f"{work}/copy{i}")
    check(p.returncode == 0 and p.stdout.startswith("copied "), "a copy while the service runs", p.returncode, p.stdout, p.stderr)
    copies.append((f"{work}/copy{i}", list(confirmed[:had]), n0, sent[0] + 2))
stop.set(); [t.join() for t in threads]
for folder, before, n0, n1 in copies:
    check(os.listdir(folder) == ["tables.jsonl"], "the copy is one file", os.listdir(folder))
    items, events = state(folder)
    have = {i["name"] for i in items}
    check(set(before) <= have, "every item confirmed before the copy is in it", sorted(set(before) - have)[:5])
    check(sorted(e["item_id"] for e in events) == sorted(i["id"] for i in items), "every item has its event: a request is copied whole or not at all")
    check(n0 <= items[0]["n"] <= n1, "the counter is between what was confirmed before the copy and what was sent", n0, items[0]["n"], n1)
final = s.get("/items").json()
s.stop()
p = tool("backup", s.dir, work + "/last")
check(p.returncode == 0 and state(work + "/last")[0] == final, "a copy of the stopped service is its data")
check(tool("backup", s.dir, s.dir).returncode == 1, "the copy needs a folder of its own")
# never over data: with the folders swapped, the old copy would replace the live file (a review found it)
s.start()
live = Path(s.dir, "tables.jsonl").read_bytes()
p = tool("backup", work + "/last", s.dir)
check(p.returncode == 2 and "already holds data; nothing was copied" in p.stderr and Path(s.dir, "tables.jsonl").read_bytes() == live,
      "a copy onto the folder of a running service is refused and changes nothing", p.returncode, p.stderr)
check(s.post("/items", json={"name": "after"}).status == 201, "the service goes on")
s.stop()
check(Path(s.dir, "tables.jsonl").read_bytes().startswith(live) and len(Path(s.dir, "tables.jsonl").read_bytes()) > len(live), "and keeps what it wrote")
p = tool("backup", s.dir, work + "/last")
check(p.returncode == 2 and "already holds data" in p.stderr, "a copy onto an earlier copy is refused", p.returncode, p.stderr)
# a folder that a service holds, but whose tables.jsonl was moved away, is a known finding of 0.2.7: it is
# checked in found/17_backup_into_held_folder.py and moves back here when that is fixed

# --- a damaged file ---
f = Path(s.dir, "tables.jsonl")
lines = f.read_bytes().split(b"\n")
row = next(i for i, l in enumerate(lines) if i > 3 and l.startswith(b'[["Item", {"id": '))
lost = json.loads(lines[row])[0][1]
lines[row] = lines[row][:len(lines[row]) // 2]
damaged = b"\n".join(lines) + b'[["Item", {"id": 7, "na'
f.write_bytes(damaged)
last = Path(work, "last", "tables.jsonl").read_bytes()
p = tool("backup", s.dir, work + "/last-damaged")   # a folder of its own: "last" holds a copy already
check(p.returncode == 1 and f"line {row + 1} cannot be read" in p.stderr and "zepto repair" in p.stderr, "a file with a line that cannot be read is not copied", p.stderr)
check(Path(work, "last", "tables.jsonl").read_bytes() == last and os.listdir(work + "/last") == ["tables.jsonl"], "and the copy that was there stays")
p = tool("repair", s.dir)
check(p.returncode == 0 and f"left out line {row + 1}: " in p.stdout and f"it seems to change: Item {lost['id']}" in p.stdout and "was not written completely" in p.stdout, "repair says what it leaves out", p.stdout, p.stderr)
check(f.read_bytes() == damaged, "repair does not touch the file")
fixed = Path(s.dir, "tables.jsonl.repaired").read_bytes().split(b"\n")
check(fixed[1:] == lines[1:row] + lines[row + 1:] and fixed[0] != lines[0] and json.loads(fixed[0])[2]["tables"] == json.loads(lines[0])[2]["tables"],
      "the repaired copy has every other line, and is a file of its own")
os.rename(f, str(f) + ".damaged"); os.rename(str(f) + ".repaired", f)
s.start()
now = {i["id"]: i for i in s.get("/items").json()}
check(lost["id"] not in now or now[lost["id"]] != lost, "the service runs on the repaired copy, without the change of the line that was left out")
check(len(now) >= len(final) - 1, "and with the other rows", len(now), len(final))
s.stop()
p = tool("repair", s.dir)
check(p.returncode == 0 and "nothing to repair" in p.stdout and not Path(s.dir, "tables.jsonl.repaired").exists(), "a file that can be read needs no repair", p.stdout, p.stderr)

# --- the line that puts the copy in place is typed into a shell: with a space or a quote in the path it moves the right files ---
odd = Path(work, "a b", "it's"); odd.mkdir(parents=True); whole = f.read_bytes()
(odd / "tables.jsonl").write_bytes(whole + b"garbage\n")
p = tool("repair", str(odd)); line = next((l for l in p.stdout.splitlines() if l.startswith("    mv ")), "false")
q = subprocess.run(["sh", "-c", line], capture_output=True, text=True, cwd="/")
check(q.returncode == 0 and (odd / "tables.jsonl").read_bytes().split(b"\n")[1:] == whole.split(b"\n")[1:] and (odd / "tables.jsonl.damaged").read_bytes() == whole + b"garbage\n",
      "the line for the shell works with a space and a quote in the path", line, q.stderr)

# --- one request with many rows is one long line: the time for it grows with its length, not with the square ---
head = f.read_bytes().split(b"\n")[0]
row = json.dumps(["Item", {**final[0], "id": 0}]).encode().replace(b'"id": 0', b'"id": %d')
rows, took = [row % i for i in range(1, 40001)], {}
for name, step in ("many", 100), ("one", len(rows)):
    os.mkdir(f"{work}/{name}")
    Path(work, name, "tables.jsonl").write_bytes(b"\n".join([head] + [b"[" + b", ".join(rows[i:i + step]) + b"]" for i in range(0, len(rows), step)]) + b"\n")
    for again in range(2):
        t = time.time(); p = tool("backup", f"{work}/{name}", f"{work}/{name}-copy{again}"); took[name] = min(took.get(name, 1e9), time.time() - t)
        check(p.returncode == 0, "a copy of long lines", p.stdout, p.stderr)
check(took["one"] < 6 * took["many"] + 0.5, "a long line takes no longer than many short ones", took)
s.close(); shutil.rmtree(work, ignore_errors=True)
print(f"backup and repair: {checks} checks, {failed} failed, {len(copies)} copies under load of {len(confirmed)} new items and {counted[0]} increments")
sys.exit(bool(failed))
