"""serves.py BINARY   BINARY: tests/memory/serves, built. A program that calls serve() several times, also after one has failed, and changes
rows in between: what is stored in the folders stays, and what is answered with 200 is in a file. Root leaves out the folders that cannot be written."""
import http.client, os, signal, socket, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
exe = os.path.abspath(sys.argv[1])
busy = socket.socket(); busy.bind(("127.0.0.1", 0)); busy.listen()

def port():
    with socket.socket() as s: s.bind(("127.0.0.1", 0)); return s.getsockname()[1]

def ask(q, p, method, path):
    while q.poll() is None:
        try: c = http.client.HTTPConnection("127.0.0.1", p, timeout=10); c.request(method, path); return c.getresponse().read().decode().replace('"', "").replace(" ", "")
        except (OSError, http.client.HTTPException): time.sleep(.02)
    return "(ended)"

class Taken(Exception):
    """Another process has taken a port between port() and the program: the case begins anew."""

def run(d, steps):
    """The steps of main.zepto, but +FOLDER,NAME,NAME: serve(), add these rows, SIGTERM; @FOLDER: its port is taken; -FOLDER: it is refused."""
    args, served = [], []
    for s in steps.split():
        folder, *names = s[1:].split(",")
        if s[0] == "+": served.append((port(), names))
        args.append(f"serve:{served[-1][0] if s[0] == '+' else busy.getsockname()[1] if s[0] == '@' else port()}:{d}/{folder}" if s[0] in "+@-" else s)
    q = subprocess.Popen([exe] + args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        for p, names in served:
            for n in names: ask(q, p, "POST", "/add?name=" + n)
            rows = ask(q, p, "GET", "/rows"); q.poll() is None and q.send_signal(signal.SIGTERM)
        out = q.communicate(timeout=60)[0].decode()
    finally:
        if q.poll() is None: q.kill()
    if any(f":{p}: bind: address already in use" in out for p, _ in served): raise Taken
    return rows if served else "", [l[5:] for l in out.splitlines() if l.startswith("call ")], out

CASES = [  # steps, what each call() answers, what is stored in b (before: b1, b2), in c (before: c1); ro (r1) and new (empty) cannot be written
    ("+b,b3 clear +c,c2",       "",    "b1,b2,b3",   "c1,c2"),
    ("@b clear +c,c2",          "",    "b1,b2",      "c1,c2"),
    ("+b,b3 -b",                "",    "b1,b2,b3",   "c1"),     # refused: the lock is still held
    ("@b call:x",               "200", "b1,b2,x",    "c1"),
    ("@b -c call:x",            "200", "b1,b2,x",    "c1"),     # refused: rows are left
    ("@b own:o -c call:x",      "200", "b1,b2,o,x",  "c1"),
    ("@b clear -c/no/no call:x", "200", "x",         "c1"),     # c/no is a file: main has deleted the rows of b, and b is still open
    ("@b clear -ro call:x",     "500", "b1,b2",      "c1"),
    ("-ro call:x",              "500", "b1,b2",      "c1"),
    ("@b clear -new call:x",    "500", "b1,b2",      "c1"),     # an empty folder in which no file can be made
    ("-new call:x",             "500", "b1,b2",      "c1"),
    ("+b,b3 clear -new call:x clear +c,c2", "500", "b1,b2,b3", "c1,c2"),
    ("+b,b3 -c call:x",         "200", "b1,b2,b3",   "c1"),     # after a serve() that has ended the tables live only in memory
    ("-ro call:x clear +c,c2",  "500", "b1,b2",      "c1,c2"),
    ("@b clear @c clear +b2,z", "",    "b1,b2",      "c1"),
]

again = []

def case(k):
    for _ in range(5):
        try: return once(k)
        except Taken: again.append(k[0])
    return False, f"{k[0]:35} its port was taken five times", ""

def once(k):
    steps, answers, b, c = k
    with tempfile.TemporaryDirectory() as d:
        d = os.path.realpath(d)
        for s in ("+b,b1,b2", "+c,c1", "+ro,r1"): run(d, s)
        open(d + "/c/no", "w").close(); os.chmod(d + "/ro/tables.jsonl", 0o400); os.mkdir(d + "/new", 0o500)
        _, got, out = run(d, steps)
        os.chmod(d + "/ro/tables.jsonl", 0o600); os.chmod(d + "/new", 0o700)
        is_ = [",".join(got)] + [run(d, "+" + f)[0].strip("[]") for f in ("b", "c", "ro")]
    return is_ == [answers, b, c, "r1"], f"{steps:35} call {is_[0] or '-':4} b {is_[1]:10} c {is_[2]:6} ro {is_[3]}", out

if os.geteuid() == 0: CASES = [k for k in CASES if "-ro" not in k[0] and "-new" not in k[0]]; print("left out: the cases with a folder that cannot be written, for root can write everything")
bad = 0
with ThreadPoolExecutor(2) as pool:
    for k, (good, text, out) in zip(CASES, pool.map(case, CASES)):
        bad += not good; print("ok  " if good else "BAD ", text, "" if good else f"  wanted {k[1:]}, the program says: {out[-300:]!r}", flush=True)
if again: print("a port was taken by another process, begun anew:", again)
print("SERVES OK" if not bad else f"serves: {bad} failed"); sys.exit(bad > 0)
