#!/usr/bin/env python3
"""Recordings that are cut off, damaged, without key or state, or of another program; and a folder that fills up or cannot
be written while the service runs. A player never crashes or hangs, and what it plays is the beginning of the whole run.

  python3 native/rt/test_replay/damage.py --zc build/zc-mac [--n 60] [--seed 1]"""
import argparse, atexit, concurrent.futures as futures, glob, http.client, json, os, random, re, shutil, signal, subprocess, sys, tempfile, time
ap = argparse.ArgumentParser(); ap.add_argument("--zc", required=True); ap.add_argument("--n", type=int, default=60); ap.add_argument("--seed", type=int, default=1); A = ap.parse_args()
here = os.path.dirname(os.path.abspath(__file__)); rt = os.path.dirname(here); w = tempfile.mkdtemp(prefix="replay-damage-"); rnd = random.Random(A.seed); bad = 0
def check(ok, what, more=""):
    global bad
    if not ok: bad += 1; print("FAILED:", what, str(more)[:600], flush=True)
app = w + "/app"; subprocess.run([A.zc, "build", here + "/torture", "-o", app, "--rt", rt + "/rt_arm64.elf"], check=True)
PW = "Correct-Horse-7battery"; import socket
def port():
    s = socket.socket(); s.bind(("127.0.0.1", 0)); p = s.getsockname()[1]; s.close(); return p
def serve(rec, data, n, mb="4", between=None, size=1500, before=None):
    if before: before()
    p = port(); srv = subprocess.Popen([app, str(p), data, "http://127.0.0.1:1"], env={"ZEPTO_RECORD": rec, "ZEPTO_RECORD_MB": mb, "PASSWORD_MIN_LENGTH": "8", "SERVICE_PASSWORD": "Env-Pass-9"}, cwd=w, stdout=subprocess.DEVNULL, stderr=open(rec.replace("/", "_").join((w + "/", ".err")), "w"))
    atexit.register(lambda: srv.poll() is None and srv.kill()) # a check that fails must not leave it behind
    for _ in range(400):
        try: socket.create_connection(("127.0.0.1", p), 1).close(); break
        except OSError: time.sleep(0.01)
    c = http.client.HTTPConnection("127.0.0.1", p, timeout=20); js = {"Content-Type": "application/json"}; answers = 0
    def ask(m, path, b=None, h={}):
        c.request(m, path, json.dumps(b) if b is not None else None, dict(js, **h)); r = c.getresponse(); return r.status, r.read()
    ask("POST", "/signup", {"email": "a@b.c", "password": PW}); st, tok = ask("POST", "/login", {"email": "a@b.c", "password": PW})
    ask("POST", "/slow-signup", {"email": "s@b.c", "password": PW}); ask("POST", "/login", {"email": "s@b.c", "password": PW})
    check(ask("POST", "/limits", {"password": "Env-Pass-9"})[1] == b"8 ['1', '8'] true", "the live service sees masked values")
    for i in range(n):
        if between and i == n // 2: between()
        st, _ = ask(*rnd.choice([("POST", "/notes", {"text": "bad" if rnd.random() < .1 else "n" * rnd.randrange(1, size)}, {"X-Token": tok.decode()}), ("GET", "/hits"), ("GET", "/notes?q=nnnnnnn"), ("GET", "/up/1"), ("GET", "/down"), ("POST", "/clock")]))
        answers += st < 600
    srv.send_signal(signal.SIGKILL); srv.wait(); err = open(rec.replace("/", "_").join((w + "/", ".err"))).read(); return answers, err, tok.decode()
def play(rec, first, key=None, prog=app):
    d = w + "/p"; shutil.rmtree(d, ignore_errors=True); out = w + "/out"
    if os.path.exists(out): os.remove(out)
    r = subprocess.run([prog], env={"ZEPTO_REPLAY": f"{rec}/{first}.zrec", "ZEPTO_REPLAY_DATA": d, "ZEPTO_REPLAY_OUT": out, **({"ZEPTO_REPLAY_KEY": key} if key else {})}, capture_output=True, timeout=60)
    ls = [l for l in open(out).read().split("\n") if l] if os.path.exists(out) else []
    return r.returncode, ls, r.stderr.decode("utf-8", "replace")

def locked(): os.chmod(w + "/rec4", 0o500)
side = futures.ThreadPoolExecutor(3) # services that run beside the rest
def stuck(): # a log that cannot be deleted (a folder has its name), and a state whose log is gone
    os.makedirs(w + "/rec7/000001.zrec"); [open(f"{w}/rec7/{n}.tables", "w").write("{}\n") for n in ("000001", "000002")]
s7 = side.submit(serve, w + "/rec7", w + "/data7", 3000, size=19000, before=stuck)
s4, s5, s6 = side.submit(serve, w + "/rec4", w + "/data4", 4000, between=locked), side.submit(serve, w + "/rec5", w + "/data5", 3000, size=19000), side.submit(serve, w + "/no/such/folder/rec", w + "/data6", 5)
rec = w + "/rec"; n, err, tok = serve(rec, w + "/data", 2600); logs = sorted(os.path.basename(p)[:6] for p in glob.glob(rec + "/*.zrec"))
check(n == 2600, "all requests answered", n); check(len(logs) >= 2, "more than one log", logs)
raw = b"".join(open(p, "rb").read() for p in glob.glob(rec + "/*.zrec"))
for x in (PW, tok, "Env-Pass-9", "a@b.c", "/login", "nnnnnnnn"): check(x.encode() not in raw, f"{x} stands readable in a log")
for p in glob.glob(rec + "/*") + [rec + ".key"]: check(os.stat(p).st_mode & 0o77 == 0, "others can read " + p)
code, whole, e = play(rec, logs[0]); check(code == 0, "the whole recording", e + str(whole[-1:]))
check(subprocess.run(["cmp", w + "/p/tables.jsonl", w + "/data/tables.jsonl"]).returncode == 0, "the data file")
env = {"ZEPTO_REPLAY": f"{rec}/{logs[0]}.zrec", "ZEPTO_REPLAY_DATA": w + "/q", "ZEPTO_REPLAY_OUT": w + "/all", "ZEPTO_REPLAY_SHOW": "all"}; subprocess.run([app], env=env, capture_output=True)
told = open(w + "/all").read(); check(PW not in told and "Env-Pass-9" not in told and '"password' in told, "a password in what the player tells"); check(tok in told, "(the token is told: the report hides it)")

plain = lambda l: re.sub(r', "sent": [01]', "", l) # an answer that the recorded service sent after the last thing in a cut log
body = {plain(l) for l in whole if '"end"' not in l}
cuts = 0
for i in range(A.n): # the first log cut or damaged at any place, the others gone
    r2 = w + "/r2"; shutil.rmtree(r2, ignore_errors=True); shutil.copytree(rec, r2); shutil.copy(rec + ".key", r2 + ".key"); f = f"{r2}/{logs[0]}.zrec"
    b = bytearray(open(f, "rb").read()); at = rnd.randrange(len(b)) if i % 4 else rnd.randrange(3000)
    if i % 2: b = b[:at]; what = f"cut at {at}"
    else: b[at] ^= 1 << rnd.randrange(8); what = f"a bit changed at {at}"
    open(f, "wb").write(b)
    if i % 3: [os.remove(p) for l in logs[1:] for p in glob.glob(f"{r2}/{l}.*")]
    code, ls, e = play(r2, logs[0])
    # A run whose end was lost may have asked for the time after the last thing in the log: only it may do something else.
    num = lambda l: next(iter(json.loads(l, strict=False).values())); ended = {num(l) for l in ls if l.startswith('{"answer"') and '"sent": 1' in l or l.startswith('{"done"')}
    got = [plain(l) for l in ls if '"end"' not in l and not l.startswith('{"gap"') and (l.startswith('{"request"') or num(l) in ended)]
    made_up = [l for l in ls if l.startswith(('{"failed"', '{"missing"')) and l not in body]; check(not made_up, what + ": a failure that was none", made_up[:2]); cuts += any(l.startswith('{"cut"') for l in ls)
    lost = len({num(l) for l in ls if l.startswith('{"request"')} - ended); check(lost <= 2, what + f": {lost} runs without an end")
    check(code in (0, 3, 4) and (code == 4 or set(got) <= body or "differs" in ls[-1]), what, f"exit {code} {e[-300:]} {[l for l in got if l not in body][:2]}")
    check(code != 3, what + ": a difference", ls[-1:])
    if i % 3: check(code == 4 or not any(l.startswith('{"gap": 1') for l in ls), what + ": a log is said to be missing", ls[-2:])
    if i % 3 == 0 and i % 2: check(code == 4 or any(l.startswith('{"gap": 1') for l in ls) or '"damaged"' in ls[-1], what + ": the logs behind it are there, and nothing is said", ls[-1:])
r2 = w + "/r2"; f = f"{r2}/{logs[0]}.zrec"; first = open(f"{rec}/{logs[0]}.zrec", "rb").read() # every word of the first 6 KB behind the head, the lengths of records among them
def word(at):
    d = f"{w}/w{at}"; os.makedirs(d + "/r"); shutil.copy(rec + ".key", d + "/r.key"); b = bytearray(first); b[at] ^= 1 << (at // 8 % 3); open(f"{d}/r/{logs[0]}.zrec", "wb").write(b)
    r = subprocess.run([app], env={"ZEPTO_REPLAY": f"{d}/r/{logs[0]}.zrec", "ZEPTO_REPLAY_DATA": d + "/p", "ZEPTO_REPLAY_OUT": d + "/out"}, capture_output=True, timeout=60); last = open(d + "/out").read().strip().split("\n")[-1]; shutil.rmtree(d); return at, r.returncode, last
with futures.ThreadPoolExecutor(4) as ex:
    for at, code, last in ex.map(word, range(64, 6200, 8)):
        found = json.loads(last).get("damaged", 0) if last else 64
        check(code == 4 or code == 0 and 0 < found <= at, f"bit {at // 8 % 3} of the word at {at} changed", (code, last))
check(cuts > 0, "no log was cut in the middle of a run"); other = w + "/other.key"; open(other, "w").write("0" * 64 + "\n"); code, ls, e = play(rec, logs[0], other); check(code == 4 and "key" in e, "a wrong key", (code, e))
r3 = w + "/r3"; shutil.copytree(rec, r3); shutil.copy(rec + ".key", r3 + ".key"); os.remove(f"{r3}/{logs[1]}.tables"); code, ls, e = play(r3, logs[1]); check(code == 4 and "tables" in e, "without the state", (code, e))
os.remove(r3 + ".key"); code, ls, e = play(r3, logs[0]); check(code == 4 and "key" in e, "without the key", (code, e))
src = w + "/src"; shutil.copytree(here + "/torture", src); s = open(src + "/main.zepto").read(); open(src + "/main.zepto", "w").write(s.replace("hits.get(what, 0) + 1", "hits.get(what, 0) + 2"))
subprocess.run([A.zc, "build", src, "-o", w + "/app2", "--rt", rt + "/rt_arm64.elf"], check=True); code, ls, e = play(rec, logs[0], prog=w + "/app2"); check(code == 3 and '"differs"' in ls[-1], "another program", (code, ls[-1:]))
n, err, _ = s4.result(); os.chmod(w + "/rec4", 0o700); check(n == 4000 and "recording stopped" in err and "goes on" in err, "a folder that cannot be written any more", (n, [l for l in err.split("\n") if "record" in l]))
n, err, _ = s5.result(); size = sum(os.path.getsize(p) for p in glob.glob(w + "/rec5/*.zrec")); check(n == 3000 and size <= 4.5 * (1 << 20), "the limit of the folder", (n, size))
first = min(os.path.basename(p)[:6] for p in glob.glob(w + "/rec5/*.zrec")); check(first != "000001", "the oldest logs are gone", first); check(sorted(os.path.basename(p)[:6] for p in glob.glob(w + "/rec5/*.zrec")) == sorted(os.path.basename(p)[:6] for p in glob.glob(w + "/rec5/*.tables")) or first == "000001", "each log has its state")
s7.result(); left = sorted(os.listdir(w + "/rec7")) # the log goes first and its state after it: a kill between the two leaves no log without its state
check("000001.tables" in left and "000002.tables" not in left and "000003.zrec" not in left and "000003.tables" not in left, "a state goes only after its log", left)
n, err, _ = s6.result(); print("a folder in a folder that is not there:", err.strip().split("\n")[0])
shutil.rmtree(w); print("DAMAGE FAILED" if bad else "DAMAGE OK"); sys.exit(bad > 0)
