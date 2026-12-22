#!/usr/bin/env python3
"""Records services under random load, with kill -9, SIGTERM and restarts, plays every recording back, and compares each
answer with the bytes that the client got and the data file with the one the service left.

  python3 native/rt/test_replay/proof.py --zc build/zc-mac --bench ../bench/bench [--only m01,torture] [--rounds 4] [--seconds 1.5]

Each request has a header X-Req with a number of its own, which leads from the answer of the client to the run in the
playback. The playback gets neither the arguments nor the environment of the service, and no network."""
import argparse, concurrent.futures, glob, http.server, json, os, random, re, shutil, signal, socket, subprocess, sys, tempfile, threading, time

ap = argparse.ArgumentParser()
ap.add_argument("--zc", required=True); ap.add_argument("--bench", required=True); ap.add_argument("--only")
ap.add_argument("--rounds", type=int, default=4); ap.add_argument("--seconds", type=float, default=1.5)
ap.add_argument("--jobs", type=int, default=6); ap.add_argument("--seed", type=int, default=1)
ap.add_argument("--keep", action="store_true"); ap.add_argument("--mb", type=int, default=64)
ap.add_argument("--rows", type=int, default=60); ap.add_argument("--spoil", type=float, default=0.12, help="how many requests are changed somewhere"); ap.add_argument("--save", help="keep the recordings in this folder, by service")
A = ap.parse_args()
here = os.path.dirname(os.path.abspath(__file__)); rt = os.path.dirname(here)
sys.path.insert(0, A.bench); sys.dont_write_bytecode = True
import run as B

class Upstream(http.server.BaseHTTPRequestHandler):
    """Slow, fast, long, broken: what fetch may meet."""
    protocol_version = "HTTP/1.1"
    def log_message(self, *a): pass
    def do_GET(self):
        r = random.random()
        if r < 0.1: self.connection.close(); self.close_connection = True; return
        if r < 0.5: time.sleep(random.random() * 0.04)
        b = json.dumps({"n": random.randrange(1000), "pad": "x" * random.randrange(3000)}).encode()
        self.send_response(200 if r < 0.9 else 503); self.send_header("Content-Length", str(len(b)))
        self.send_header("X-Random", str(r)); self.end_headers(); self.wfile.write(b)
    do_POST = do_GET

counter = [0]; lock = threading.Lock(); owner = {} # by request: its client, which sends one after the other
def quiet(*a): pass
http.server.ThreadingHTTPServer.handle_error = quiet
def uid():
    with lock: counter[0] += 1; return counter[0]

def read_answer(f, head):
    """The exact bytes of one answer; None if the connection ended first."""
    got = b""
    while not got.endswith(b"\r\n\r\n"):
        l = f.readline()
        if not l: return None
        got += l
    h = got.lower()
    st = int(got.split(b" ", 2)[1])
    if head or st in (204, 304): return got
    m = re.search(rb"\r\ncontent-length: *(\d+)", h)
    if m:
        b = f.read(int(m.group(1)))
        return got + b if len(b) == int(m.group(1)) else None
    if b"transfer-encoding: chunked" in h:
        while True:
            l = f.readline()
            if not l.endswith(b"\r\n"): return None
            n = int(l, 16); b = f.read(n + 2)
            if len(b) != n + 2: return None
            got += l + b
            if n == 0: return got
    b = f.read()
    return got + b

def tagged(raw, u):
    i = raw.index(b"\r\n") + 2
    return raw[:i] + b"X-Req: %d\r\n" % u + raw[i:]

def spoil(raw, rnd):
    """A request like this one, but wrong or different somewhere."""
    head, body = raw.split(b"\r\n\r\n", 1)
    lines = head.split(b"\r\n")
    k = rnd.randrange(10)
    other = lambda m: b"%d" % rnd.choice([0, 1, 2, 7, 17, 33, 50, 99, 101, 149, 250, 777, 1001, 4999, 12345, int(m.group(0)[:9]) + 1, int(m.group(0)[:9]) * 3])
    def one_number(t, more=0):
        at = [m for m in re.finditer(rb"(?<![\w%.-])\d{1,9}(?![\w%])", t)]
        if not at: return t
        m = rnd.choice(at); return t[:m.start()] + other(m) + t[m.end():]
    if k == 0: lines = [l for l in lines if not l.lower().startswith((b"authorization", b"cookie", b"x-token"))]
    if k == 1: lines[0] = re.sub(rb"/\d+", lambda m: b"/%d" % rnd.randrange(1, 90), lines[0])
    if k == 2 and body: body = bytearray(body); body[rnd.randrange(len(body))] = rnd.choice(b'"x{}0,:'); body = bytes(body)
    if k == 3: lines[0] = lines[0].replace(b" /", b" /nothing/", 1)
    if k == 4: lines[0] = rnd.choice([b"GET", b"POST", b"DELETE", b"PUT", b"PATCH", b"HEAD"]) + lines[0][lines[0].index(b" "):]
    if k in (6, 7): body = one_number(body)
    if k == 8: q = lines[0].find(b"?"); lines[0] = lines[0] if q < 0 else lines[0][:q] + one_number(lines[0][q:-9]) + lines[0][-9:]
    if k == 9 and b"?" in lines[0]: # without one parameter
        q = lines[0].index(b"?"); ps = lines[0][q + 1:-9].split(b"&"); ps.pop(rnd.randrange(len(ps))); lines[0] = lines[0][:q] + (b"?" + b"&".join(ps) if ps else b"") + lines[0][-9:]
    if k in (6, 7) and body: lines = [l if not l.lower().startswith(b"content-length") else b"Content-Length: %d" % len(body) for l in lines]
    if k == 5 and body: # the same body, but chunked
        lines = [l for l in lines if not l.lower().startswith(b"content-length")] + [b"Transfer-Encoding: chunked"]
        cut = rnd.randrange(len(body) + 1)
        body = b"".join(b"%x\r\n%s\r\n" % (len(p), p) for p in (body[:cut], body[cut:]) if p) + b"0\r\n\r\n"
    return b"\r\n".join(lines) + b"\r\n\r\n" + body

def torture_requests(port, rnd):
    js = lambda m, p, b, t="": B.format_raw_http(m, p, {"Content-Type": "application/json", **({"X-Token": t} if t else {})}, json.dumps(b).encode() if b is not None else b"")
    tok = ""
    def ask(raw):
        with socket.create_connection(("127.0.0.1", port), 5) as s:
            s.sendall(raw); return read_answer(s.makefile("rb"), False) or b"\r\n\r\n"
    for i in range(3): ask(js("POST", "/signup", {"email": f"u{i}@x.y", "password": f"Pass word{i}!"}))
    ask(js("POST", "/slow-signup", {"email": "slow@x.y", "password": "Ünï-cöde 42 \"q\""}))
    tok = ask(js("POST", "/login", {"email": "u1@x.y", "password": "Pass word1!"})).split(b"\r\n\r\n", 1)[1].decode()
    out = [(3, js("POST", "/signup", {"email": f"n{rnd.randrange(10**6)}@x.y", "password": "abcdef" + str(i)})) for i in range(20)]
    out += [(20, js("POST", "/login", {"email": f"u{i}@x.y", "password": f"Pass word{i}!"})) for i in range(3)]
    out += [(10, js("POST", "/login", {"email": "slow@x.y", "password": p})) for p in ("Ünï-cöde 42 \"q\"", "wrong password")]
    out += [(6, js("POST", "/notes", {"text": f"note {i} {'z' * rnd.randrange(300)}", "tag": rnd.choice([None, "a"])}, tok)) for i in range(20)]
    out += [(20, js("POST", "/notes", {"text": "bad one"}, tok)), (20, js("GET", "/notes?q=9", None)), (10, js("GET", "/hits", None)), (15, js("POST", "/clock", {})), (3, js("POST", "/limits", {"password": "Env-Pass-9"})), (2, js("POST", "/limits", {"password": "Env-Pass-8"}))]
    out += [(5, js("GET", f"/up/{i}", None)) for i in range(12)] + [(5, js("GET", "/down", None)), (25, js("GET", "/live", None))]
    out += [(5, B.format_raw_http("POST", f"/files/f{i % 3}", {"Content-Type": "text/plain"}, os.urandom(rnd.randrange(400)).hex().encode())) for i in range(6)]
    out += [(5, js("GET", f"/files/f{i}", None)) for i in range(4)]
    return out

def middle_requests(port, rnd):
    js = lambda m, p: B.format_raw_http(m, p, {}, b"")
    out = [(4, B.format_raw_http("POST", f"/pay/k{i % 25}", {"Content-Type": "text/plain"}, os.urandom(rnd.randrange(100, 9000)).hex().encode())) for i in range(60)]
    return out + [(6, js("GET", f"/live/l{i}")) for i in range(6)] + [(5, js("DELETE", "/old")), (20, js("GET", "/sum"))]

def hard_requests(port, rnd):
    js = lambda m, p, b=None: B.format_raw_http(m, p, {"Content-Type": "application/json"} if b is not None else {}, json.dumps(b).encode() if b is not None else b"")
    who = lambda i: {"name": f"u{i}", "password": f"Pass word{i}!"}
    ways = ["list", "huge", "plus", "map", "clock", "tokens", "rows"]
    out = [(2, js("GET", f"/much/{w}")) for w in ways] + [(2, js("POST", f"/much/{w}")) for w in ways] + [(1, js("GET", f"/caught/{w}")) for w in ways] + [(1, js("GET", f"/again/{w}")) for w in ways]
    out += [(3, js("GET", "/live")), (40, js("GET", "/seen")), (8, js("POST", "/keep?kb=9000")), (12, js("POST", "/keep?kb=1500")), (4, js("POST", "/forget"))]
    out += [(6, js("POST", "/numbers", [7] * n)) for n in (10, 100000, 1200000)]
    out += [(3, js("POST", "/signup", who(i))) for i in range(12)] + [(3, js("POST", "/login", who(i))) for i in range(12)] + [(2, js("POST", "/login", {"name": f"u{i}", "password": "wrong"})) for i in range(4)] + [(2, js("POST", "/counted", who(1)))]
    return out

def crowd(port, reqs, answers, n):
    """So many new users at once that more than 256 wait to be hashed: the others get 503."""
    raws = [B.format_raw_http("POST", "/signup", {"Content-Type": "application/json"}, json.dumps({"name": f"crowd {uid()}", "password": "of the crowd"}).encode()) for _ in range(n)]; ss = []
    for i in range(n):
        try: s = socket.create_connection(("127.0.0.1", port), 5)
        except OSError: break
        u = uid(); ss.append((s, u)); owner[u] = f"crowd {u}"
        try: s.sendall(tagged(raws[i % len(raws)], u))
        except OSError: pass
    for s, u in ss:
        s.settimeout(15)
        try: a = read_answer(s.makefile("rb"), False)
        except (OSError, ValueError): a = None
        if a is not None: answers[u] = a
        s.close()

def service_requests(sc, port, rnd):
    ctx, _ = B.run_setup(port, sc, A.rows, False)
    out = [(w, raw) for w, _, raw in B.expand_load_requests(sc, ctx)]
    total = sum(w for w, _ in out)
    for st in sc.get("setup", []): # writing: the steps that made the first rows
        for k in range(12):
            i = 100000 + rnd.randrange(10**6)
            c = dict(ctx, i=i, i1=i + 1, mod10=i % 10, mod20=i % 20, mod50=i % 50, day="%02d" % (i % 28 + 1), month="%02d" % (i % 12 + 1),
                     hour="09", hour_end="10", isbn13=B.make_isbn13(i), slot_date="2031-02-%02d" % (i % 28 + 1), slot_start="2031-02-%02dT09:00" % (i % 28 + 1), slot_end="2031-02-%02dT10:00" % (i % 28 + 1), batch_offset=i)
            b, h = B.build_body_and_headers(st, c)
            out.append((max(1, total // 60), B.format_raw_http(st["method"], B.subst_str(st["path"], c), h, b)))
    return out

def client(port, reqs, until, answers, seed):
    rnd = random.Random(seed); raws = [r for _, r in reqs]; ws = [w for w, _ in reqs]
    while time.time() < until[0]:
        try: s = socket.create_connection(("127.0.0.1", port), 2)
        except OSError: time.sleep(0.02); continue
        s.settimeout(8); f = s.makefile("rb")
        try:
            for _ in range(rnd.randrange(1, 60)):
                if time.time() >= until[0]: return
                n = 1 if rnd.random() < 0.9 else rnd.randrange(2, 6) # pipelined
                batch = []
                for _ in range(n):
                    raw = rnd.choices(raws, ws)[0]
                    if rnd.random() < A.spoil: raw = spoil(raw, rnd)
                    u = uid(); batch.append((u, tagged(raw, u)))
                data = b"".join(r for _, r in batch)
                if rnd.random() < 0.1: # in pieces
                    c = rnd.randrange(len(data)); s.sendall(data[:c]); time.sleep(0.003); data = data[c:]
                s.sendall(data)
                if rnd.random() < 0.03: break # the client leaves without waiting
                over = False
                for u, r in batch:
                    a = read_answer(f, r.startswith(b"HEAD"))
                    if a is None: over = True; break
                    answers[u] = a; owner[u] = seed
                    if b"\r\nconnection: close" in a.lower(): over = True; break
                if over: break
        except (OSError, ValueError): pass
        finally: s.close()

def play(app, rec, first, tmp, out):
    if os.path.exists(tmp): shutil.rmtree(tmp)
    env = {"ZEPTO_REPLAY": f"{rec}/{first}.zrec", "ZEPTO_REPLAY_DATA": tmp, "ZEPTO_REPLAY_OUT": out, "ZEPTO_REPLAY_SHOW": "all"}
    return subprocess.run([app], env=env, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, cwd="/", timeout=120)

def groups(rec):
    """The first log of each process: logs of one process have the same 8 bytes at 24."""
    out, last = [], None
    for p in sorted(glob.glob(rec + "/*.zrec")):
        who = open(p, "rb").read(32)[24:]
        if os.path.getsize(p) <= 32: continue # killed when it had just created this log
        if who != last: out.append([])
        out[-1].append(os.path.basename(p)[:6]); last = who
    return out

def one(name):
    """Again after a while if the computer had no free port left: closed connections keep theirs for some seconds."""
    for k in range(6):
        res = one_try(name)
        if not any("requested address" in b or b.startswith("no traffic") for b in res["bad"]): return res
        shutil.rmtree(res["folder"], ignore_errors=True); time.sleep(5 + 5 * k)
    return res

def one_try(name):
    rnd = random.Random(f"{A.seed} {name}"); w = tempfile.mkdtemp(prefix="replay-" + name + "-")
    res = {"name": name, "answers": 0, "runs": 0, "streams": 0, "s500": 0, "processes": 0, "logs": 0, "bad": [], "data_same": 0, "data_prefix": 0, "unsent": 0}
    srv = None
    try:
        torture = name in ("torture", "middle", "hard")
        src = f"{here}/{name}" if torture else f"{A.bench}/services/{name}/src"
        sc = {} if torture else json.load(open(f"{A.bench}/services/{name}/scenario.json"))
        app = w + "/app"
        p = subprocess.run([A.zc, "build", src, "-o", app, "--rt", rt + "/rt_arm64.elf"], capture_output=True, text=True)
        if p.returncode: res["bad"].append("build: " + p.stdout + p.stderr); res["folder"] = w; return res
        up, url = None, None
        if torture:
            up = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Upstream); up.daemon_threads = True
            threading.Thread(target=up.serve_forever, daemon=True).start(); url = f"http://127.0.0.1:{up.server_address[1]}"
        elif "mock_server" in sc: up, url = B.start_mock_server(sc["mock_server"])
        port, data, rec = B.pick_free_port(), w + "/data", w + "/rec"
        args = [app, str(port), data] + ([url] if url else [])
        # (s01 and hard change globals: without their first logs they cannot be played back exactly, a limit that zepto replay tells about)
        mb = 4000 if name in ("s01-load", "hard") else 8 if name == "middle" else A.mb
        env = dict(os.environ, ZEPTO_RECORD=rec, PASSWORD_MIN_LENGTH="8", SERVICE_PASSWORD="Env-Pass-9", ZEPTO_RECORD_MB=str(mb), **{k: str(v) for k, v in sc.get("env", {}).items()})
        if name == "hard": env["ZEPTO_MEMORY"] = "64M"
        if url and sc.get("mock_server", {}).get("env"): env[sc["mock_server"]["env"]] = url
        answers, reqs, left = {}, None, []
        for r in range(A.rounds):
            srv = subprocess.Popen(args, env=env, cwd=w, stdout=subprocess.DEVNULL, stderr=open(w + "/err", "ab"))
            for _ in range(500):
                try: socket.create_connection(("127.0.0.1", port), 1).close(); break
                except OSError: time.sleep(0.01)
                if srv.poll() is not None: break
            if reqs is None: reqs = {"torture": torture_requests, "middle": middle_requests, "hard": hard_requests}[name](port, rnd) if torture else service_requests(sc, port, rnd)
            until = [time.time() + A.seconds * rnd.uniform(0.6, 1.4)]
            ts = [threading.Thread(target=client, args=(port, reqs, until, answers, rnd.random())) for _ in range(6)]
            if name == "hard" and r % 2: ts.append(threading.Thread(target=crowd, args=(port, reqs, answers, 330)))
            for t in ts: t.start()
            time.sleep(max(0, until[0] - time.time() - 0.05))
            sig = signal.SIGTERM if r % 3 == 2 else signal.SIGKILL
            srv.send_signal(sig); srv.wait(20); until[0] = 0
            for t in ts: t.join()
            shutil.copyfile(data + "/tables.jsonl", f"{w}/left{r}") if os.path.exists(data + "/tables.jsonl") else None
            left.append(f"{w}/left{r}")
        g = groups(rec); res["processes"] = len(g); res["logs"] = sum(map(len, g))
        res["begun"] = sum(os.path.getsize(p) <= 32 for p in glob.glob(rec + "/*.zrec"))
        pruned = g[0][0] != "000001" # the folder was full, and the oldest logs are gone
        if len(g) != A.rounds and not pruned: res["bad"].append(f"{len(g)} processes in the recording, not {A.rounds}")
        left = left[len(left) - len(g):]
        size = sum(os.path.getsize(p) for p in glob.glob(rec + "/*.zrec"))
        if size > (mb << 20) * 1.1: res["bad"].append(f"the folder has {size} bytes of logs")
        seen = {}
        for i, logs in enumerate(g):
            out = f"{w}/out{i}"
            p = play(app, rec, logs[0], f"{w}/played{i}", out)
            lines = [json.loads(l) for l in open(out, encoding="utf-8")]
            if p.returncode or not lines or "end" not in lines[-1]: res["bad"].append(f"log {logs[0]}: exit {p.returncode} {p.stderr[-300:]!r} {str(lines[-1:])[:600]}")
            who, sent = {}, {}
            for l in lines:
                if "shown" in l:
                    m = re.search(r"\r\nX-Req: (\d+)", l["head"])
                    if m: who[l["shown"]] = int(m.group(1))
                elif "answer" in l:
                    res["runs"] += 1; res["s500"] += l["status"] == 500; res["s503"] = res.get("s503", 0) + (l["status"] == 503)
                    if l["answer"] in who: seen[who[l["answer"]]] = l["text"]
                    res["unsent"] += not l["sent"]
                elif "failed" in l: res["unbegun"] = res.get("unbegun", 0) + ("had not begun" in l.get("why", "")); res["memory"] = res.get("memory", 0) + l.get("why", "").startswith("out of memory")
                elif "sent" in l and "text" in l: sent.setdefault(l["sent"], []).append(l["text"])
            for run, parts in sent.items():
                if run in who: seen[who[run]] = parts
            a, b = f"{w}/played{i}/tables.jsonl", left[i] if i < len(left) else ""
            if os.path.exists(a) and os.path.exists(b):
                x, y = open(a, "rb").read(), open(b, "rb").read()
                if x == y: res["data_same"] += 1
                elif x.startswith(y): res["data_prefix"] += 1
                else: res["bad"].append(f"log {logs[0]}: another data file ({len(x)} bytes, recorded {len(y)})")
            elif len(logs) == 1 and lines and lines[-1].get("end", 0) < lines[-1].get("first", 0): res["begun"] += 1 # killed when it had just begun this log, and those before it are gone
            else: res["bad"].append(f"log {logs[0]}: no data file to compare: played {os.path.exists(a)}, recorded {os.path.exists(b)}")
        for i, logs in enumerate(g): # from the middle of a process: what older runs stored comes from the recording
            for no in logs[1:] if name not in ("s01-load", "hard") else []:
                out = f"{w}/out{i}"
                p = play(app, rec, no, f"{w}/played{i}", out)
                last = json.loads(open(out, encoding="utf-8").read().strip().split("\n")[-1])
                if no == logs[-1] and os.path.getsize(f"{rec}/{no}.zrec") == 256 << 10 and p.returncode == 0 and last.get("end", 0) < last.get("first", 0) and "damaged" not in last: res["begun"] = res.get("begun", 0) + 1; continue # killed when it had just begun this log, before the first request in it
                res["middle"] = res.get("middle", 0) + 1
                x, y = open(f"{w}/played{i}/tables.jsonl", "rb").read(), open(left[i], "rb").read()
                if p.returncode or last.get("unanswered") or "end" not in last or not x.startswith(y): res["bad"].append(f"from log {no} on: exit {p.returncode} {str(last)[:600]} data {len(x)} bytes, recorded {len(y)}")
        first = {} # by client: the first request that the logs hold; those before it stood in logs that are gone
        for u in sorted(seen): first.setdefault(owner.get(u), u)
        for u, raw in answers.items():
            t = seen.get(u)
            if t is None and pruned and u < first.get(owner[u], 1 << 60): res["gone"] = res.get("gone", 0) + 1; continue
            if t is None:
                if raw.startswith((b"HTTP/1.1 400 Bad Request\r\nContent-Type: text/plain", b"HTTP/1.1 431", b"HTTP/1.1 505", b"HTTP/1.1 501", b"HTTP/1.1 417")) or raw.startswith(b"HTTP/1.1 503") and b"too many large requests" in raw: continue # refused by the server, no run
                res["bad"].append(f"request {u}: an answer without a run: {raw[:80]!r}"); continue
            if isinstance(t, list):
                body = b"".join(re.findall(rb"[0-9a-f]+\r\n((?:event: [^\n]*\n)?data: .*?\n\n)\r\n", raw.split(b"\r\n\r\n", 1)[1], re.S))
                whole = "".join(t).encode()
                if raw.endswith(b"0\r\n\r\n") and body != whole or not whole.startswith(body): res["bad"].append(f"request {u}: another stream {body[:200]!r} {whole[:200]!r}")
                res["streams"] += 1
            elif t.encode("utf-8") != raw.decode("utf-8", "replace").encode("utf-8"): res["bad"].append(f"request {u}: another answer\n   got    {raw[:300]!r}\n   played {t[:300]!r}")
            res["answers"] += 1
        if not res["answers"]: res["bad"].append("no traffic: " + open(w + "/err").read()[-300:])
        if up: B.stop_mock_server(up)
    except Exception as e:
        if srv and srv.poll() is None: srv.kill()
        import traceback; res["bad"].append(traceback.format_exc())
    if A.save and os.path.isdir(w + "/rec"):
        d = f"{A.save}/{name}"; shutil.rmtree(d, ignore_errors=True); os.makedirs(d); shutil.move(w + "/rec", d + "/rec"); shutil.copy(w + "/rec.key", d + "/rec.key")
    if res["bad"]: res["folder"] = w
    elif not A.keep: shutil.rmtree(w)
    return res

names = sorted(d for d in os.listdir(A.bench + "/services") if os.path.isdir(f"{A.bench}/services/{d}")) + ["torture", "middle", "hard"]
if A.only: names = [n for n in names if any(n.startswith(x) for x in A.only.split(","))]
if __name__ == "__main__":
    t0 = time.time(); bad = 0; tot = {}
    with concurrent.futures.ProcessPoolExecutor(A.jobs) as ex:
        for r in ex.map(one, names):
            print(f"{r['name']:16} {r['answers']:6} answers  {r['streams']:4} streams  {r['runs']:6} played  {r['s500']:4} x 500  {r['processes']} processes  {r['logs']} logs  data {r['data_same']} same {r['data_prefix']} longer  {'OK' if not r['bad'] else 'BAD ' + r['folder']}", flush=True)
            for b in r["bad"][:4]: print("     ", b[:1500])
            bad += bool(r["bad"])
            for k, v in r.items():
                if isinstance(v, int): tot[k] = tot.get(k, 0) + v
    print(f"{len(names) - bad} of {len(names)} services: every answer and the data the same. {tot}  {time.time() - t0:.0f} s")
    sys.exit(bad > 0)
