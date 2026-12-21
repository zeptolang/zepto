#!/usr/bin/env python3
"""The service ledger.zepto under random requests. Two parts:
  ledger_check.py diff SEED REQUESTS EXE EXE...   the same requests go to every program; every answer and every dump must be
        the same, also after restarts (SIGTERM or kill -9 while idle), at which the programs also swap their data folders
  ledger_check.py kill SEED ROUNDS EXE            eight clients write, kill -9 at a random moment, restart: every change that
        was answered must be there whole, every other one whole or not at all
  ledger_check.py torn SEED CUTS EXE EXE...       the data file is cut at a random byte, or has a byte changed, as after a
        power failure or a bad disk: every program must make the same of it, and what it reads must consist of whole requests
The last line is LEDGER OK or LEDGER DIFFERENCES."""
import cap  # first: the memory limit on a Mac
import http.client, json, os, random, shutil, signal, socket, subprocess, sys, tempfile, threading, time


def port():
    s = socket.socket(); s.bind(("127.0.0.1", 0)); p = s.getsockname()[1]; s.close(); return p


class Service:
    def __init__(self, exe, folder): self.exe, self.folder, self.p = exe, folder, None; self.start()

    def start(self):
        self.port = port()
        self.log = open(self.folder + ".log", "ab")
        self.p = subprocess.Popen([self.exe, str(self.port), self.folder], stdout=self.log, stderr=self.log)
        for _ in range(400):
            try: socket.create_connection(("127.0.0.1", self.port), 1).close(); break
            except OSError:
                if self.p.poll() is not None: raise SystemExit(f"{self.exe} did not start: " + open(self.folder + ".log").read()[-600:])
                time.sleep(.025)
        self.c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=60)

    def ask(self, method, path, body=None):
        self.c.request(method, path, body, {"Content-Type": "application/json"} if body is not None else {})
        r = self.c.getresponse()
        return r.status, r.read()

    def stop(self, sig=signal.SIGTERM):
        self.c.close(); self.p.send_signal(sig); self.p.wait(60); self.log.close()


NAMES = ["ann", "bob", "", "x" * 40, "x" * 41, "\u00e9" * 40, "tab\there", 'q"uote', "nl\nnl", "\u0000", "\U0001f600"]
def request(r, st):
    st["n"] += 1
    i = lambda: r.randint(max(1, st["ids"] - 40), st["ids"] + 2) if r.random() < .7 else r.randint(-1, 60)
    name = lambda: r.choice(NAMES) if r.random() < .1 else f"n{r.randint(0, 150)}"
    k = r.random()
    if k < .16:
        b = {"name": name()}
        if r.random() < .5: b["balance"] = r.choice([0, 5, 2000, -1, 2 ** 53, 2 ** 53 + 1, 1.5, "7"]) if r.random() < .3 else r.randint(0, 3000)
        if r.random() < .4: b["tags"] = [name() for _ in range(r.randint(0, 5))]
        if r.random() < .3: b["note"] = r.choice([None, "", "hi", 5])
        if r.random() < .3: b["ratio"] = r.choice([1, -0.0, 1e300, 0.1, 1e-7, 3.0])
        st["ids"] += 1
        return "POST", "/acc", json.dumps(b)
    if k < .22: return "GET", f"/acc/{i()}", None
    if k < .30:
        b = {}
        for f, g in (("name", name), ("balance", lambda: r.randint(-5, 4000)), ("note", lambda: r.choice([None, "n", ""])), ("tags", lambda: [name() for _ in range(r.randint(0, 4))]), ("ratio", lambda: r.random())):
            if r.random() < .4: b[f] = g()
        return "PATCH", f"/acc/{i()}", json.dumps(b)
    if k < .34: return "DELETE", f"/acc/{i()}" + r.choice(["", "", "?trip=true"]), None
    if k < .56: return "POST", "/move", json.dumps({"a": i(), "b": i(), "amount": r.choice([0, 1, 5, 9, 100, 5000]) if r.random() < .5 else r.randint(1, 400), "seq": st["n"] if r.random() < .9 else r.randint(1, st["n"]), "child": r.random() < .4, "trip": r.randint(1, 5) if r.random() < .3 else 0})
    if k < .93:
        op = r.choice("tag tag untag settag sorttags copytag meta meta metaadd unmeta copymeta part part qty sub copypart keeppart vip plain seen seen pair note ratio self rename swap gone nope".split())
        return "POST", f"/edit/{i()}", json.dumps({"op": op, "s": r.choice("abcdefgh") if r.random() < .8 else name(), "n": r.randint(-1, 4), "m": r.randint(0, 5), "trip": r.random() < .25})
    if k < .95: return "POST", f"/bulk?n={r.randint(0, 25)}&prefix=b{st['n']}_&bad={r.choice([-1, -1, 3, 12])}", None
    if k < .985: return "GET", f"/find?name=n{r.randint(0, 150)}&from_={i()}", None
    return "GET", "/dump", None


def diff(seed, count, exes):
    r = random.Random(seed); st = {"n": 0, "ids": 5}
    t = tempfile.mkdtemp(prefix="ledger")
    sv = [Service(e, f"{t}/d{i}") for i, e in enumerate(exes)]
    codes, restarts, bad = {}, 0, 0
    for n in range(count):
        if r.random() < 6 / count or n == count - 1:
            q = ("GET", "/dump", None); sig = r.choice([signal.SIGTERM, signal.SIGKILL])
            a = [s.ask(*q) for s in sv]
            for s in sv: s.stop(sig)
            f = [s.folder for s in sv]
            for s, x in zip(sv, f[1:] + f[:1]): s.folder = x; s.start()  # every program goes on with the data of another
            b = [s.ask(*q) for s in sv]
            restarts += 1
            if len(set(a + b)) != 1:
                bad += 1; print(f"DUMPS differ at request {n} (signal {sig}):", [hash(x) for x in a], [hash(x) for x in b], t); break
        q = request(r, st)
        a = [s.ask(*q) for s in sv]
        codes[a[0][0]] = codes.get(a[0][0], 0) + 1
        if len(set(a)) != 1: bad += 1; print("DIFFERS at request", n, q, *[f"\n    {e}: {x}" for e, x in zip(exes, a)]); break
    for s in sv: s.stop()
    if not bad: shutil.rmtree(t)
    print(f"seed {seed}: {n + 1} requests to {len(exes)} programs, {restarts} restarts with swapped data, answers {dict(sorted(codes.items()))}, {bad} differ")
    return bad


def kill(seed, rounds, exe):
    """Every account starts with 1000. One request = one transfer with a Move and a Child, or an edit that must be whole."""
    r = random.Random(seed)
    t = tempfile.mkdtemp(prefix="ledger")
    s = Service(exe, t + "/d"); K = 24
    for i in range(K): assert s.ask("POST", "/acc", json.dumps({"name": f"k{i}"}))[0] == 201
    acked, sent, tags_acked, tags_sent, bad, seq = {}, {}, {}, {}, 0, [0]
    lock = threading.Lock()
    def client(q, pt):
        c = http.client.HTTPConnection("127.0.0.1", pt, timeout=20)
        while True:
            with lock: seq[0] += 1; n = seq[0]
            try:
                if q.random() < .7:
                    a, b = q.randint(1, K), q.randint(1, K); m = q.randint(1, 30); trip = q.choice([0, 0, 0, 0, 5])
                    if not trip: sent[n] = (a, b, m)
                    c.request("POST", "/move", json.dumps({"a": a, "b": b, "amount": m, "seq": n, "child": True, "trip": trip}), {"Content-Type": "application/json"})
                    x = c.getresponse(); x.read()
                    if x.status == 200: acked[n] = (a, b, m)
                else:
                    a = q.randint(1, K); tag = f"t{n}"; tags_sent[tag] = a
                    c.request("POST", f"/edit/{a}", json.dumps({"op": "tag", "s": tag}), {"Content-Type": "application/json"})
                    x = c.getresponse(); x.read()
                    if x.status == 200: tags_acked[tag] = a
            except (OSError, http.client.HTTPException): return
    for k in range(rounds):
        th = [threading.Thread(target=client, args=(random.Random(r.random()), s.port)) for _ in range(8)]
        for x in th: x.start()
        time.sleep(r.choice([.02, .1, .3]) + r.random() * .3)
        s.stop(signal.SIGKILL)
        for x in th: x.join()
        s.start()
        rows = [json.loads(l) for l in s.ask("GET", "/dump")[1].decode().splitlines()[:-1]]
        accs = {x["id"]: x for x in rows if "balance" in x}; moves = {x["seq"]: x for x in rows if "seq" in x}; kids = {x["move_id"]: x for x in rows if "move_id" in x}
        want = {i: 1000 for i in range(1, K + 1)}
        for n, m in moves.items():
            want[m["from_id"]] -= m["amount"]; want[m["to_id"]] += m["amount"]
            if sent.get(n) != (m["from_id"], m["to_id"], m["amount"]): bad += 1; print("a transfer nobody sent, or one that failed:", m)
            if m["id"] not in kids: bad += 1; print("half a transfer:", m)
        for n, m in acked.items():
            if n not in moves: bad += 1; print("LOST an answered transfer", n, m)
        got = {i: a["balance"] for i, a in accs.items()}
        if got != want: bad += 1; print("balances do not match the transfers", got, want)
        have = {x: i for i, a in accs.items() for x in a["tags"]}
        for x, i in tags_acked.items():
            if have.get(x) != i: bad += 1; print("LOST an answered edit", x, i)
        for x, i in have.items():
            if tags_sent.get(x) != i: bad += 1; print("an edit nobody sent", x, i)
        if sum(len(a["tags"]) for a in accs.values()) != len(have): bad += 1; print("an edit twice")
        if bad: print("data kept in", t); break
    s.stop()
    if not bad: shutil.rmtree(t)
    print(f"seed {seed}: {k + 1} times kill -9, {len(acked)} answered transfers and {len(tags_acked)} edits checked, {len(sent) + len(tags_sent) - len(acked) - len(tags_acked)} unanswered; {bad} wrong")
    return bad


def open_torn(exe, folder):
    """What the program says about a data folder: its dump, or its message and exit status."""
    p = port()
    with open(folder + ".log", "wb") as log: q = subprocess.Popen([exe, str(p), folder], stdout=log, stderr=log)
    for _ in range(800):
        try: socket.create_connection(("127.0.0.1", p), 1).close(); break
        except OSError:
            if q.poll() is not None: return ("exit", q.returncode, open(folder + ".log", errors="replace").read().replace(folder, "DATA"))
            time.sleep(.01)
    c = http.client.HTTPConnection("127.0.0.1", p, timeout=60); c.request("GET", "/dump"); d = c.getresponse().read()
    c.request("POST", "/acc", json.dumps({"name": "after"}), {"Content-Type": "application/json"}); x = c.getresponse(); d2 = (x.status, x.read())
    c.close(); q.send_signal(signal.SIGTERM); q.wait(60)
    return ("dump", d, d2, open(folder + ".log", errors="replace").read().replace(folder, "DATA"))


def torn(seed, cuts, exes):
    r = random.Random(seed); t = tempfile.mkdtemp(prefix="ledger"); s = Service(exes[0], t + "/d"); bad = 0; kinds = {}
    for i in range(12): s.ask("POST", "/acc", json.dumps({"name": f"k{i}"}))
    for n in range(150):
        if r.random() < .8: s.ask("POST", "/move", json.dumps({"a": r.randint(1, 12), "b": r.randint(1, 12), "amount": r.randint(1, 30), "seq": n, "child": True}))
        else: s.ask("POST", f"/edit/{r.randint(1, 12)}", json.dumps({"op": "tag", "s": f"t{n}\n\u00e9"}))
    s.stop(signal.SIGKILL if seed % 2 else signal.SIGTERM)
    files = [f for f in os.listdir(t + "/d") if os.path.getsize(f"{t}/d/{f}") > 1000]
    data = {f: open(f"{t}/d/{f}", "rb").read() for f in files}
    for n in range(cuts):
        f = r.choice(files); b = data[f]; k = r.random(); at = r.randint(max(0, len(b) - 3000), len(b)) if r.random() < .7 else r.randint(0, len(b))
        if k < .6: how, new = "cut", b[:at]
        elif k < .7: how, new = "zeros", b[:at] + bytes(r.randint(1, 600))
        elif k < .8: how, new = "garbage", b + bytes(r.randrange(256) for _ in range(r.randint(1, 80)))
        else: at = min(at, len(b) - 1); how, new = "byte", b[:at] + bytes([b[at] ^ (1 << r.randint(0, 7))]) + b[at + 1:]
        res = []
        for i, e in enumerate(exes):
            d = f"{t}/c{i}"; shutil.rmtree(d, ignore_errors=True); shutil.copytree(t + "/d", d); open(f"{d}/{f}", "wb").write(new)
            res.append(open_torn(e, d))
        kinds[how, res[0][0]] = kinds.get((how, res[0][0]), 0) + 1
        if len(set(res)) != 1: bad += 1; print(f"DIFFERS {how} {f} at {at} of {len(b)}:", *[f"\n    {e}: {x!r:.700}" for e, x in zip(exes, res)])
        if res[0][0] == "dump" and how != "byte":  # a changed digit cannot be noticed
            rows = [json.loads(l) for l in res[0][1].decode().split("\n")[:-2]]
            want = {x["id"]: 1000 for x in rows if "balance" in x}
            mv = [x for x in rows if "seq" in x]
            for m in mv: want[m["from_id"]] -= m["amount"]; want[m["to_id"]] += m["amount"]
            if want != {x["id"]: x["balance"] for x in rows if "balance" in x} or len(mv) != len([1 for x in rows if "move_id" in x]): bad += 1; print("HALF A REQUEST after", how, f, at)
        if bad > 5: break
    if not bad: shutil.rmtree(t)
    print(f"seed {seed}: files {files}, {n + 1} damaged copies, {kinds}, {bad} wrong")
    return bad


if __name__ == "__main__":
    mode, seed, n, *exes = sys.argv[1:]
    bad = {"diff": diff, "kill": lambda a, b, e: kill(a, b, e[0]), "torn": torn}[mode](int(seed), int(n), exes)
    print("LEDGER OK" if not bad else "LEDGER DIFFERENCES"); sys.exit(bad != 0)
