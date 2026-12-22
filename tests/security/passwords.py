"""Passwords are hashed beside other requests: `python3 tests/security/passwords.py zepto [--binary] [--only=NAME,...] [--rounds=N]`.

A route that hashes is left, other requests run, and then it runs again from its start with the known hash. Nobody may see that:
everything a route does happens once, and the answers are those of requests that run one after the other. With --binary the first
argument is a service (passwords.zepto) that has been built already.
"""
import os, random, re, shutil, signal, socket, statistics, sys, threading, time
from costs import ask, build, dial, guard, request
from webtest import Server

OPTS = dict(a.lstrip("-").partition("=")[::2] for a in sys.argv[2:])
BESIDE = ["nothing", "reads", "table", "failed", "tokens"]
ONCE = ["scalar", "in a function", "pattern", "append", "argument", "result", "other name", "default", "map", "map +=", "set", "nested", "field",
        "method", "own get", "function value", "literal", "caught", "print", "eprint", "file", "remove", "folder", "fetch"]


def hash_ms(s, of=statistics.median):
    """How long this machine needs for a hash, now."""
    return of([timed(s, "/unknown", {"known": False}) for _ in range(5)]) * 1000


def timed(s, path, value):
    t = time.time()
    s.post(path, json=value, timeout=60)
    return time.time() - t


def once(s):
    """what a route did before the hash happens once; the hash runs beside others where that is possible, and nowhere else"""
    bad = []
    for what in BESIDE + ONCE:
        got = []
        for _ in range(3):
            open(s.dir + ".old", "w").close()
            got.append(s.post("/do/" + what.replace(" ", "%20").replace("+", "%2B"), timeout=60))
        one = hash_ms(s, min)  # the fastest, here and below: a run that hashes itself is never faster than that, however busy the machine is
        if any(r.status != 200 for r in got):
            bad.append(f"{what}: {got[0].status} {got[0].text[:200]}")
            continue
        took = min(int(r.text) for r in got)  # the run that answered: a hash and a check, or nothing
        if (took < one / 2) != (what in BESIDE):
            bad.append(f"{what}: the last run took {took} ms, a hash {one:.0f}")
    counts, want = s.get("/counts").text, "12 3 3 15 6 0 3 3 3 3 3 6"
    if counts != want:
        bad.append(f"the counts are {counts}, not {want}")
    if s.get("/bump").text != "4":
        bad.append("the function value was called more often than three times")
    if s.get("/fetched").text != "4":
        bad.append("fetch asked more often than three times")
    for name in "abc":
        s.post("/owned/" + name, timeout=60)
    if (owners := s.get("/counts").text.split()[5]) != "3":
        bad.append(f"the function of a parameter ran {owners} times, not 3")
    if (t := open(s.dir + ".txt").read() if os.path.exists(s.dir + ".txt") else "") != "xxx":
        bad.append(f"the file has {t!r}")
    if t:
        os.unlink(s.dir + ".txt")
    shutil.rmtree(s.dir + ".d", ignore_errors=True)
    r = s.get("/events", timeout=60)
    if not re.fullmatch(r"data: one\n\ndata: \d+\n\n", r.text):
        bad.append(f"events: {r.status} {r.text!r}")
    s.stop()
    if (n := s.output().count("printed\n")) != 6:
        bad.append(f"6 lines should be printed, not {n}")
    s.start()
    return bad


def input(s):
    """what can be read only once is read once: standard input, a pipe; a route finds what it was given unchanged in its second run"""
    bad = [f"line {i}: {t}" for i in "12" if (t := s.get("/line", timeout=60).text) != i]
    if (t := s.get("/rest", timeout=60).text) != "3\n4\n":
        bad.append(f"the rest: {t!r}")
    os.mkfifo(s.dir + ".pipe")
    out = []
    t = threading.Thread(target=lambda: out.append(ask(s.port, request("GET", "/pipe"), 10)[1]), daemon=True)
    t.start()
    with open(s.dir + ".pipe", "w") as f:
        f.write("once")
    t.join(12)
    if not out or not out[0].endswith(b"once"):
        bad.append(f"a pipe: {out}")
        os.killpg(s.proc.pid, signal.SIGKILL)  # it stands in the second reading
    os.unlink(s.dir + ".pipe")
    if bad:
        return bad
    for _ in range(3):
        r = s.post("/given", json={"most": 1, "names": ["a"], "hits": {"x": 1}}, headers={"X-Mine": "a"}, timeout=60)
        if r.text != "2 2 ax":
            bad.append(f"what the route was given: {r.status} {r.text}")
    part = b"--XX\r\nContent-Disposition: form-data; name=\"%s\"\r\n\r\n%s\r\n"
    form = part % (b"name", b"me") + part.replace(b"\"\r\n", b"\"; filename=\"a.png\"\r\n", 1) % (b"photo", b"x" * 5000) + b"--XX--\r\n"
    if (t := ask(s.port, request("POST", "/photo", [("Content-Type", "multipart/form-data; boundary=XX")], form), 60)[1])[-13:] != b"me a.png 5000":
        bad.append(f"an upload: {t[-200:]}")
    if any(s.get("/clock", timeout=60).text != "true" for _ in range(5)):
        bad.append("a password that is another one in the second run is refused")
    one, clock = hash_ms(s, min), 1e9
    for _ in range(5):
        t = time.time()
        s.get("/clock", timeout=60)
        clock = min(clock, (time.time() - t) * 1000)
    if clock > 6 * one:  # one hash for nothing, then two
        bad.append(f"such a route takes {clock:.0f} ms, a hash {one:.0f}")
    return bad


def mixed(s):
    """routes that wait in fetch while others hash: each still knows what it has done"""
    n, went = 40, []

    def client(i):
        for k in range(n // 8):
            went.append(s.post("/do/" + ("fetch" if (i + k) % 2 else "nothing"), timeout=120).status)
    ts = [threading.Thread(target=client, args=(i,)) for i in range(16)]
    [t.start() for t in ts]
    [t.join() for t in ts]
    asked = int(s.get("/fetched").text) - 1
    return [f"{went}"] * (set(went) != {200}) + [f"{n} routes have asked {asked} times"] * (asked != n)


def busy(s):
    """two clients keep the processor busy with a route of 60 ms: a login still ends within a few of their rounds"""
    s.post("/register", json={"name": "a", "password": "x"})
    stop, rounds, logins = [], [], []

    def work():
        while not stop:
            rounds.append(ask(s.port, request("GET", "/work?ms=60"), 60)[0])
    ts = [threading.Thread(target=work) for _ in range(2)]
    [t.start() for t in ts]
    time.sleep(0.5)
    for _ in range(5):
        logins.append(timed(s, "/login", {"name": "a", "password": "x"}))
    stop.append(1)
    [t.join() for t in ts]
    one, took, most = statistics.median(rounds), statistics.median(logins), statistics.median(rounds) * 4 + hash_ms(s, min) / 1000 * 8
    print(f"     a login takes {took * 1000:.0f} ms, the others {one * 1000:.0f} ms; load {os.getloadavg()[0]:.0f}")
    bad = [f"a login takes {took / one:.1f} rounds, more than {most / one:.1f}"] if took > most else []
    waits, one = [], hash_ms(s, min)
    for _ in range(15):  # and one login on a service that has nothing else to do holds nobody up
        time.sleep(0.15)
        t = threading.Thread(target=timed, args=(s, "/unknown", {"known": False}))
        t.start()
        longest = 0
        while t.is_alive():
            longest = max(longest, ask(s.port, request("GET", "/health"), 60)[0] * 1000)
        waits.append(longest)
    waits = sorted(waits)[4]  # the machine itself makes some of them slow
    return bad + [f"another request waits {waits:.1f} ms for one login, a hash takes {one:.1f}"] * (waits > one / 2)


def many(s):
    """more hashes in one request than are kept"""
    bad = []
    for n in (1, 7, 8, 9, 12):
        r = s.post("/many", json={"n": n}, timeout=60)
        if r.status != 200:
            bad.append(f"{2 * n} hashes: {r.status} {r.text[:200]}")
    if (steps := s.get("/counts").text.split()[-1]) != "5":
        bad.append(f"{steps} rows, not 5")
    return bad


def order(s):
    """logins and registrations beside changes: every answer is the one of requests that run one after the other"""
    seen, lock, end = [], threading.Lock(), time.time() + float(OPTS.get("seconds", 12))

    def client(seed):
        r = random.Random(seed)
        while time.time() < end:
            what, name, word = r.choice(["register", "login", "login", "login", "change", "remove"]), r.choice("abcd"), r.choice("xy")
            a = s.post("/" + what, json={"name": name, "password": word}, timeout=120)
            with lock:
                seen.append((what, name, word, a.status, a.json() if a.status else a.text))

    ts = [threading.Thread(target=client, args=(i,)) for i in range(16)]
    [t.start() for t in ts]
    [t.join() for t in ts]
    bad, users, ids, after = [], {}, 0, {}
    done = sorted((x for x in seen if x[3] in (200, 201)), key=lambda x: x[4]["step"])
    for x in seen:
        if x[3] in (401, 404, 409):
            after.setdefault(int(x[4]["error"].split()[-1]), []).append(x)
        elif x[3] not in (200, 201):
            bad.append(f"{x}")
    if [x[4]["step"] for x in done] != list(range(1, len(done) + 1)):
        bad.append("the steps are not 1, 2, 3, ...")
    for i in range(len(done) + 1):
        if i:
            what, name, word, status, a = done[i - 1]
            u = users.get(name)
            if what == "register":
                ids += 1
                ok, users[name] = u is None and a["id"] == ids, [ids, word, 0]
            elif u is None:
                ok = False
            elif what == "login":
                ok = u[1] == word and a["id"] == u[0] and a["changed"] == u[2]
            elif what == "change":
                u[1], u[2] = word, u[2] + 1
                ok = a["id"] == u[0] and a["changed"] == u[2]
            else:
                ok = users.pop(name)[0] == a["id"]
            if not ok:
                bad.append(f"step {i}: {done[i - 1]}, but the user was {u}")
        for x in after.get(i, []):
            what, name, word, status, a = x
            u = users.get(name)
            if not {"register": status == 409 and u, "login": status == 401 and (not u or u[1] != word)}.get(what, status == 404 and not u):
                bad.append(f"after step {i}: {x}, but the user was {u}")
    print(f"     {len(seen)} requests, {len(done)} of them changes")
    return bad[:10] + ([] if len(seen) > 50 else [f"only {len(seen)} requests"])


def flood(s):
    """twenty clients that log in all the time: other requests do not wait for them"""
    s.post("/register", json={"name": "a", "password": "x"})
    one, stop = hash_ms(s), []
    body = request("POST", "/login", [("Content-Type", "application/json")], b'{"name":"a","password":"wrong"}')

    def client():
        while not stop:
            ask(s.port, body, 60)

    ts = [threading.Thread(target=client) for _ in range(20)]
    [t.start() for t in ts]
    time.sleep(0.5)
    took, calm, other = [], [], Server(s.cmd).start()  # another one that nobody logs in to: what the machine itself makes slow
    for _ in range(500):
        took.append(ask(s.port, request("GET", "/health"), 60)[0] * 1000)
        calm.append(ask(other.port, request("GET", "/health"), 60)[0] * 1000)
        time.sleep(0.003)
    stop.append(1)
    [t.join() for t in ts]
    other.stop()  # not close: both write to one log
    shutil.rmtree(other.dir, ignore_errors=True)
    took.sort()
    calm.sort()
    print(f"     a hash takes {one:.0f} ms; other requests: p50 {took[250]:.1f} ms, p99 {took[495]:.1f} ms, longest {took[-1]:.1f} ms; "
          f"without logins: {calm[250]:.1f}, {calm[495]:.1f}, {calm[-1]:.1f} ms; load {os.getloadavg()[0]:.0f}")
    most = float(OPTS.get("p99", 5 * one))  # one after the other each would wait for 20 hashes
    bad = [f"p99 is {took[495]:.1f} ms, more than {most:.0f}"] if took[495] > most else []
    return bad + [f"p50 is {took[250]:.1f} ms: slices of 1 ms were promised"] * (took[250] > 10)


def crowd(s):
    """more hashes wait than are allowed to: the rest is refused at once, and the service goes on"""
    s.post("/register", json={"name": "a", "password": "x"})
    n, body = 300, request("POST", "/login", [("Content-Type", "application/json")], b'{"name":"a","password":"wrong"}')
    out = s.parallel([lambda: ask(s.port, body, 170) for _ in range(n)])
    kinds = {}
    for x in out:
        k = x[1][9:12].decode() if isinstance(x, tuple) else repr(x)
        kinds[k] = kinds.get(k, 0) + 1
    ok = set(kinds) == {"401", "503"} and 256 <= kinds["401"] < n
    text = next((x[1].partition(b"\r\n\r\n")[2] for x in out if x[1][9:12] == b"503"), b"")
    bad = [] if ok else [f"answers: {kinds}"]
    if ok and text != b'{"error": "too many passwords wait to be checked at the moment"}':
        bad.append(f"the text is {text}")
    if s.post("/login", json={"name": "a", "password": "x"}).status != 200:
        bad.append("no login afterwards")
    return bad


def connections(s):
    """clients that send more behind a login, or go away"""
    bad, js = [], [("Content-Type", "application/json")]
    def raw(path, body):
        return request("POST", path, js, body).replace(b"Connection: close\r\n", b"")
    with dial(s.port, 60) as k:
        k.sendall(raw("/register", b'{"name":"p","password":"x"}') + raw("/login", b'{"name":"p","password":"x"}') + raw("/login", b'{"name":"p","password":"y"}') + request("GET", "/health"))
        out = b""
        while b := k.recv(65536):
            out += b
    if [x[:3] for x in out.split(b"HTTP/1.1 ")[1:]] != [b"201", b"200", b"401", b"200"] or not out.endswith(b"ok"):
        bad.append(f"four requests at once: {out}")
    for i in range(20):
        k = dial(s.port, 60)
        k.sendall(raw("/register", b'{"name":"gone%d","password":"x"}' % i))
        if i % 2:
            k.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, b"\1\0\0\0\0\0\0\0")
        time.sleep(0.002 * (i % 5))
        k.close()
    for i in range(30):  # gone while the first hash of a stream waits
        k = dial(s.port, 60)
        k.sendall(request("GET", "/hash-events"))
        time.sleep(0.002 * (i % 8))
        k.close()
    if (t := s.get("/hash-events", timeout=60).text) != "data: 118\n\n":
        bad.append(f"a stream behind a hash: {t!r}")
    s.get("/health")
    until = time.time() + 30
    while time.time() < until and int(s.get("/counts").text.split()[-1]) < 20:
        time.sleep(0.05)
    there = [s.post("/login", json={"name": f"gone{i}", "password": "x"}, timeout=60).status for i in range(20)]
    if any(there[i] != 200 for i in range(0, 20, 2)):
        bad.append(f"users of clients that had closed: {there}")
    return bad


def stopping(s):
    """SIGTERM while many hashes wait: the service ends in time and without a complaint, and does not store half of anything"""
    js = [("Content-Type", "application/json")]
    ts = [threading.Thread(target=ask, args=(s.port, request("POST", "/register", js, b'{"name":"n%d","password":"x"}' % i), 20)) for i in range(150)]
    [t.start() for t in ts]
    time.sleep(0.3)
    t = time.time()
    s.proc.send_signal(signal.SIGTERM)
    s.proc.wait(20)
    took = time.time() - t
    [t.join() for t in ts]
    bad = [f"it took {took:.1f} s"] if took > 4 else []
    if s.proc.returncode or "error" in s.output():
        bad.append(f"status {s.proc.returncode}, {s.output()[-300:]}")
    s.start()
    n = int(s.get("/counts").text.split()[-1])
    there = sum(s.post("/login", json={"name": f"n{i}", "password": "x"}, timeout=60).status == 200 for i in range(n + 5))
    if n == 0 or there > n:
        bad.append(f"{n} registrations are stored, {there} users can log in")
    return bad


def unknown(s):
    """an unknown user is refused after the same time as a wrong password"""
    a, b = [], []
    for _ in range(25):
        a.append(timed(s, "/unknown", {"known": False}))
        b.append(timed(s, "/unknown", {"known": True}))
    a, b = min(a), min(b)
    bad = [] if s.post("/unknown", json={"known": False}).text == "false" == s.post("/unknown", json={"known": True}).text else ["not false"]
    print(f"     no hash {a * 1000:.1f} ms, a wrong one {b * 1000:.1f} ms")
    return bad + ([] if 0.85 < a / b < 1.18 else [f"without a hash {a * 1000:.1f} ms, with one {b * 1000:.1f} ms"])


CASES = [once, input, mixed, busy, many, order, flood, crowd, connections, stopping, unknown]


def main():
    binary = os.path.abspath(sys.argv[1] if OPTS.get("binary") is not None else build(os.path.abspath(sys.argv[1]), "passwords.zepto"))
    failed = 0
    for case in CASES:
        if OPTS.get("only") and case.__name__ not in OPTS["only"].split(","):
            continue
        s = guard(Server(["sh", "-c", 'printf "1\\n2\\n3\\n4\\n" | exec "$0" "$@"', binary] if case is input else [binary]).start())
        bad = case(s)
        if s.proc.poll() is not None:
            bad.append(f"the service ended with {s.proc.returncode}")
        s.close()
        failed += bool(bad)
        print(f"{'FAIL' if bad else 'ok  '} {case.__name__}" + "".join("\n     " + b for b in bad), flush=True)
    print(f"passwords: {failed} failed" if failed else "PASSWORDS OK")
    sys.exit(failed > 0)


if __name__ == "__main__":
    main()
