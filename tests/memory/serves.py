"""serves.py BINARY   BINARY: tests/memory/serves, built. A program that calls serve() several times and deletes rows in between:
what is stored in the folders stays, also when a serve() has failed because its port was taken."""
import http.client, os, signal, socket, subprocess, sys, tempfile, time
exe = os.path.abspath(sys.argv[1])
def port():
    with socket.socket() as s: s.bind(("127.0.0.1", 0)); return s.getsockname()[1]
def ask(p, method, path):
    for _ in range(500):
        try: c = http.client.HTTPConnection("127.0.0.1", p, timeout=10); c.request(method, path); return c.getresponse().read().decode().replace(" ", "")
        except (OSError, http.client.HTTPException): time.sleep(.02)
    return "no answer"
def run(steps):  # (port, folder, names to add or None: this serve() fails)
    args = [x for p, f, _ in steps for x in (str(p), f)]
    log = tempfile.TemporaryFile()
    q = subprocess.Popen([exe] + args, stderr=log, stdout=log); got = []
    try:
        for p, f, names in steps:
            if names is None: continue
            for n in names: ask(p, "POST", "/add?name=" + n)
            got.append(ask(p, "GET", "/rows")); q.send_signal(signal.SIGTERM)
        q.wait(20)
    finally:
        if q.poll() is None: q.kill()
    log.seek(0); return got[-1], log.read().decode()
bad = 0
def want(what, folder, rows):
    global bad
    got = run([(port(), folder, [])])[0]; bad += got != rows
    print("ok  " if got == rows else "LOST", what, got)
with tempfile.TemporaryDirectory() as d:
    d = os.path.realpath(d); a, b, c, e = (d + "/" + x for x in "abce")
    run([(port(), b, ["b1", "b2", "b3"])]); run([(port(), a, ["a1", "a2"]), (port(), b, ["b4"])])
    want("two folders, the first:       ", a, '["a1","a2"]'); want("two folders, the second:      ", b, '["b1","b2","b3","b4"]')
    run([(port(), c, ["c1", "c2"])]); run([(port(), e, ["e1", "e2", "e3"])])
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0)); s.listen(); r = run([(s.getsockname()[1], c, None), (port(), e, ["e4"])])
    if "address already in use" not in r[1]: bad += 1; print("BAD  the port was not taken:", r[1])
    want("port taken, the first folder: ", c, '["c1","c2"]'); want("port taken, the second folder:", e, '["e1","e2","e3","e4"]')
    f = d + "/f"; run([(port(), f, ["f1", "f2"]), (port(), f, None)]); want("the same folder twice:        ", f, '["f1","f2"]')  # the second start is refused
print("SERVES OK" if not bad else f"serves: {bad} failed"); sys.exit(bad > 0)
