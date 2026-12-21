"""Endless recursion in a route of a native service (dev container, from the working copy):

    python3 tests/native/weboverflow.py ZEPTO

Builds tests/native/web/overflow/endless.zepto natively, asks /deep/100, /endless (500, its line on
stderr), /caught (a try of the program does not catch it: 500 too), /endless 20 times more and
/deep/5000, then stops the service with SIGTERM: it must have answered everything and end with status 0.
The last line is OVERFLOW OK or OVERFLOW FAILED."""
import os, signal, socket, subprocess, sys, tempfile, time, shutil

def ask(port, path):
    s = socket.create_connection(("127.0.0.1", port), timeout=30)
    s.sendall(b"GET %s HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n" % path.encode())
    out = b""
    while True:
        b = s.recv(65536)
        if not b: break
        out += b
    s.close()
    return out.split(b"\r\n", 1)[0].decode() + " " + out.rsplit(b"\r\n\r\n", 1)[-1].decode()

zepto = os.path.abspath(sys.argv[1])
svc = os.path.join(os.path.dirname(os.path.abspath(__file__)), "web", "overflow", "endless.zepto")
t = tempfile.mkdtemp(dir=os.path.dirname(zepto))
ok = True
try:
    subprocess.run([zepto, "build", "--native", svc, "-o", t + "/s"], check=True)
    s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
    err = open(t + "/err", "wb+")
    p = subprocess.Popen([t + "/s", str(port), t + "/data"], stdout=subprocess.PIPE, stderr=err)
    time.sleep(0.5)
    want = [("/deep/100", "HTTP/1.1 200 OK 100"), ("/endless", 'HTTP/1.1 500 Internal Server Error {"error": "internal error"}'),
            ("/caught", 'HTTP/1.1 500 Internal Server Error {"error": "internal error"}')]
    want += [("/endless", want[1][1])] * 20 + [("/deep/5000", "HTTP/1.1 200 OK 5000")]
    for path, w in want:
        got = ask(port, path)
        if got != w:
            ok = False
            print("%s: %r, not %r" % (path, got, w))
    p.send_signal(signal.SIGTERM)
    out = p.communicate(timeout=30)[0]
    err.seek(0)
    log = err.read().decode()
    lines = [l for l in log.splitlines() if not l.startswith("    ")]  # the at lines and "... N more calls"
    print("stderr: %d lines, the first ones: %r" % (len(log.splitlines()), log[:300]))
    if lines != ["GET /endless: stack overflow", "GET /caught: stack overflow"] + ["GET /endless: stack overflow"] * 20 or p.returncode != 0 or out != b"stopped\n":
        ok = False
        print("unexpected: status %s, stdout %r, stderr without at lines %r" % (p.returncode, out, lines[:5]))
finally:
    shutil.rmtree(t, ignore_errors=True)
print("OVERFLOW OK" if ok else "OVERFLOW FAILED")
sys.exit(0 if ok else 1)
