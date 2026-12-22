#!/usr/bin/env python3
"""No other service hears of a change before it is on the disk. The program stands still while an order, a route that tells
another service how many orders there are (over a connection that is open already), and a second order come in; then it handles
all three in one turn and the disk refuses the orders (ZEPTO_TEST_FSYNC). Nobody may have been told of them.
    python3 tests/native/fetch_stored.py ZEPTO        (`ZEPTO build --native FILE -o OUT`, with a runtime made by HOOKS=OUT sh native/rt/build.sh)
The last line is STORED OK or FAILED"""
import http.client, http.server, os, shutil, signal, socket, subprocess, sys, tempfile, threading, time
here = os.path.dirname(os.path.abspath(__file__)); tmp = tempfile.mkdtemp(); bad = []; told = []
class Other(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    def do_GET(s): told.append(int(s.path.split("/")[-1])); s.send_response(200); s.send_header("Content-Length", "0"); s.end_headers()
    def log_message(s, *a): pass
class Server(http.server.ThreadingHTTPServer):
    def handle_error(s, *a): pass  # a connection that ends is no news
def conn(): return http.client.HTTPConnection("127.0.0.1", port, timeout=20)
def ask(c, how, path): c.request(how, path); r = c.getresponse(); return r.status, r.read().decode()
b = subprocess.run([os.path.abspath(sys.argv[1]), "build", "--native", here + "/fetch_stored.zepto", "-o", tmp + "/svc"], capture_output=True, text=True)
if b.returncode: sys.exit(b.stdout + b.stderr + "STORED FAILED")
other = Server(("127.0.0.1", 0), Other); threading.Thread(target=other.serve_forever, daemon=True).start()
s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
fails = tmp + "/disk-fails"; tell = f"/tell?port={other.server_port}"
p = subprocess.Popen([tmp + "/svc", str(port), tmp + "/data"], env={**os.environ, "ZEPTO_TEST_FSYNC": fails}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
try:
    for i in range(200):
        try: ask(conn(), "GET", "/health"); break
        except OSError: time.sleep(.05)
    cs = [conn() for _ in range(3)]
    for c in cs: ask(c, "GET", "/health")
    for round in range(4):
        ok = round % 2  # with a disk that works everybody is told and answered
        base = int(ask(cs[0], "GET", "/count")[1]); ask(cs[1], "GET", tell); told.clear()  # and the connection to the other service is open
        os.kill(p.pid, signal.SIGSTOP)
        if not ok: open(fails, "w").close()
        for c, how, path in zip(cs, ("POST", "GET", "POST"), ("/add", tell, "/add")): c.request(how, path)
        time.sleep(.2); os.kill(p.pid, signal.SIGCONT)
        got = [(r.status, r.read().decode()) for r in (c.getresponse() for c in cs)]
        if not ok: os.remove(fails)
        now = int(ask(cs[0], "GET", "/count")[1])
        if ok:
            if [g[0] for g in got] != [200] * 3 or now != base + 2 or told != [int(got[1][1])]: bad.append(f"round {round}: {got}, {base} -> {now} orders, told {told}")
        elif now != base or got[0][0] < 500 or got[2][0] < 500: bad.append(f"round {round}: the disk refused nothing: {got}, {base} -> {now}")
        elif any(n > base for n in told): bad.append(f"round {round}: the other service was told of {told[0]} orders, there are {now}")
        elif got[1][0] == 200 and int(got[1][1]) > base: bad.append(f"round {round}: the answer counts orders that are gone: {got[1]}")
        for _ in range(100):  # until changes are taken again
            if ask(cs[0], "POST", "/add")[0] == 200: break
            time.sleep(.05)
finally: p.kill(); p.wait(); other.shutdown(); shutil.rmtree(tmp)
print(*bad, sep="\n", end="\n" if bad else ""); print("STORED", "FAILED" if bad else "OK"); sys.exit(bool(bad))
