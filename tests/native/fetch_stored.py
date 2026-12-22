#!/usr/bin/env python3
"""No other service hears of a change before it is on the disk. The program stands still while orders and routes that tell
another service how many orders there are (over connections that are open already) come in by turns; then it handles all of them
in one turn and the disk refuses the orders (ZEPTO_TEST_FSYNC). Nobody may have been told of them, neither by a route that tries again; and no answer may
count them, whatever the route does with the error of its fetch.
    python3 tests/native/fetch_stored.py ZEPTO        (`ZEPTO build --native FILE -o OUT`, with a runtime made by HOOKS=OUT sh native/rt/build.sh)
The last line is STORED OK or FAILED"""
import http.client, http.server, os, re, shutil, signal, socket, subprocess, sys, tempfile, threading, time
here = os.path.dirname(os.path.abspath(__file__)); tmp = tempfile.mkdtemp(); bad = []; told = []; exposed = 0
class Other(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    def do_GET(s): told.append(int(s.path.split("/")[-1])); s.send_response(200); s.send_header("Content-Length", "0"); s.end_headers()
    def log_message(s, *a): pass
class Server(http.server.ThreadingHTTPServer):
    def handle_error(s, *a): pass  # a connection that ends is no news
def conn(): return http.client.HTTPConnection("127.0.0.1", port, timeout=20)
def answer(c):  # a disk that does not even take the refused lines back: a change gets no answer (tests/web/test_doubt.py)
    try: r = c.getresponse(); return r.status, r.read().decode()
    except http.client.RemoteDisconnected: return 599, ""
def number(answer): return int((re.findall(r"\d+", answer[1]) or [0])[0])
def ask(c, how, path): c.request(how, path); r = c.getresponse(); return r.status, r.read().decode()
b = subprocess.run([os.path.abspath(sys.argv[1]), "build", "--native", here + "/fetch_stored.zepto", "-o", tmp + "/svc"], capture_output=True, text=True)
if b.returncode: sys.exit(b.stdout + b.stderr + "STORED FAILED")
other = Server(("127.0.0.1", 0), Other); threading.Thread(target=other.serve_forever, daemon=True).start()
s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
fails = tmp + "/disk-fails"
p = subprocess.Popen([tmp + "/svc", str(port), tmp + "/data"], env={**os.environ, "ZEPTO_TEST_FSYNC": fails}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
try:
    for i in range(200):
        try: ask(conn(), "GET", "/health"); break
        except OSError: time.sleep(.05)
    for round in range(20):
        ok, path = round % 5 == 0, ("/tell", "/again", "/refuse", "/stream")[round % 4] + f"?port={other.server_port}"  # with a disk that works everybody is told and answered
        cs = [conn() for _ in range(8)]
        for c in cs: ask(c, "GET", "/health")
        for c in cs: c.request("GET", path)  # so that connections to the other service are open
        for c in cs: c.getresponse().read()
        base = int(ask(cs[0], "GET", "/count")[1]); told.clear()
        os.kill(p.pid, signal.SIGSTOP)
        if not ok: open(fails, "w").close()
        first = conn(); first.request("GET", "/health"); time.sleep(.05)  # alone in the first turn after the pause; the others come in the next one
        for i, c in enumerate(cs): c.request("GET", path) if i % 2 else c.request("POST", "/add")  # it depends on the system in which order they are handled
        time.sleep(.2); os.kill(p.pid, signal.SIGCONT)
        got = [answer(c) for c in cs]
        if not ok: os.remove(fails)
        now = int(ask(conn(), "GET", "/count")[1]); tells = got[1::2]
        if ok:
            if [g[0] for g in got] != [200] * 8 or now != base + 4 or sorted(told) != sorted(number(g) for g in tells): bad.append(f"round {round}: {got}, {base} -> {now} orders, told {told}")
        elif now != base or min(g[0] for g in got[::2]) < 500: bad.append(f"round {round}: the disk refused nothing: {got}, {base} -> {now}")
        else:
            exposed += any(g[0] >= 500 for g in tells)
            if any(n > base for n in told): bad.append(f"round {round}: the other service was told of {max(told)} orders, there are {now}")
            if any(number(g) > base for g in tells): bad.append(f"round {round}: an answer counts orders that are gone: {tells}")
        for _ in range(100):  # until changes are taken again
            if ask(conn(), "POST", "/add")[0] == 200: break
            time.sleep(.05)
    if exposed < 6: bad.append(f"only in {exposed} rounds of 16 a route had read an order that was refused: this run says little")
finally: p.kill(); p.wait(); other.shutdown(); shutil.rmtree(tmp)
print(*bad, sep="\n", end="\n" if bad else ""); print("STORED", "FAILED" if bad else "OK"); sys.exit(bool(bad))
