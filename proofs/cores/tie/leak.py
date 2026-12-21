#!/usr/bin/env python3
"""Does anything that a change made visible leave the service before the change is on the disk? leak.py PROGRAM WORKERS"""
import http.client, http.server, os, shutil, signal, socket, subprocess, sys, tempfile, threading, time
exe, workers = sys.argv[1], int(sys.argv[2]); SYNC = 0.4
hits = []
class X(http.server.BaseHTTPRequestHandler):
    protocol_version = 'HTTP/1.1'
    def do_POST(s):
        b = s.rfile.read(int(s.headers.get('Content-Length', 0))); hits.append((time.time(), b.decode()))
        s.send_response(200); s.send_header('Content-Length', '2'); s.end_headers(); s.wfile.write(b'ok')
    def log_message(s, *a): pass
sv = http.server.ThreadingHTTPServer(('127.0.0.1', 0), X); threading.Thread(target=sv.serve_forever, daemon=True).start()
s = socket.socket(); s.bind(('127.0.0.1', 0)); p = s.getsockname()[1]; s.close()
d = tempfile.mkdtemp(prefix='leak-'); env = dict(os.environ, ZEPTO_SYNC_US=str(int(SYNC * 1e6)))
if workers: env.update(ZEPTO_THREADS=str(workers), ZEPTO_MC_POS='1')
pr = subprocess.Popen([exe, str(p), d + '/a'], env=env, stdout=subprocess.DEVNULL)
def conn(): return http.client.HTTPConnection('127.0.0.1', p, timeout=10)
def req(m, u, c=None):
    c = c or conn(); c.request(m, u); r = c.getresponse(); return r.read().decode()
for _ in range(300):
    try: req('GET', '/health'); break
    except OSError: time.sleep(.02)
out = {}
def go(name, m, u, c): 
    t = time.time(); a = req(m, u, c); out[name] = (t, time.time(), a)
def run(*rs):
    ts = [threading.Thread(target=go, args=r) for r in rs]; [t.start() or time.sleep(gap) for t in ts]; [t.join() for t in ts]
cs = [conn() for _ in range(6)]; [req('GET', '/health', c) for c in cs]
pay = '/pay?port=%d' % sv.server_port
req('POST', pay, cs[2]); bad = 0  # the connection to the other service is open now
for i in range(4):
    hits.clear(); out.clear(); gap = 0.03
    if workers: run(('add', 'POST', '/add', cs[1]), ('pay', 'POST', pay, cs[2]))
    else: run(('first', 'POST', '/add', cs[0]), ('add', 'POST', '/add', cs[1]), ('pay', 'POST', pay, cs[2])) # both wait for the fsync of the first
    n = out['add'][2]; t = out['add'][1]
    early = [(round((t - h) * 1000), b) for h, b in hits if b == n and h < t - SYNC / 4]
    e2 = out['pay'][2] == n and out['pay'][1] < t - SYNC / 4
    print(f"add made {n} rows; the other service was told {[b for _, b in hits]}, {early[0][0] if early else 0} ms before the change was stored; pay answered {out['pay'][2]}{', %d ms before' % ((t - out['pay'][1]) * 1000) if e2 else ''}")
    bad += bool(early or e2)
pr.send_signal(signal.SIGTERM); pr.wait(5); shutil.rmtree(d)
print('TOO EARLY' if bad else 'ok'); sys.exit(1 if bad else 0)
