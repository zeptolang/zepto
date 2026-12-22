#!/usr/bin/env python3
"""An event stream that pauses first, while another request runs in the same worker: is an event sent twice? twice.py PROGRAM WORKERS"""
import http.client, os, shutil, signal, socket, subprocess, sys, tempfile, threading, time
exe, workers = sys.argv[1], int(sys.argv[2])
s = socket.socket(); s.bind(('127.0.0.1', 0)); p = s.getsockname()[1]; s.close()
d = tempfile.mkdtemp(prefix='twice-'); env = dict(os.environ, ZEPTO_SYNC_US='300')
if workers: env.update(ZEPTO_THREADS=str(workers), ZEPTO_MC_POS='1')
pr = subprocess.Popen([exe, str(p), d + '/a'], env=env, stdout=subprocess.DEVNULL)
def req(m, u):
    c = http.client.HTTPConnection('127.0.0.1', p, timeout=10); c.request(m, u); r = c.getresponse(); return r.read().decode()
for _ in range(300):
    try: req('GET', '/health'); break
    except OSError: time.sleep(.02)
bad = 0
for other in ('GET /health', None):
    out = []; t = threading.Thread(target=lambda: out.append(req('GET', '/ev'))); t.start(); time.sleep(.08)
    if other: req(*other.split())
    t.join(); ev = [l[6:] for l in out[0].splitlines() if l.startswith('data: ')]; bad += len(ev) != 2
    print(f'{other or "alone"}: {ev}')
pr.send_signal(signal.SIGTERM); pr.wait(5); shutil.rmtree(d); sys.exit(1 if bad else 0)
