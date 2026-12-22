#!/usr/bin/env python3
"""What clients of the whole server saw, for History.lean, which decides whether it is right. Parallel random clients ask service.zepto,
every answer with its place in the order (X-Pos); at the end the server is stopped or killed, and started once more to show its data.
  history.py PROGRAM OUT [--rounds 4] [--secs 2] [--clients 8] [--workers 0] [--seed 1] [--disk US] [--known N]
workers 0: 1 to 4. known: a mistake that is provoked (run.sh).
OUT, one line each, times in ns from the start of the round, texts without spaces:
  run ROUND WORKERS HOW
  R CLIENT NUMBER SENT ANSWERED POS STATUS ROUTE ID TO N NAME<tab>BODY     ANSWERED 0: no answer came; POS -1: none was told
  E CLIENT NUMBER TIME<tab>DATA            an event of the stream that this request opened
  H NAME N TIME                            what the other service was asked (`fetch`)
  D ID NAME N TAGS                         a row after the new start
  end CHANGES                              how many changes the file held before it
  died | hangs                             it had ended by itself; it did not end within 15 s"""
import argparse, atexit, http.client, http.server, multiprocessing as mp, os, random, select, shutil, signal, socket, subprocess, tempfile, threading, time

# --- what depends on the prototype ---
def settings(workers, disk): return {'ZEPTO_THREADS': str(workers), 'ZEPTO_MC_POS': '1', 'ZEPTO_SYNC_US': str(disk)}
def changes(folder, before=0): # one line of the file is one change; what a kill cut off does not count
    with open(folder + '/tables.jsonl', 'rb') as f: return f.read().count(b'\n') - before

def now(): return time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW) # the same in all processes (time.monotonic of the Mac is not)
started = []
def leave(): # nothing that was started outlives this script
    for pr in started:
        if pr.poll() is None: # not reaped yet: the numbers are still its own
            for k in children(pr) + [pr.pid]:
                try: os.kill(k, 9)
                except OSError: pass
def start(exe, folder, env):
    s = socket.socket(); s.bind(('127.0.0.1', 0)); port = s.getsockname()[1]; s.close()
    pr = subprocess.Popen([exe, str(port), folder], env={**os.environ, **env}, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE); started.append(pr)
    for _ in range(600):
        try:
            c = http.client.HTTPConnection('127.0.0.1', port, timeout=20); c.request('GET', '/health'); h = c.getresponse(); h.read(); c.close()
            if h.getheader('X-Pos') is None: raise SystemExit('history.py: this runtime does not say the place of each request in the order (header X-Pos)')
            return port, pr
        except OSError: time.sleep(.02)
        if pr.poll() is not None: break
    return 0, pr

class Other(http.server.BaseHTTPRequestHandler): # the other service: slow now and then
    protocol_version = 'HTTP/1.1'
    def do_POST(self):
        b = self.rfile.read(int(self.headers.get('Content-Length', 0))).decode(); self.server.hits.append((b, now()))
        if random.random() < .3: time.sleep(random.random() * .01)
        self.send_response(200); self.send_header('Content-Length', '2'); self.end_headers(); self.wfile.write(b'ok')
    def log_message(self, *a): pass
class Server(http.server.ThreadingHTTPServer):
    daemon_threads = True
    def handle_error(self, *a): pass # the program that asked was killed

def request(r, top, unique, known): # route, id, to, n, name
    i = lambda: r.randint(max(1, top - 12), top + 1) if r.random() < .5 else r.randint(1, 8)
    n = r.randint(0, 9); name = r.choice((unique, 'h%d' % r.randint(1, 30))); x = r.random()
    if known == 1 and x < .1: return 'patch', i(), 0, 0, name
    for p, q in ((.14, ('add', 0, 0, n, name)), (.20, ('stamp', 0, 0, 0, unique)), (.28, ('set', i(), 0, n, name)), (.32, ('tag', i(), 0, 0, 't')), (.34, ('copy', i(), i(), 0, '-')), (.35, ('torn', i(), 0, 0, name)),
                 (.39, ('move', i(), i(), n, '-')), (.43, ('many', 0, 0, n, unique)), (.47, ('del', i(), 0, 0, '-')), (.56, ('once', 0, 0, 0, name)),
                 (.63, ('get', i(), 0, 0, '-')), (.69, ('find', 0, 0, 0, name)), (.74, ('sum', 0, 0, 0, '-')), (.77, ('slow', 0, 0, 0, '-')),
                 (.84, ('now', 0, 0, 0, '-')),
                 (.89, ('pay', 0, 0, 0, unique)), (.93, ('ask', 0, 0, 0, unique)), (.97, ('live', 0, 0, 0, unique))):
        if x < p: return q
    return 'feed', 0, 0, 0, '-'

KNOWS = dict(add='name n', stamp='name', set='id name n', tag='id name', copy='id to', torn='id name', move='id to n', many='name n', once='name', get='id', find='name', live='name',
             patch='id name', pay='port name', ask='port name', **{'del': 'id'})
def args(port, what, i, to, n, name): # only what the route knows
    v = dict(id=i, to=to, n=n, name=name, port=port); return '?' + '&'.join(f'{k}={v[k]}' for k in KNOWS.get(what, '').split())

READS = ('get', 'find', 'sum', 'slow', 'now', 'live', 'feed')
def client(port, other, me, seed, until, t0, known, out):
    r = random.Random(seed); c = http.client.HTTPConnection('127.0.0.1', port, timeout=20); got = []; top = 1; k = 0
    while now() < until:
        k += 1; what, i, to, n, name = q = request(r, top, f'c{me}-{k}', known)
        t = now() - t0; answered, pos, status, body = 0, -1, 0, ''; events = []
        try:
            c.request('GET' if what in READS else 'POST', '/' + what + args(other, *q))
            a = c.getresponse()
            if a.getheader('Content-Type') == 'text/event-stream':
                while (l := a.readline()):
                    if l.startswith(b'data: '): events.append((now() - t0, l[6:-1].decode()))
                if len(events) == 2: status = 200; answered = now() - t0 # else the server was killed
            else: body = a.read().decode(); answered, status, pos = now() - t0, a.status, int(a.getheader('X-Pos'))
        except (OSError, http.client.HTTPException): status = 0
        got.append(f'R {me} {k} {t} {answered} {pos} {status} {what} {i} {to} {n} {name}\t{body if status < 400 else ""}\n')
        got += [f'E {me} {k} {t}\t{d}\n' for t, d in events]
        if not status: break
        if status == 200 and what in ('add', 'stamp', 'live', 'pay'):
            top = max(top, int(events[0][1] if events else body.split()[0 if what == 'add' else 1]))
    out.put(''.join(got))

def children(pr): # the container has neither pgrep nor ps
    if os.path.exists('/proc/self/stat'):
        parent = {}
        for p in filter(str.isdigit, os.listdir('/proc')):
            try:
                with open(f'/proc/{p}/stat') as f: parent[int(p)] = int(f.read().rsplit(')', 1)[1].split()[1])
            except OSError: pass # it has just ended
        return [k for k, v in parent.items() if v == pr.pid]
    return [int(k) for k in subprocess.run(['pgrep', '-P', str(pr.pid)], capture_output=True, text=True).stdout.split()]
def end(pr, how, r): # stops the server or kills all, the journal process or one worker, in the middle of its work: '', or what is wrong
    if pr.poll() is not None: return 'died\n'
    kids = children(pr)
    if how == 'stop': pr.send_signal(signal.SIGTERM)
    elif how == 'worker' and kids: os.kill(r.choice(kids), 9)
    else:
        if how == 'kill': os.kill(pr.pid, signal.SIGSTOP); [os.kill(k, 9) for k in kids]
        pr.kill()
    until = time.time() + 15; fd = pr.stderr.fileno()
    while time.time() < until:
        if select.select([fd], [], [], 1)[0] and not os.read(fd, 65536): pr.wait(); return '' # the pipe ends with the last process
    for k in kids + [pr.pid]:
        try: os.kill(k, 9)
        except OSError: pass
    pr.wait(); return 'hangs\n'

def main():
    p = argparse.ArgumentParser(); p.add_argument('program'); p.add_argument('out')
    for k, v in dict(rounds=4, clients=8, workers=0, seed=1, disk=-1, known=0).items(): p.add_argument('--' + k, type=int, default=v)
    p.add_argument('--secs', type=float, default=2); a = p.parse_args(); a.program = os.path.abspath(a.program)
    def late(*_): raise SystemExit('history.py: no end in sight') # whatever hangs, it does not hang for hours
    atexit.register(leave); signal.signal(signal.SIGALRM, late); signal.alarm(int(60 + a.rounds * (a.secs + 45)))
    sv = Server(('127.0.0.1', 0), Other); threading.Thread(target=sv.serve_forever, daemon=True).start()
    with open(a.out, 'w') as f:
        for rnd in range(a.rounds):
            r = random.Random(a.seed * 1000 + rnd); d = tempfile.mkdtemp(prefix='history-'); sv.hits = []
            workers = a.workers or 1 + (rnd + a.seed) % 4; how = r.choice(('stop', 'kill', 'journal', 'worker'))
            if a.known == 4: workers, how = 1, 'worker'
            env = settings(workers, a.disk if a.disk >= 0 else r.choice((0, 300, 5000, 20000))); port, pr = start(a.program, d + '/a', env)
            if not port: raise SystemExit('it does not start: ' + pr.stderr.read().decode()[:500])
            first = changes(d + '/a'); t0 = now(); until = t0 + int(a.secs * 1e9); q = mp.Queue()
            if how != 'stop': until += 10**10 # until they are cut off
            cs = [mp.Process(target=client, args=(port, sv.server_port, i, r.random(), until, t0, a.known, q), daemon=True) for i in range(a.clients)] # daemon: if this script fails, it ends
            for c in cs: c.start()
            if how != 'stop': time.sleep(a.secs * r.uniform(.5, 1))
            if a.known == 4: # after its first event the worker takes the lock and keeps it for 15 s
                c = http.client.HTTPConnection('127.0.0.1', port); c.request('GET', '/hold'); c.getresponse().readline(); time.sleep(2)
            if how != 'stop': wrong = end(pr, how, r)
            f.write(f'run {rnd} {workers} {how}\n'); [f.write(q.get(timeout=90)) for _ in cs]; [c.join(30) for c in cs]
            f.writelines(f'H {b} {t - t0}\n' for b, t in list(sv.hits))
            if how == 'stop': wrong = end(pr, how, r)
            f.write(wrong)
            n = changes(d + '/a', first); port, pr = start(a.program, d + '/a', env)
            if port:
                c = http.client.HTTPConnection('127.0.0.1', port, timeout=20); c.request('GET', '/dump')
                f.writelines(f'D {l}\n' for l in c.getresponse().read().decode().splitlines()); end(pr, 'stop', r)
            f.write(f'end {n}\n' if port else 'no start\n'); shutil.rmtree(d)
if __name__ == '__main__': main()
