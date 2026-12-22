"""A data folder goes back and forth between services built by an older Zepto and by this one; every answer must stay the
same, also after kill -9, after a copy by `zepto backup` of the other version, and when version 2 of the program changes
the tables.
    python3 tests/upgrade/upgrade.py path/to/zepto path/to/older/zepto [PROGRAM]      (0.2.6 needs Go; it runs on Linux)
PROGRAM is v1.zepto, already built for another processor that this computer can run too. The last line is UPGRADE OK."""
import http.client, json, os, random, shutil, socket, subprocess, sys, tempfile, time
if len(sys.argv) < 3: sys.exit(__doc__)
zepto_new, zepto_old = map(os.path.abspath, sys.argv[1:3]); here = os.path.dirname(os.path.abspath(__file__)); work = tempfile.mkdtemp()
def build(zepto, src, out):
    subprocess.run([zepto, 'build', f'{here}/{src}', '-o', f'{work}/{out}'], check=True); return f'{work}/{out}'
old, new, v2old, v2new = build(zepto_old, 'v1.zepto', 'old1'), build(zepto_new, 'v1.zepto', 'new1'), build(zepto_old, 'v2.zepto', 'old2'), build(zepto_new, 'v2.zepto', 'new2')
other = os.path.abspath(sys.argv[3]) if len(sys.argv) > 3 else None
rnd = random.Random(7)
with socket.socket() as k: k.bind(('127.0.0.1', 0)); port = k.getsockname()[1]
class Svc:
    def __init__(s, prog, d):
        s.log = open(d + '.log', 'a+'); s.p = subprocess.Popen([prog, str(port), d], stdout=s.log, stderr=s.log)
        for _ in range(200):
            if socket.socket().connect_ex(('127.0.0.1', port)) == 0: return
            if s.p.poll() is not None: break
            time.sleep(0.05)
        s.log.seek(0); raise SystemExit(f'{prog} did not start: {s.log.read()[-600:]}')
    def req(s, m, path, body=None):
        c = http.client.HTTPConnection('127.0.0.1', port, timeout=60); c.request(m, path, None if body is None else json.dumps(body), {'Content-Type': 'application/json'})
        r = c.getresponse(); return r.status, r.read()
    def state(s): return s.req('GET', '/users'), s.req('GET', '/tasks')
    def stop(s, kill=False): (s.p.kill if kill else s.p.terminate)(); s.p.wait(20)
words = ['tea', 'Ünïcode', '日本語', 'emoji 🎉', 'quote " \\ /', '<b>&amp;</b>', 'tab\tnl\n', '\u2028', 'x' * 60]
def change(s, n, tag):
    st = {}
    for k in range(n):
        r = rnd.random()
        if r < 0.75: a = s.req('POST', '/tasks', {'user_id': rnd.randint(1, 5), 'title': (rnd.choice(words) + f' {tag}{k}')[:80], 'kind': rnd.choice(['Bug', {'Feature': [rnd.randint(-9, 2**53 - 1)]}, {'Pair': [k, rnd.choice(words)]}]), 'hours': rnd.choice([0.1, 1e300, 5e-324, -0.0, 2.5, 123456789.125, 1 / 3]), 'tags': rnd.sample(words, rnd.randint(0, 4)), 'extra': {rnd.choice(words): rnd.randint(-5, 5) for _ in range(3)}, 'due': rnd.choice([None, '2026-12-22', ''])})
        elif r < 0.9: a = s.req('PATCH', f'/tasks/{rnd.randint(1, 60)}?hours={rnd.random()}')
        else: a = s.req('DELETE', f'/tasks/{rnd.randint(1, 60)}')
        st[a[0]] = st.get(a[0], 0) + 1
    return st
bad = 0
def same(a, b, what):
    global bad; ok = a == b; bad += not ok; print(('same  ' if ok else 'DIFFERENT  ') + what, '' if ok else (a[1][1][:200], b[1][1][:200]))
d = work + '/data'
s = Svc(old, d)
for k in range(5): assert s.req('POST', '/users', {'name': f'u{k} {words[k]}', 'password': 'password1', 'home': rnd.choice([None, {'city': 'Tbilisi'}])})[0] == 201
print('the older one writes', change(s, 60, 'a')); st = s.state(); s.stop()
for name, prog in (('this Zepto', new), ('the older one', old), ('the other processor', other), ('the older one again', old), ('this Zepto again', new)):
    if prog is None: continue
    before = open(d + '/tables.jsonl', 'rb').read(); s = Svc(prog, d); same(s.state(), st, f'{name} reads what the one before wrote ({len(before)} bytes)')
    l = s.req('POST', '/login', {'name': f'u1 {words[1]}', 'password': 'password1'}); bad += l[0] != 200; print('  login with the old hash:', l[0])
    print('  writes', change(s, 40, str(len(before)))); st = s.state()
    if prog != other: s.stop(kill=True)  # a crash, not an orderly stop
    else: s.stop()
s = Svc(old, d); same(s.state(), st, 'the older one after a kill of this Zepto'); 
for z, n in ((zepto_old, 'older'), (zepto_new, 'new')):  # a copy of a running service, by both, opened by both
    b = d + '-b' + n; r = subprocess.run([z, 'backup', d, b], capture_output=True, text=True); print('backup by', n, r.returncode, r.stdout.strip()[:80], r.stderr[:200])
s.stop()
for n, prog in (('older', new), ('new', old)): s = Svc(prog, d + '-b' + n); same(s.state(), st, f'the copy made by {n} opened by the other'); s.stop()
# changed tables: each version changes a copy of the folder, the results must be the same; the old program then refuses
res = {}
for n, prog in (('older', v2old), ('new', v2new)):
    e = d + '-v2' + n; shutil.copytree(d, e); s = Svc(prog, e); res[n] = s.state(); s.stop(); print('  kept:', sorted(x.split('-')[0] for x in os.listdir(e)))
same(res['older'], res['new'], 'version 2 with a rename, a new column and a migrate')
s = Svc(v2new, d + '-v2older'); same(s.state(), res['older'], 'this Zepto opens the tables that the older one changed'); s.stop()
s = Svc(v2old, d + '-v2new'); same(s.state(), res['new'], 'the older one opens the tables that this Zepto changed'); s.stop()
r = [subprocess.run([p, str(port), d + '-v2new'], capture_output=True, text=True, timeout=20) for p in (old, new)]
print('the program before the change refuses, both with the same words:', r[0].returncode, r[1].returncode, r[0].stderr == r[1].stderr); bad += r[0].stderr != r[1].stderr or r[1].returncode == 0
print('UPGRADE', 'FAILED' if bad else 'OK')
if not bad: shutil.rmtree(work)
sys.exit(bad > 0)
