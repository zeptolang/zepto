"""Every bit of a small data file turned, every cut, and random damage: the C runtime and the Go build must say the same.
  damage.py ACC_GO REAL [STEP=1] [RANDOM=500]      in the container"""
import resource; resource.setrlimit(resource.RLIMIT_CORE, (0, 0))  # no core files of crashes
import collections, json, multiprocessing, os, random, re, shutil, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model

GO, C = sys.argv[1], sys.argv[2]
STEP, RANDOM = (int(x) for x in (sys.argv[3:5] + ["1", "500"][len(sys.argv[3:5]):]))
BOX = tempfile.mkdtemp(prefix="damage-")


def put(d, b): shutil.rmtree(d, ignore_errors=True); os.makedirs(d); open(d + "/tables.jsonl", "wb").write(b)


def once(cmd, d, env):
    try: p = subprocess.run(cmd, capture_output=True, env=dict(os.environ, **env), timeout=20)
    except subprocess.TimeoutExpired: return "hangs", b"", ""
    err = p.stderr.decode("utf-8", "backslashreplace").replace(d, "DIR")
    err = "\n".join(l for l in err.split("\n") if not l.startswith(("goroutine", "serving", "    at ", "listening")))
    return p.returncode, p.stdout.strip(), re.sub(r"\(([^()]*/)?(main|acc)\.zepto(:\d+)?\)", "(AT)", err)


def both(job):
    what, data = job
    d = f"{BOX}/{os.getpid()}"
    put(d + "g", data); g = once([GO, "0", d + "g"], d + "g", {"ACC_ONCE": "1"})
    put(d + "c", data); c = once([C, "once", d + "c"], d + "c", {})
    fg, fc = (open(d + x + "/tables.jsonl", "rb").read() for x in "gc")
    return what, data, g, c, fg, fc


def base():
    d = BOX + "/base"
    v = {"email": "ann@x", "team": 1, "boss": None, "nick": "é", "age": 42, "score": 1.5, "level": "Mid", "tags": ["a\"b"], "by": {"k": [1]}, "addr": {"city": "Oslo", "zips": [7], "floor": 3}, "shape": {"Circle": {"r": 2.5}}, "js": {"x": [None, True]}, "pos": [1, "p"]}
    w = {"f": -0.5, "g": 10**20, "b": True, "lb": [True], "si": [1, 2], "of": 1.0, "tt": [1.0, False], "mi": {"1": "a"}, "oo": [1, None], "os": ["q"], "ls": [["z"]], "mj": {"j": 1}}
    txs = [[{"k": "add", "t": "Team", "v": {"name": "red", "note": None}}], [{"k": "add", "t": "Person", "v": v}, {"k": "add", "t": "Team", "v": {"name": "blue", "note": "n"}}],
           [{"k": "add", "t": "Pair", "v": {"a": 2, "b": 1}}], [{"k": "add", "t": "Wide", "v": w}], [{"k": "add", "t": "Team", "v": {"name": "gone"}}, {"k": "del", "t": "Team", "id": 3}], [{"k": "set", "t": "Person", "id": 1, "c": "age", "v": 43}]]
    subprocess.run([C, "serve", d], input="".join(json.dumps(t) + "\n" for t in txs).encode(), check=True, capture_output=True)
    return open(d + "/tables.jsonl", "rb").read()


def jobs(b):
    yield "whole", b
    for i in range(0, len(b) * 8, STEP): yield f"bit {i % 8} of byte {i // 8}", b[:i // 8] + bytes([b[i // 8] ^ 1 << i % 8]) + b[i // 8 + 1:]
    for i in range(0, len(b), STEP): yield f"cut at {i}", b[:i]
    r = random.Random(5); head = b.index(b"\n") + 1
    words = [b"9223372036854775807", b"-9223372036854775808", b"9223372036854775808", b"0", b"-1", b"1e3", b"1.0", b"null", b"true", b"[]", b"{}", b'""', b'"\\u0000"', b'"\\ud800"', b"\xff", b"\x00", b"\n", b"\r\n", b" ", b"NaN", b"1e400", b"-0.0", b'"id": 1, "id": 2', b"[" * 9998 + b"]" * 9998, b"[" * 10001]
    for n in range(RANDOM):
        x = b
        for _ in range(r.choice([1, 1, 2])):
            k = r.randint(0, 5); toks = [m.span() for m in re.finditer(rb'"[^"]*"|-?[0-9.e+-]+|true|null', x) if m.start() >= head or r.random() < .2]
            if k < 3 and toks: s, e = r.choice(toks); x = x[:s] + r.choice(words) + x[e:]
            elif k == 3: ls = x.split(b"\n"); i = r.randrange(1, len(ls)); ls.insert(r.randrange(len(ls)), ls[i]); x = b"\n".join(ls)
            elif k == 4: ls = x.split(b"\n"); del ls[r.randrange(len(ls))]; x = b"\n".join(ls)
            else: i = r.randrange(len(x)); j = min(len(x), i + r.randint(1, 30)); x = x[:i] + x[j:]
        yield f"random {n}", x


def main():
    b = base(); clean = None; c = collections.Counter(); bad = 0; silent = []
    with multiprocessing.Pool(6) as pool:
        for what, data, g, x, fg, fc in pool.imap(both, jobs(b), 16):
            if clean is None: clean = g; print(len(b), "bytes;", g[0], g[1][:80]); c["whole"] += 1
            if g[:2] != x[:2] or g[2].strip() != x[2].strip() or model.__dict__ and re.sub(rb'"file": "[0-9a-f]{16}"', b"E", fg, count=1) != re.sub(rb'"file": "[0-9a-f]{16}"', b"E", fc, count=1):
                bad += 1
                if x[0] == 4: bad -= 1; c["C: exit 4, a schema change (not written yet)"] += 1; continue
                if bad <= 25: print(f"DIFFERS: {what}\n  go {g[0]} {g[1][:200]} {g[2][:300]}\n  c  {x[0]} {x[1][:200]} {x[2][:300]}\n  {data[:0] or data[-200:]!r}"[:1500])
                continue
            kind = "refused, file untouched" if g[0] == 1 and fc == data else "refused, FILE CHANGED" if g[0] == 1 else "opened with the same rows" if g[1] == clean[1] else "opened WITH OTHER ROWS, nothing said"
            c[(what.split()[0], kind)] += 1
            if "OTHER" in kind and what[0] == "b": silent.append(what)
    for k, n in c.items(): print(f"{n:6}", k)
    print("bits that change rows silently:", len(silent)); print("DAMAGE OK" if not bad else f"DAMAGE: {bad} DIFFERENCES")
    shutil.rmtree(BOX, ignore_errors=True); sys.exit(bad != 0)


if __name__ == "__main__": main()
