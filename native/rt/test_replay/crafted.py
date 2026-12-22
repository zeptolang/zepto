#!/usr/bin/env python3
"""Recordings made by someone who has the key: decrypted, their events changed (numbers, kinds, lengths, order, runs), and encrypted
again with right checksums. The player must not crash or hang: it plays, says what differs, or refuses.

  python3 native/rt/test_replay/crafted.py --zc build/zc-mac [--n 400] [--seed 1] [--rt FILE]"""
import argparse, concurrent.futures as futures, http.client, json, os, random, shutil, signal, socket, struct, subprocess, sys, tempfile, time
ap = argparse.ArgumentParser(); ap.add_argument("--zc", required=True); ap.add_argument("--n", type=int, default=400); ap.add_argument("--seed", type=int, default=1); ap.add_argument("--rt"); A = ap.parse_args()
here = os.path.dirname(os.path.abspath(__file__)); w = tempfile.mkdtemp(prefix="replay-crafted-"); M = (1 << 64) - 1
SRC = '''table Row { text: str, n: int }
let seen = 0
route POST "/add" (text: str) -> int {
    seen += 1
    append_file("log.txt", text)
    return Row.add(text=f"{text} {random_token(5)} {now_ms()} {env("HOME") ?? ""}", n=seen).id
}
route POST "/user" (password: str) -> str { return hash_password(password) }
route GET "/live" () -> Events {
    for i in range(3) {
        send(str(i))
        sleep(0.01)
    }
}
every 0.05 { Row.add(text="tick", n=now()) }
route GET "/rows" () -> int { return len(Row) }
fn main() {
    print(call("GET", "/rows").body)
    serve(port=int(args()[0]), data=args()[1])
}
'''
os.makedirs(w + "/src"); open(w + "/src/main.zepto", "w").write(SRC); app = w + "/app"
subprocess.run([A.zc, "build", w + "/src", "-o", app, "--rt", A.rt or os.path.join(here, "../rt_arm64.elf")], check=True)
with socket.socket() as s: s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]
p = subprocess.Popen([app, str(port), w + "/data"], env={"ZEPTO_RECORD": w + "/rec", "HOME": "/x"}, cwd=w, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
def ask(m, path):
    c = http.client.HTTPConnection("127.0.0.1", port, timeout=20); c.request(m, path); r = c.getresponse(); return r.status, r.read()
for _ in range(300):
    try: ask("GET", "/rows"); break
    except OSError: time.sleep(0.02)
with futures.ThreadPoolExecutor(6) as ex: list(ex.map(lambda i: ask(*[("POST", f"/add?text=a{i}"), ("POST", f"/user?password=pw-{i}-secret"), ("GET", "/live"), ("GET", "/rows")][i % 4]), range(48)))
p.send_signal(signal.SIGTERM); p.wait(20)

raw = open(w + "/rec/000001.zrec", "rb").read(); key = struct.unpack("<8I", bytes.fromhex(open(w + "/rec.key").read().strip())); nonce = struct.unpack("<3I", raw[8:20])
def block(k):  # RFC 8439
    s = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, *key, k, *nonce]; v = s[:]
    def q(a, b, c, d):
        for x, y, z, r in (a, b, d, 16), (c, d, b, 12), (a, b, d, 8), (c, d, b, 7): v[x] = (v[x] + v[y]) & 0xffffffff; t = v[z] ^ v[x]; v[z] = (t << r | t >> (32 - r)) & 0xffffffff
    for _ in range(10): q(0, 4, 8, 12); q(1, 5, 9, 13); q(2, 6, 10, 14); q(3, 7, 11, 15); q(0, 5, 10, 15); q(1, 6, 11, 12); q(2, 7, 8, 13); q(3, 4, 9, 14)
    return struct.pack("<16I", *((a + b) & 0xffffffff for a, b in zip(v, s)))
ks = b"".join(block(k) for k in range(len(raw) // 64 + 200)); word = lambda b, i: int.from_bytes(b[i:i + 8], "little")
def mix(h, v): h = (h ^ v) * 0x9E3779B97F4A7C15 & M; return h ^ h >> 32
events, at = [], 32
while at + 8 <= len(raw) and word(raw, at):
    n = (word(raw, at) ^ word(ks, at)) & 0xffffffff; events.append(bytes(a ^ b for a, b in zip(raw[at + 8:at + 8 + n], ks[at + 8:]))); at += 8 + (n + 7 & ~7)
assert len(events) > 150 and events[0][0] == 1, (len(events), events[:1])
def pack(evs):
    out = bytearray(raw[:32])
    for e in evs:
        at = len(out)
        if at + len(e) + 16 > len(ks): break
        enc = bytes(a ^ b for a, b in zip(e, ks[at + 8:])); enc += bytes(-len(enc) % 8); h = 0xA4093822299F31D0 ^ (at + 8)
        for i in range(0, len(enc), 8): h = mix(h, word(enc, i))
        h = mix(h, len(e)); out += ((len(e) | ((h ^ h >> 29) & 0xffffffff) << 32) ^ word(ks, at)).to_bytes(8, "little") + enc
    return bytes(out)
def varint(v):
    out = b""
    while True:
        out += bytes([v & 127 | (128 if v > 127 else 0)]); v >>= 7
        if not v: return out
NUMS = [0, 1, 2, 3, 127, 1 << 20, 1 << 31, 1 << 32, 1 << 60, 1 << 62, (1 << 63) - 1, 1 << 63, M - 1, M]
def change(r):
    evs = events[:]
    for _ in range(r.choice([1, 1, 1, 2, 5])):
        i = r.randrange(len(evs)) if r.random() < .7 else r.randrange(min(12, len(evs))); e = evs[i]; how = r.randrange(8)
        if how == 0 and len(e) > 1:  # another number at some place
            k = r.randrange(1, min(len(e), 24)); j = k
            while j < len(e) - 1 and e[j] & 128: j += 1
            evs[i] = e[:k] + varint(r.choice(NUMS)) + e[j + 1:]
        elif how == 1: evs[i] = bytes([r.choice([*range(1, 28), *range(32, 46)])]) + e[1:]
        elif how == 2: evs[i] = e[:r.randrange(1, len(e) + 1)]
        elif how == 3: evs[i:i] = [evs[r.randrange(len(evs))]]
        elif how == 4: del evs[i]
        elif how == 5: evs[i] = bytes([e[0]]) + bytes(r.randrange(256) for _ in range(r.randrange(20)))
        elif how == 6: evs[i:i] = [bytes([r.choice([21, 22, 23, 24, 25, 35, 42])]) + varint(r.choice([0, 1, 2, 5, 9, *NUMS])) + varint(r.choice(NUMS)) + varint(r.choice(NUMS))]
        else: j = r.randrange(len(evs)); evs[i], evs[j] = evs[j], evs[i]
        if not evs: evs = events[:1]
    return evs
def one(k):
    r = random.Random(A.seed * 1000003 + k); d = f"{w}/{k}"; os.makedirs(d + "/r"); shutil.copy(w + "/rec.key", d + "/r.key")
    if os.path.exists(w + "/rec/000001.tables"): shutil.copy(w + "/rec/000001.tables", d + "/r/000001.tables")
    evs = events if k == 0 else change(r); open(d + "/r/000001.zrec", "wb").write(pack(evs))
    env = {"ZEPTO_REPLAY": d + "/r/000001.zrec", "ZEPTO_REPLAY_DATA": d + "/p", "ZEPTO_REPLAY_OUT": d + "/out", "ZEPTO_REPLAY_MODE": ["strict", "loose", "check"][k % 3], "ZEPTO_REPLAY_SHOW": "all", "ZEPTO_MEMORY": "128M"}
    try: q = subprocess.run([app], env=env, capture_output=True, timeout=20); code, said = q.returncode, q.stderr.decode("utf-8", "replace")
    except subprocess.TimeoutExpired: code, said = "hangs", ""
    if code in (0, 1, 3, 4): shutil.rmtree(d)
    return k, code, said[-300:]
with futures.ThreadPoolExecutor(6) as ex: got = list(ex.map(one, range(A.n)))
bad = [g for g in got if g[1] not in (0, 1, 3, 4)] + ([got[0]] if got[0][1] else [])
for k, code, said in bad[:12]: print(f"FAILED: number {k}: exit {code} {said}")
print({c: sum(g[1] == c for g in got) for c in sorted({g[1] for g in got}, key=str)}, len(events), "events")
if not bad: shutil.rmtree(w)
else: print("kept in", w)
print("CRAFTED FAILED" if bad else "CRAFTED OK"); sys.exit(bool(bad))
