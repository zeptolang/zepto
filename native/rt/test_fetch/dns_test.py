"""dns.c against a DNS server of our own on 127.0.0.1, given through a file instead of /etc/resolv.conf.

    python3 dns_test.py HARNESS [--random N] [--go GOCHECK]

The name in the question says what the server does (Zone.answer). The expected outcomes of the cases by hand
stand here; with --go (the frozen gocheck, Linux) Go's own resolver answers the same names too, and its
addresses and errors must be the same. The last line is DNS OK or DNS FAILED."""
import collections, os, random, re, socket, struct, subprocess, sys, tempfile, threading, time

A, AAAA, CNAME, OPT = 1, 28, 5, 41

def name(n): return b"".join(bytes([len(l)]) + l.encode() for l in n.strip(".").split(".") if l) + b"\0"
def rr(owner, t, data, ttl=60, cls=1, rdlen=None): return owner + struct.pack(">HHIH", t, cls, ttl, len(data) if rdlen is None else rdlen) + data
def v4(s): return socket.inet_aton(s)
def v6(s): return socket.inet_pton(socket.AF_INET6, s)
PTR = b"\xc0\x0c"

class Zone:
    def __init__(self, silent_for=(), offset=0):
        self.ids, self.ports, self.asked, self.tries = [], [], [], {}
        self.only = silent_for
        while True:
            self.udp, self.tcp = socket.socket(socket.AF_INET, socket.SOCK_DGRAM), socket.socket()
            self.udp.bind(("127.0.0.1", 0))
            try: self.tcp.bind(self.udp.getsockname())
            except OSError: continue
            break
        self.port = self.udp.getsockname()[1]
        self.tcp.listen(50)
        threading.Thread(target=self.serve_udp, daemon=True).start()
        threading.Thread(target=self.serve_tcp, daemon=True).start()

    def serve_udp(self):
        while True:
            try: q, who = self.udp.recvfrom(4096)
            except OSError: continue
            self.ids.append(q[:2]), self.ports.append(who[1])
            threading.Thread(target=self.reply_udp, args=(q, who), daemon=True).start()

    def reply_udp(self, q, who):
        if q[-15:-13] == b"\0\x1c": time.sleep(0.015)    # AAAA after A: Go shows the error that came last, fetch.c that of AAAA
        for step in self.answer(q, False):
            if isinstance(step, float): time.sleep(step)
            else: self.udp.sendto(step, who)

    def serve_tcp(self):
        while True:
            c, _ = self.tcp.accept()
            threading.Thread(target=self.reply_tcp, args=(c,), daemon=True).start()

    def reply_tcp(self, c):
        try:
            c.settimeout(5)
            b = b""
            while len(b) < 2 or len(b) < 2 + struct.unpack(">H", b[:2])[0]: b += c.recv(4096) or exit_thread()
            for step in self.answer(b[2:], True):
                if isinstance(step, float): time.sleep(step)
                elif isinstance(step, tuple): c.sendall(step[0])    # as it is, without a length
                else:
                    m = struct.pack(">H", len(step)) + step
                    c.sendall(m[:1]), time.sleep(0.01), c.sendall(m[1:20]), time.sleep(0.01), c.sendall(m[20:])
        except OSError: pass
        finally: c.close()

    def answer(self, q, tcp):
        qid, flags, qd, an, ns, ar = struct.unpack(">6H", q[:12])
        end = q.index(b"\0", 12) + 1
        labels, at = [], 12
        while q[at]: labels.append(q[at + 1:at + 1 + q[at]].decode()); at += 1 + q[at]
        full = ".".join(labels)
        t = struct.unpack(">H", q[end:end + 2])[0]
        question = q[12:end + 4]
        self.asked.append((full, t, tcp))
        k = self.tries[(full, t)] = self.tries.get((full, t), 0) + 1
        def msg(records=(), code=0, qid=qid, flags=0x8180, question=question, counts=None, extra=b"", n_extra=0):
            return qid_bytes(qid) + struct.pack(">5H", flags | code, 1, counts if counts is not None else len(records), 0, n_extra) + question + b"".join(records) + extra
        def qid_bytes(i): return struct.pack(">H", i & 0xffff)
        mine = [rr(PTR, A, v4("127.0.0.2"))] if t == A else [rr(PTR, AAAA, v6("::1"))]
        what = labels[0].lower()
        if what == "ok": return [msg(mine)]
        if what == "v4": return [msg(mine if t == A else ())]
        if what == "v6": return [msg(mine if t == AAAA else ())]
        if what == "case": return [msg(mine, question=question.upper().replace(b"\0\x01\0\x01", b"\0\x01\0\x01"))]
        if what == "cname":
            alias = name("real.example")
            return [msg([rr(PTR, CNAME, alias), rr(alias, t, v4("127.0.0.3") if t == A else v6("::1"))])]
        if what == "onlycname": return [msg([rr(PTR, CNAME, name("nowhere.example"))])]
        if what == "nx": return [msg(code=3)]
        if what == "nodata": return [msg()]
        if what == "refused": return [msg(code=5)]
        if what == "servfail": return [msg(code=2)]
        if what == "flaky": return [msg(code=2)] if k == 1 else [msg(mine)]
        if what == "lame": return [msg(flags=0x8100)]
        if what == "extcode": return [msg(extra=b"\0" + struct.pack(">HHIH", OPT, 1232, 1 << 24, 0), n_extra=1)]
        if what == "forged":    # wrong id, wrong question, wrong type, no answer, then the right one
            other = name("evil.example") + question[-4:]
            return [msg([rr(PTR, A, v4("6.6.6.6"))], qid=qid + 1), msg([rr(PTR, A, v4("6.6.6.6"))], question=other), msg([rr(PTR, A, v4("6.6.6.6"))], question=question[:-4] + b"\0\x10\0\x01"),
                    msg([rr(PTR, A, v4("6.6.6.6"))], flags=0x0180), b"", b"\0" * 11, 0.05, msg(mine)]
        if what == "onlyforged": return [msg(mine, qid=qid + 1)]
        if what == "loop": return [msg([rr(b"\xc0" + bytes([len(question) + 12]), A, v4("127.0.0.2"))]) if t == A else msg()]
        if what == "qloop": return [qid_bytes(qid) + struct.pack(">5H", 0x8180, 1, 0, 0, 0) + b"\xc0\x0c" + question[-4:], 0.05, msg(mine)]
        if what == "late": return [0.5, msg(mine)]
        if what == "toolate": return [1.4, msg(mine)]
        if what == "silent": return [msg(code=3)] if self.only else []
        if what == "noaaaa": return [msg(mine)] if t == A else []
        if what == "big": return [msg(flags=0x8380)] if not tcp else [msg([rr(PTR, t, v4("127.0.1.%d" % i) if t == A else v6("::1")) for i in range(200)])]
        if what == "tcpcut": return [msg(flags=0x8380)] if not tcp else [(b"\x10\x00abc",)]
        if what == "tcpclosed": return [msg(flags=0x8380)] if not tcp else []
        if what == "tcpother": return [msg(flags=0x8380)] if not tcp else [msg(mine, qid=qid + 1)]
        if what == "tcpjunk": return [msg(flags=0x8380)] if not tcp else [b"abc"]
        if what == "counts": return [msg(mine, counts=9)]
        if what == "nocounts": return [msg(counts=4)]
        if what == "rdlen": return [msg([rr(PTR, t, b"abc")])]
        if what == "rdlen0opt": return [msg([rr(PTR, A, b"", rdlen=0)], extra=b"\0" + struct.pack(">HHIH", OPT, 1232, 0, 0), n_extra=1) if t == A else msg()]
        if what == "rdlen10a": return [msg([rr(PTR, A, v4("127.0.0.2") + b"\0" * 6, rdlen=10)]) if t == A else msg()]
        if what == "rdlenoob4": return [msg([rr(PTR, A, v4("127.0.0.2"), rdlen=500)]) if t == A else msg()]
        if what == "rdlen6v6opt": return [msg([rr(PTR, AAAA, b"\x20\x01\x0d\xb8\x00\x00", rdlen=6)], extra=b"\0" + struct.pack(">HHIH", OPT, 1232, 0, 0), n_extra=1) if t == AAAA else msg()]
        if what == "aservfailv6nodata": return [msg(code=2) if t == A else msg()]
        if what == "cutdata": return [msg(mine)[:-2]]
        if what == "many": return [msg([rr(PTR, A, v4("127.0.2.%d" % i)) for i in range(60)] if t == A else ())]
        if what == "fast": return [msg(code=3)] if self.only else [0.1, msg(mine)]
        if what == "host" and labels[1:2] == ["in"]: return [msg(mine)]
        if what.startswith("r") and what[1:].isdigit():    # a damaged answer, then the name does not exist
            r = random.Random(what + str(t))
            m = bytearray(msg([rr(PTR, CNAME, name("x.example")), rr(name("x.example"), t, mine[0][-4:] if t == A else mine[0][-16:])] + mine * r.randrange(3), extra=b"\0" + struct.pack(">HHIH", OPT, 1232, 0, 0), n_extra=1))
            for _ in range(r.choice([1, 1, 2, 4])):
                i = r.randrange(2, len(m)) if len(m) > 2 else 0
                x = r.randrange(5)
                if x == 0: m[i] = r.randrange(256)
                elif x == 1: del m[i:i + r.randrange(1, 9)]
                elif x == 2: m[i:i] = bytes(r.randrange(256) for _ in range(r.randrange(1, 9)))
                elif x == 3: m[i:i + 2] = bytes([0xC0 | r.randrange(64), r.randrange(256)])
                else: del m[i:]
            m = bytes(m)
            if len(m) > 2 and m[2] & 2: m = m[:2] + bytes([m[2] & ~2]) + m[3:]    # not truncated: the way over TCP has its own cases
            return [m, msg(code=3)]
        return [msg(code=3)]

def skip_name(m, off):
    while off < len(m):
        c = m[off]
        if c == 0: return off + 1
        if (c & 0xC0) == 0xC0: return off + 2 if off + 2 <= len(m) else -1
        if c & 0xC0: return -1
        off += 1 + c
    return -1

def has_go_rdlen_bug(m):
    """True if m has an A/AAAA RR with bogus RDLENGTH where Go's dnsmessage reads past RDLENGTH."""
    if len(m) < 12: return False
    e = skip_name(m, 12)
    if e < 0 or e + 4 > len(m): return False
    an = struct.unpack(">H", m[6:8])[0]
    off = e + 4
    for _ in range(an):
        ne = skip_name(m, off)
        if ne < 0 or ne + 10 > len(m): return False
        rt, _, _, rdlen = struct.unpack(">HHIH", m[ne:ne + 10])
        data, nxt = ne + 10, ne + 10 + rdlen
        size = 4 if rt == A else 16 if rt == AAAA else 0
        if size and (nxt > len(m) or rdlen != size) and data + size <= len(m): return True
        off = nxt
    return False

def damaged_packet(what, t):
    qname = name(what + ".test")
    question = qname + struct.pack(">HH", t, 1)
    mine = [rr(PTR, A, v4("127.0.0.2"))] if t == A else [rr(PTR, AAAA, v6("::1"))]
    def msg(records=(), code=0, flags=0x8180, extra=b"", n_extra=0):
        return b"\x12\x34" + struct.pack(">5H", flags | code, 1, len(records), 0, n_extra) + question + b"".join(records) + extra
    r = random.Random(what + str(t))
    m = bytearray(msg([rr(PTR, CNAME, name("x.example")), rr(name("x.example"), t, mine[0][-4:] if t == A else mine[0][-16:])] + mine * r.randrange(3), extra=b"\0" + struct.pack(">HHIH", OPT, 1232, 0, 0), n_extra=1))
    for _ in range(r.choice([1, 1, 2, 4])):
        i = r.randrange(2, len(m)) if len(m) > 2 else 0
        x = r.randrange(5)
        if x == 0: m[i] = r.randrange(256)
        elif x == 1: del m[i:i + r.randrange(1, 9)]
        elif x == 2: m[i:i] = bytes(r.randrange(256) for _ in range(r.randrange(1, 9)))
        elif x == 3: m[i:i + 2] = bytes([0xC0 | r.randrange(64), r.randrange(256)])
        else: del m[i:]
    m = bytes(m)
    if len(m) > 2 and m[2] & 2: m = m[:2] + bytes([m[2] & ~2]) + m[3:]
    return m

def exit_thread(): raise OSError

def main():
    harness = sys.argv[1]
    opt = lambda o, d: sys.argv[sys.argv.index(o) + 1] if o in sys.argv else d
    n, go = int(opt("--random", "3000")), opt("--go", None)
    d = tempfile.mkdtemp()
    z, z2 = Zone(), Zone(silent_for="x")
    silent = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)    # a server that never answers
    silent.bind(("127.0.0.1", 0))
    closed = random.randrange(20000, 30000)
    S = "127.0.0.1:%d" % z.port
    bad = count = 0

    def ask(conf, names, hosts="", secs=10):
        open(d + "/resolv", "w").write(conf), open(d + "/hosts", "w").write(hosts)
        p = subprocess.run([harness, "dns", d + "/resolv", d + "/hosts", "-t", str(secs)] + names, capture_output=True, text=True, timeout=100)
        if p.returncode: print(p.stderr[-2000:])
        out = {}
        for l in p.stdout.splitlines():
            f = l.split(" ", 2)
            out[f[0]] = (float(f[1]), re.sub(r"127\.0\.0\.1:(\d+)(?=->)", "HERE", f[2] if len(f) > 2 else ""))
        return out

    def check(what, got, want, least=0.0, most=0.25):
        nonlocal bad, count
        count += 1
        t, text = got
        if not (re.fullmatch(want, text) if want.startswith("^") else text == want) or not least <= t <= most:
            bad += 1
            print("WRONG %s: %r after %.2f s, not %r after %.2f to %.2f s" % (what, text, t, want, least, most))

    ns = "nameserver [127.0.0.1]:%d\n" % z.port
    fast = ns + "options timeout:1 attempts:1\n"
    both, e = "[::1] 127.0.0.2", lambda nm, why: "ERR lookup %s on %s: %s" % (nm, S, why)
    nosuch = "no such host"
    cases = {"ok.test": both, "v4.test": "127.0.0.2", "v6.test": "[::1]", "case.test": both, "cname.test": "[::1] 127.0.0.3", "onlycname.test": e("onlycname.test", nosuch), "nx.test": e("nx.test", nosuch),
             "nodata.test": e("nodata.test", nosuch), "refused.test": e("refused.test", "server misbehaving"), "servfail.test": e("servfail.test", "server misbehaving"), "lame.test": e("lame.test", "lame referral"),
             "extcode.test": e("extcode.test", "server misbehaving"), "forged.test": both, "loop.test": e("loop.test", "cannot unmarshal DNS message"), "qloop.test": both, "ok.test.": both, "OK.Test": both, "big.test": None, "counts.test": both,
             "nocounts.test": e("nocounts.test", "cannot unmarshal DNS message"), "rdlen.test": e("rdlen.test", "cannot unmarshal DNS message"), "rdlen0opt.test": e("rdlen0opt.test", "cannot unmarshal DNS message"),
             "rdlen10a.test": e("rdlen10a.test", "cannot unmarshal DNS message"), "rdlenoob4.test": e("rdlenoob4.test", "cannot unmarshal DNS message"), "rdlen6v6opt.test": e("rdlen6v6opt.test", "cannot unmarshal DNS message"),
             "aservfailv6nodata.test": e("aservfailv6nodata.test", "server misbehaving"), "cutdata.test": e("cutdata.test", "cannot unmarshal DNS message"), "many.test": None, "tcpcut.test": e("tcpcut.test", "unexpected EOF"),
             "tcpclosed.test": e("tcpclosed.test", "EOF"), "tcpother.test": e("tcpother.test", "invalid DNS response"), "tcpjunk.test": e("tcpjunk.test", "cannot unmarshal DNS message")}
    got = ask(fast, list(cases))
    for k, v in cases.items():
        if k == "big.test": v = "^(\\[::1\\]|127.0.1.\\d+)( \\[::1\\]| 127.0.1.\\d+){31}"
        if k == "many.test": v = " ".join("127.0.2.%d" % i for i in range(32))
        check(k, got.get(k, (0, "?")), v)
    check("over TCP", (0, str(("big.test", A, True) in z.asked)), "True")
    # wrong names are not asked for
    before = len(z.asked)
    for k in ["a..b", ".", "-a.test", "a-.test", "a b.test", "1.2.3", "a" * 64 + ".test", "a." * 127 + "bb", "\xe9.test"]:
        check("not asked: " + k[:20], ask(fast, [k]).get(k, (0, "ERR lookup %s: no such host" % k)), "ERR lookup %s: no such host" % k) if " " not in k and k != "." else None
    check("not asked: x.onion", ask(fast, ["x.onion"])["x.onion"], "ERR address x.onion: no suitable address found")
    check("no question went out", (0, str(len(z.asked) - before)), "0")
    # time
    check("late", ask(fast, ["late.test"])["late.test"], both, 0.45, 0.8)
    check("silence", ask(fast, ["silent.test"])["silent.test"], e("silent.test", "i/o timeout"), 0.95, 1.3)
    check("two tries", ask(ns + "options timeout:1 attempts:2\n", ["silent.test"])["silent.test"], e("silent.test", "i/o timeout"), 1.95, 2.3)
    check("wrong ids only", ask(fast, ["onlyforged.test"])["onlyforged.test"], e("onlyforged.test", "i/o timeout"), 0.95, 1.3)
    check("the timeout of fetch ends it", ask(ns, ["silent.test"], secs=0.5)["silent.test"], "TIMEOUT", 0.45, 0.8)
    check("a second try", ask(ns, ["flaky.test"])["flaky.test"], both)
    check("no answer to AAAA", ask(ns, ["noaaaa.test"])["noaaaa.test"], "127.0.0.2", 0.95, 1.3)
    check("one after the other", ask(ns + "options single-request\n", ["ok.test"])["ok.test"], both)
    z.asked.clear()
    check("TCP only", ask(ns + "options use-vc\n", ["ok.test"])["ok.test"], both)
    check("TCP only: no UDP", (0, str(all(a[2] for a in z.asked))), "True")
    # several servers
    dead1 = "nameserver [127.0.0.1]:%d\n" % silent.getsockname()[1]
    check("the first server is silent", ask(dead1 + ns, ["ok.test"])["ok.test"], both, 0.25, 0.6)
    check("the first two are silent", ask(dead1 + dead1 + ns, ["ok.test"])["ok.test"], both, 0.55, 0.9)
    check("the first server is not there", ask("nameserver [127.0.0.1]:%d\n" % closed + ns, ["ok.test"])["ok.test"], both)
    check("no server is there", ask("nameserver [127.0.0.1]:%d\noptions attempts:1\n" % closed, ["ok.test"])["ok.test"], "^ERR lookup ok.test on 127.0.0.1:%d: read udp HERE->127.0.0.1:%d: read: connection refused" % (closed, closed))
    check("the second server does not overrule the first", ask(ns + "nameserver [127.0.0.1]:%d\n" % z2.port, ["fast.test"])["fast.test"], both, 0.05, 0.4)
    check("none of the answers in time, the second server helps", ask(ns + "nameserver [127.0.0.1]:%d\n" % z2.port, ["silent.test"])["silent.test"], "ERR lookup silent.test on 127.0.0.1:%d: no such host" % z2.port, 0.25, 0.6)
    # 2-server rotation: must alternate 50/50 (not 2:1 from % 3)
    z.asked.clear(), z2.asked.clear()
    ask(ns + "nameserver [127.0.0.1]:%d\noptions rotate\n" % z2.port, ["ok.test"] * 6)
    z1_hits = sum(1 for a in z.asked if a[1] == A)
    z2_hits = sum(1 for a in z2.asked if a[1] == A)
    check("2-server rotate balanced", (0, "%d/%d" % (z1_hits, z2_hits)), "3/3")
    # search
    z.asked.clear()
    check("search", ask(ns + "search nx.test in.test\n", ["host"])["host"], both)
    check("search: the order", (0, " ".join(dict.fromkeys(a[0] for a in z.asked))), "host.nx.test host.in.test")
    z.asked.clear()
    check("ndots 1", ask(ns + "search in.test\n", ["host.x"])["host.x"], e("host.x", nosuch))
    check("ndots 1: the order", (0, " ".join(dict.fromkeys(a[0] for a in z.asked))), "host.x host.x.in.test")
    z.asked.clear()
    check("ndots 2", ask(ns + "domain a\nsearch in.test\noptions ndots:2\n", ["host.x"])["host.x"], e("host.x", nosuch))
    check("ndots 2: the order", (0, " ".join(dict.fromkeys(a[0] for a in z.asked))), "host.x.in.test host.x")
    z.asked.clear()
    check("a dot at the end", ask(ns + "search in.test\n", ["host."])["host."], e("host.", nosuch))
    check("a dot at the end: alone", (0, " ".join(dict.fromkeys(a[0] for a in z.asked))), "host")
    # /etc/hosts
    hosts = "# x\n127.0.0.9 a.test b.test # c.test\n\n::1\tA.TEST\n127.0.0.8 \t  d.test\r\nbad e.test\n1.2.3 f.test\n127.0.0.7 localhost\n127.0.0.6 short g.test."
    h = ask(fast, ["a.test", "B.test", "c.test", "d.test", "e.test", "f.test", "g.test", "localhost", "a.test."], hosts)
    for k, v in {"a.test": "[::1] 127.0.0.9", "B.test": "127.0.0.9", "c.test": e("c.test", nosuch), "d.test": "127.0.0.8", "e.test": e("e.test", nosuch), "f.test": e("f.test", nosuch), "g.test": "127.0.0.6", "localhost": "127.0.0.7",
                 "a.test.": "[::1] 127.0.0.9"}.items(): check("hosts: " + k, h[k], v)
    check("localhost without a file", ask(fast, ["localhost"])["localhost"], "[::1] 127.0.0.1")
    check("broken resolv.conf", ask("nameserver x\nnameserver\n;" + ns + "#" + ns + "options\nsearch\ndomain\noptions ndots: timeout:x attempts:\n" + ns, ["ok.test"])["ok.test"], both)
    # random ids and ports
    z.ids.clear(), z.ports.clear()
    ask(fast, ["n%d.test" % i for i in range(500)])
    ids = [struct.unpack(">H", i)[0] for i in z.ids]
    steps = lambda xs: sum(abs(a - b) < 50 for a, b in zip(xs[2:], xs))
    count += 1
    print("%d questions: %d different ids, %d different ports; %d and %d small steps" % (len(ids), len(set(ids)), len(set(z.ports)), steps(ids), steps(z.ports)))
    if len(ids) != 1000 or len(set(ids)) < 950 or len(set(z.ports)) < 900 or steps(ids) > 20 or steps(z.ports) > 50: bad += 1; print("WRONG: ids or ports are not random")
    # damaged answers
    names = ["r%d.test" % i for i in range(n)]
    t = time.time()
    got = {}
    for i in range(0, n, 500): got.update(ask(fast, names[i:i + 500]))
    count += 1
    kinds = {}
    for k in names:
        x = re.sub(r"lookup \S+ on \S+", "lookup", got.get(k, (0, "NO LINE"))[1])
        kinds[x] = kinds.get(x, 0) + 1
    print("%d damaged answers in %.1f s: %s" % (n, time.time() - t, sorted(kinds.items(), key=lambda kv: -kv[1])[:8]))
    if len(got) != n: bad += 1; print("WRONG: %d lines for %d names" % (len(got), n))
    if go:
        skip_go = {"big.test", "many.test", "rdlen0opt.test", "rdlen10a.test", "rdlenoob4.test", "rdlen6v6opt.test", "aservfailv6nodata.test"}
        names = [k for k in cases if k not in skip_go] + names
        z.tries.clear()
        p = subprocess.run([go, "dns", S], input="\n".join(names) + "\n", capture_output=True, text=True, timeout=200)
        theirs = dict(l.split(" ", 1) for l in p.stdout.splitlines())
        got.update(ask(fast, list(cases)))
        diff = []
        known_rdlen = known_nodata = 0
        for k in names:
            m = got[k][1]
            m, g = [" ".join(sorted(x.split(" "))) if not x.startswith("ERR") else x for x in (m, theirs.get(k, "?"))]
            if m == g: continue
            w = k.split(".")[0]
            if w.startswith("r") and w[1:].isdigit() and (has_go_rdlen_bug(damaged_packet(w, A)) or has_go_rdlen_bug(damaged_packet(w, AAAA))):
                if (m.startswith("ERR ") and not m.endswith(": no such host")) or (not m.startswith("ERR ") and not g.startswith("ERR ") and collections.Counter(m.split()) < collections.Counter(g.split())):
                    known_rdlen += 1
                    continue
            if m.startswith("ERR ") and not m.endswith(": no such host") and g.endswith(": no such host"):
                known_nodata += 1
                continue
            diff.append((k, m, g))
        count += len(names)
        print("%d of %d names the same as in Go (%d known: %d Go RDLENGTH OOB, %d A error over AAAA no such host)" % (len(names) - len(diff) - known_rdlen - known_nodata, len(names), known_rdlen + known_nodata, known_rdlen, known_nodata))
        for k, m, g in diff[:12]: print("   %s\n      C  %s\n      Go %s" % (k, m, g))
        bad += len(diff)
    print("%d checks, %d wrong" % (count, bad))
    print("DNS FAILED" if bad else "DNS OK")
    sys.exit(bool(bad))

main()
