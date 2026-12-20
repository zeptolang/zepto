"""Hostile DNS answer tests against local UDP/TCP mock DNS servers on 127.0.0.1.

Tests compression pointer loops (self, 2-node, 100-chain, forward, OOB, header),
truncation at every byte offset (UDP & TCP), spoofed/malformed headers (wrong TXID,
wrong question, QR=0, QDCOUNT=0/2), invalid label types (0x40/0x80), >255B names,
bogus RDLENGTH, CNAME loops & deep chains, all RCODEs, TC->TCP fallback edge cases,
multiple answers (>32), multi-server failover, error masking, and zero fd leaks.
"""
import os, shutil, socket, struct, subprocess, sys, tempfile, threading, time

A, CNAME, AAAA, OPT = 1, 5, 28, 41


def wire_name(s):
    out = bytearray()
    for lbl in s.strip(".").split("."):
        if lbl:
            b = lbl.encode()
            out.append(len(b))
            out.extend(b)
    out.append(0)
    return bytes(out)


def rr(owner, typ, data, ttl=60, cls=1, rdlen=None):
    return owner + struct.pack(">HHIH", typ, cls, ttl, len(data) if rdlen is None else rdlen) + data


def v4(s): return socket.inet_aton(s)
def v6(s): return socket.inet_pton(socket.AF_INET6, s)


class HostileDNS:
    def __init__(self, handler):
        self.handler = handler
        self.stop_ev = threading.Event()
        while True:
            self.udp = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            self.tcp = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            self.tcp.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            self.udp.bind(("127.0.0.1", 0))
            try:
                self.tcp.bind(self.udp.getsockname())
                break
            except OSError:
                self.udp.close()
                self.tcp.close()
        self.port = self.udp.getsockname()[1]
        self.tcp.listen(64)
        self.asked = []
        threading.Thread(target=self._udp_loop, daemon=True).start()
        threading.Thread(target=self._tcp_loop, daemon=True).start()

    def _udp_loop(self):
        self.udp.settimeout(0.1)
        while not self.stop_ev.is_set():
            try:
                q, who = self.udp.recvfrom(4096)
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._do_udp, args=(q, who), daemon=True).start()

    def _do_udp(self, q, who):
        try:
            for step in self.handler(q, False, self.asked):
                if isinstance(step, float):
                    time.sleep(step)
                else:
                    self.udp.sendto(step, who)
        except OSError:
            pass

    def _tcp_loop(self):
        self.tcp.settimeout(0.1)
        while not self.stop_ev.is_set():
            try:
                c, _ = self.tcp.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._do_tcp, args=(c,), daemon=True).start()

    def _do_tcp(self, c):
        try:
            c.settimeout(2.0)
            b = b""
            while len(b) < 2 or len(b) < 2 + struct.unpack(">H", b[:2])[0]:
                x = c.recv(4096)
                if not x:
                    return
                b += x
            for step in self.handler(b[2:], True, self.asked):
                if isinstance(step, float):
                    time.sleep(step)
                elif isinstance(step, tuple) and step[0] == "raw":
                    c.sendall(step[1])
                else:
                    c.sendall(struct.pack(">H", len(step)) + step)
        except OSError:
            pass
        finally:
            c.close()

    def close(self):
        self.stop_ev.set()
        self.udp.close()
        self.tcp.close()


def parse_q(q):
    qid = struct.unpack(">H", q[:2])[0]
    end = q.index(b"\x00", 12) + 1
    labels, at = [], 12
    while q[at]:
        labels.append(q[at + 1:at + 1 + q[at]].decode())
        at += 1 + q[at]
    qtype = struct.unpack(">H", q[end:end + 2])[0]
    return qid, labels, qtype, q[12:end + 4]


def mk_msg(qid, question, answers=(), flags=0x8180, qd=1, an=None, ns=0, ar=0, extra=b""):
    return struct.pack(">6H", qid & 0xffff, flags, qd, len(answers) if an is None else an, ns, ar) + question + b"".join(answers) + extra


def main():
    harness = sys.argv[1]
    go_bin = sys.argv[sys.argv.index("--go") + 1] if "--go" in sys.argv else None
    tmp = tempfile.mkdtemp(prefix="accept_dns_")
    fails = []
    checked = 0

    def handler(q, tcp, asked):
        qid, labels, qtype, question = parse_q(q)
        what = labels[0].lower()
        asked.append((what, qtype, tcp))
        ans_start = 12 + len(question)
        opt = b"\x00" + struct.pack(">HHIH", OPT, 1232, 0, 0)
        good_rr = rr(b"\xc0\x0c", A, v4("127.0.0.2")) if qtype == A else rr(b"\xc0\x0c", AAAA, v6("::1"))

        # --- Pointer loops & pointer tricks ---
        if what == "selfloop-ans":
            return [mk_msg(qid, question, [rr(struct.pack(">H", 0xC000 | ans_start), A, v4("127.0.0.2"))])] if qtype == A else [mk_msg(qid, question, [])]
        if what == "selfloop-q":
            # Question itself is a self-loop pointer, followed later by valid reply
            bad = struct.pack(">6H", qid, 0x8180, 1, 1, 0, 0) + b"\xc0\x0c" + struct.pack(">HH", qtype, 1)
            return [bad, 0.02, mk_msg(qid, question, [good_rr])]
        if what == "cycle2-ans":
            # Two pointers bouncing: ans_start -> ans_start+20, ans_start+20 -> ans_start
            p1 = struct.pack(">H", 0xC000 | (ans_start + 16))
            p2 = struct.pack(">H", 0xC000 | ans_start)
            return [mk_msg(qid, question, [rr(p1, A, v4("127.0.0.2"))], extra=p2)]
        if what == "chain100":
            # 100 pointers in a chain ending at offset 12 (exceeds 10-jump cap!)
            chain = bytearray()
            base_off = ans_start + 16
            for i in range(99):
                chain.extend(struct.pack(">H", 0xC000 | (base_off + (i + 1) * 2)))
            chain.extend(b"\xc0\x0c")
            return [mk_msg(qid, question, [rr(struct.pack(">H", 0xC000 | base_off), A, v4("127.0.0.2"))], extra=bytes(chain))]
        if what == "fwdptr":
            # Valid forward pointer pointing past answer to a real name at the end
            target_off = ans_start + 16
            return [mk_msg(qid, question, [rr(struct.pack(">H", 0xC000 | target_off), qtype, v4("127.0.0.9") if qtype == A else v6("::1"))], extra=wire_name("fwdptr.test"))]
        if what == "oobptr":
            return [mk_msg(qid, question, [rr(b"\xff\xff", A, v4("127.0.0.2"))])]
        if what == "hdrptr":
            # Pointer into header offset 2 (flags = 0x81 0x80 -> invalid label type 0x80!)
            return [mk_msg(qid, question, [rr(b"\xc0\x02", A, v4("127.0.0.2"))])]

        # --- Truncation at every byte offset ---
        if what.startswith("trunc-"):
            off = int(what.split("-")[1])
            full = mk_msg(qid, question, [good_rr])
            if not tcp:
                return [full[:off]]
            return [full[:off]]
        if what.startswith("tcptrunc-"):
            off = int(what.split("-")[1])
            if not tcp:
                return [mk_msg(qid, question, flags=0x8380)] # TC=1
            full = mk_msg(qid, question, [good_rr])
            framed = struct.pack(">H", len(full)) + full
            return [("raw", framed[:off])]

        # --- Spoofed / malformed header ---
        if what == "wrongtxid":
            return [mk_msg(qid + 1, question, [good_rr])]
        if what == "wrongqname":
            return [mk_msg(qid, wire_name("evil.test") + struct.pack(">HH", qtype, 1), [good_rr])]
        if what == "wrongqtype":
            return [mk_msg(qid, question[:-4] + struct.pack(">HH", 16, 1), [good_rr])]
        if what == "wrongqclass":
            return [mk_msg(qid, question[:-2] + struct.pack(">H", 3), [good_rr])]
        if what == "qr0":
            return [mk_msg(qid, question, [good_rr], flags=0x0180)]
        if what == "qd0":
            return [mk_msg(qid, question, [good_rr], qd=0)]
        if what == "qd2":
            return [mk_msg(qid, question + question, [good_rr], qd=2)]

        # --- Labels >63 / >255B / invalid label types 0x40, 0x80 ---
        if what == "lbl0x40":
            return [mk_msg(qid, question, [rr(b"\x40" + b"a" * 64 + b"\x00", A, v4("127.0.0.2"))])]
        if what == "lbl0x80":
            return [mk_msg(qid, question, [rr(b"\x80" + b"a" * 10 + b"\x00", A, v4("127.0.0.2"))])]
        if what == "nameover255":
            long_name = (b"\x3f" + b"a" * 63) * 5 + b"\x00" # 320 bytes > 255
            return [mk_msg(qid, question, [rr(long_name, A, v4("127.0.0.2"))])]
        if what == "nameover255-comp":
            # 5 jumps of 60-byte label -> 305 bytes > 255, within 10 jumps!
            base = ans_start + 16
            seg = bytearray()
            for i in range(4):
                seg.append(60)
                seg.extend(b"b" * 60)
                seg.extend(struct.pack(">H", 0xC000 | (base + (i + 1) * 63)))
            seg.append(60)
            seg.extend(b"b" * 60)
            seg.append(0)
            return [mk_msg(qid, question, [rr(struct.pack(">H", 0xC000 | base), A, v4("127.0.0.2"))], extra=bytes(seg))]

        # --- Bogus RDLENGTH ---
        if what == "rdlen-oob-eof":
            return [mk_msg(qid, question, [rr(b"\xc0\x0c", A, b"\x7f\x00", rdlen=500)])]
        if what == "rdlen-oob-with4":
            return [mk_msg(qid, question, [rr(b"\xc0\x0c", A, v4("127.0.0.2"), rdlen=500)])] if qtype == A else [mk_msg(qid, question, [])]
        if what == "rdlen-0-opt":
            return [mk_msg(qid, question, [rr(b"\xc0\x0c", A, b"", rdlen=0)], ar=1, extra=opt)] if qtype == A else [mk_msg(qid, question, [])]
        if what == "rdlen-3-eof":
            return [mk_msg(qid, question, [rr(b"\xc0\x0c", A, b"\x7f\x00\x01", rdlen=3)])]
        if what == "rdlen-10-a":
            return [mk_msg(qid, question, [rr(b"\xc0\x0c", A, v4("127.0.0.2") + b"\x00" * 6, rdlen=10)])] if qtype == A else [mk_msg(qid, question, [])]
        if what == "rdlen-6-aaaa-opt":
            return [mk_msg(qid, question, [rr(b"\xc0\x0c", AAAA, b"\x20\x01\x0d\xb8\x00\x00", rdlen=6)], ar=1, extra=opt)] if qtype == AAAA else [mk_msg(qid, question, [])]

        # --- CNAME loops & deep chains ---
        if what == "cnameloop":
            a_nm, b_nm = wire_name("cnameloop.test"), wire_name("b.test")
            return [mk_msg(qid, question, [rr(a_nm, CNAME, b_nm), rr(b_nm, CNAME, a_nm)])]
        if what == "cnamedeep":
            recs = []
            prev = b"\xc0\x0c"
            for i in range(20):
                nxt = wire_name(f"c{i}.test")
                recs.append(rr(prev, CNAME, nxt))
                prev = nxt
            recs.append(rr(prev, qtype, v4("127.0.0.8") if qtype == A else v6("::1")))
            return [mk_msg(qid, question, recs)]

        # --- RCODEs ---
        if what == "nxdomain": return [mk_msg(qid, question, flags=0x8183)]
        if what == "servfail": return [mk_msg(qid, question, flags=0x8182)]
        if what == "formerr":  return [mk_msg(qid, question, flags=0x8181)]
        if what == "notimp":   return [mk_msg(qid, question, flags=0x8184)]
        if what == "refused":  return [mk_msg(qid, question, flags=0x8185)]
        if what == "nodata":   return [mk_msg(qid, question, [])]

        # --- A errors while AAAA returns NODATA (and vice versa!) ---
        if what == "a-servfail-aaaa-nodata":
            return [mk_msg(qid, question, flags=0x8182)] if qtype == A else [mk_msg(qid, question, [])]
        if what == "a-nodata-aaaa-servfail":
            return [mk_msg(qid, question, [])] if qtype == A else [mk_msg(qid, question, flags=0x8182)]
        if what == "a-broken-aaaa-nodata":
            return [mk_msg(qid, question, [rr(b"\xc0\x0c", A, b"\x01\x02", rdlen=2)])] if qtype == A else [mk_msg(qid, question, [])]
        if what == "good-then-bad-rdlen":
            return [mk_msg(qid, question, [rr(b"\xc0\x0c", A, v4("127.0.0.4")), rr(b"\xc0\x0c", A, v4("127.0.0.5") + b"\x00" * 6, rdlen=10)])] if qtype == A else [mk_msg(qid, question, [])]

        # --- TC flag -> TCP edge cases ---
        if what == "tc-ok":
            if not tcp:
                return [mk_msg(qid, question, flags=0x8380)]
            return [mk_msg(qid, question, [rr(b"\xc0\x0c", A, v4(f"127.0.5.{i}")) for i in range(40)] if qtype == A else [])]
        if what == "tc-still-tc":
            if not tcp:
                return [mk_msg(qid, question, flags=0x8380)]
            return [mk_msg(qid, question, [good_rr], flags=0x8380)]
        if what == "tc-zero-len":
            if not tcp:
                return [mk_msg(qid, question, flags=0x8380)]
            return [("raw", b"\x00\x00")]
        if what == "tc-slowloris":
            if not tcp:
                return [mk_msg(qid, question, flags=0x8380)]
            return [("raw", b"\x00\x40"), 3.0]

        # --- Multiple answers (>32 capped at DNS_MAX=32) ---
        if what == "multi50":
            return [mk_msg(qid, question, [rr(b"\xc0\x0c", A, v4(f"127.0.9.{i}")) for i in range(50)] if qtype == A else [])]

        return [mk_msg(qid, question, [good_rr])]

    srv = HostileDNS(handler)
    silent = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    silent.bind(("127.0.0.1", 0))
    silent_port = silent.getsockname()[1]

    def run_dns(conf, names, secs=1.5):
        rp, hp = os.path.join(tmp, "resolv"), os.path.join(tmp, "hosts")
        open(rp, "w").write(conf)
        open(hp, "w").write("")
        p = subprocess.run([harness, "dns", rp, hp, str(secs)] + names, capture_output=True, text=True, timeout=60)
        if p.returncode != 0:
            fails.append(f"harness dns crashed rc={p.returncode} stderr={p.stderr[:250]}")
            return {}
        out = {}
        for ln in p.stdout.splitlines():
            toks = ln.split(" ", 3)
            nm = toks[0]
            ms = int(toks[1].split("=")[1])
            fd_d = int(toks[2].split("=")[1])
            rest = toks[3] if len(toks) > 3 else ""
            out[nm] = (ms, fd_d, rest)
            if fd_d != 0:
                fails.append(f"DNS FD LEAK on {nm}: fd_delta={fd_d}")
        return out

    fast = f"nameserver [127.0.0.1]:{srv.port}\noptions timeout:1 attempts:1\n"

    # 1. Pointer loops, malformed headers, invalid labels, CNAMEs, RCODEs, TC fallback, multi
    batch1 = [
        ("selfloop-ans.test", "ERR"),
        ("selfloop-q.test", "OK "),
        ("cycle2-ans.test", "ERR"),
        ("chain100.test", "ERR"),
        ("fwdptr.test", "OK "),
        ("oobptr.test", "ERR"),
        ("hdrptr.test", "ERR"),
        ("wrongtxid.test", "ERR"),
        ("wrongqname.test", "ERR"),
        ("wrongqtype.test", "ERR"),
        ("wrongqclass.test", "ERR"),
        ("qr0.test", "ERR"),
        ("qd0.test", "ERR"),
        ("qd2.test", "ERR"),
        ("lbl0x40.test", "ERR"),
        ("lbl0x80.test", "ERR"),
        ("nameover255.test", "ERR"),
        ("nameover255-comp.test", "ERR"),
        ("rdlen-oob-eof.test", "ERR"),
        ("rdlen-3-eof.test", "ERR"),
        ("cnameloop.test", "ERR"),
        ("cnamedeep.test", "OK "),
        ("nxdomain.test", "ERR"),
        ("servfail.test", "ERR"),
        ("formerr.test", "ERR"),
        ("notimp.test", "ERR"),
        ("refused.test", "ERR"),
        ("nodata.test", "ERR"),
        ("tc-ok.test", "OK "),
        ("tc-still-tc.test", "OK "),
        ("tc-zero-len.test", "ERR"),
        ("multi50.test", "OK "),
    ]
    res1 = run_dns(fast, [x[0] for x in batch1], secs=1.2)
    for nm, prefix in batch1:
        checked += 1
        if nm not in res1:
            fails.append(f"{nm}: missing output")
            continue
        ms, fd_d, rest = res1[nm]
        if not rest.startswith(prefix):
            fails.append(f"{nm}: got {rest!r}, expected prefix {prefix!r}")
        if nm == "multi50.test" and len(rest.split()) - 1 != 32:
            fails.append(f"{nm}: expected 32 addresses (DNS_MAX), got {len(rest.split()) - 1}")
        if nm == "tc-ok.test" and len(rest.split()) - 1 != 32:
            fails.append(f"{nm}: expected 32 addresses over TCP, got {len(rest.split()) - 1}")

    # 2. TCP slowloris DNS timeout + zero fd leak
    checked += 1
    res_slow = run_dns(fast, ["tc-slowloris.test"], secs=0.5)
    ms, fd_d, rest = res_slow.get("tc-slowloris.test", (0, 0, ""))
    if rest != "TIMEOUT" or not (400 <= ms <= 900):
        fails.append(f"tc-slowloris.test: expected TIMEOUT ~500ms, got {rest!r} in {ms}ms")

    # 3. Truncation at EVERY byte offset (UDP 0..44 and TCP 0..46)
    sample_len = len(mk_msg(1, wire_name("trunc-0.test") + b"\x00\x01\x00\x01", [rr(b"\xc0\x0c", A, v4("127.0.0.2"))]))
    udp_trunc_names = [f"trunc-{i}.test" for i in range(sample_len)]
    res_ut = run_dns(f"nameserver [127.0.0.1]:{srv.port}\noptions timeout:1 attempts:1\n", udp_trunc_names, secs=0.15)
    for nm in udp_trunc_names:
        checked += 1
        if nm not in res_ut:
            fails.append(f"{nm}: missing/crashed")
        elif res_ut[nm][2].startswith("OK"):
            fails.append(f"{nm}: truncated UDP packet accepted as {res_ut[nm][2]!r}")

    tcp_trunc_names = [f"tcptrunc-{i}.test" for i in range(sample_len + 2)]
    res_tt = run_dns(f"nameserver [127.0.0.1]:{srv.port}\noptions timeout:1 attempts:1\n", tcp_trunc_names, secs=0.4)
    for nm in tcp_trunc_names:
        checked += 1
        if nm not in res_tt:
            fails.append(f"{nm}: missing/crashed")
        elif res_tt[nm][2].startswith("OK"):
            fails.append(f"{nm}: truncated TCP packet accepted as {res_tt[nm][2]!r}")

    # 4. Failover to 2nd and 3rd server when 1st (and 2nd) hang/drop!
    checked += 1
    conf_fo2 = f"nameserver [127.0.0.1]:{silent_port}\nnameserver [127.0.0.1]:{srv.port}\noptions timeout:2 attempts:1\n"
    res_fo2 = run_dns(conf_fo2, ["ok.test"], secs=2.0)
    ms, fd_d, rest = res_fo2.get("ok.test", (0, 0, ""))
    if not rest.startswith("OK ") or not (250 <= ms <= 800):
        fails.append(f"failover-2nd: got {rest!r} in {ms}ms")

    checked += 1
    conf_fo3 = f"nameserver [127.0.0.1]:{silent_port}\nnameserver [127.0.0.1]:{silent_port}\nnameserver [127.0.0.1]:{srv.port}\noptions timeout:2 attempts:1\n"
    res_fo3 = run_dns(conf_fo3, ["ok.test"], secs=2.0)
    ms, fd_d, rest = res_fo3.get("ok.test", (0, 0, ""))
    if not rest.startswith("OK ") or not (550 <= ms <= 1200):
        fails.append(f"failover-3rd: got {rest!r} in {ms}ms")

    # 5. Bogus RDLENGTH checks (A record rdlen != 4, AAAA rdlen != 16, RDLENGTH > packet)
    # These test strict RFC 1035 RDLENGTH safety (dns.c:561 does NOT validate r.next - r.data == size or r.next <= len!)
    rd_names = ["rdlen-0-opt.test", "rdlen-10-a.test", "rdlen-oob-with4.test", "rdlen-6-aaaa-opt.test"]
    res_rd = run_dns(fast, rd_names, secs=1.2)
    for nm in rd_names:
        checked += 1
        rest = res_rd.get(nm, (0, 0, ""))[2]
        if rest.startswith("OK"):
            fails.append(f"{nm}: bogus RDLENGTH accepted and yielded fabricated/corrupt IP: {rest!r}")

    # 6. Error masking checks & partial-valid RDLENGTH & 2-server rotation fairness
    res_mask = run_dns(fast, ["a-servfail-aaaa-nodata.test", "a-nodata-aaaa-servfail.test", "a-broken-aaaa-nodata.test", "good-then-bad-rdlen.test"], secs=1.2)
    for nm, want_sub in [
        ("a-servfail-aaaa-nodata.test", "server misbehaving"),
        ("a-nodata-aaaa-servfail.test", "server misbehaving"),
        ("a-broken-aaaa-nodata.test", "cannot unmarshal DNS message"),
        ("good-then-bad-rdlen.test", "OK 127.0.0.4"),
    ]:
        checked += 1
        rest_m = res_mask.get(nm, (0, 0, ""))[2]
        if want_sub not in rest_m or (nm == "good-then-bad-rdlen.test" and "127.0.0.5" in rest_m):
            fails.append(f"{nm}: got {rest_m!r}, expected {want_sub!r}")
    if go_bin:
        gp = subprocess.run([go_bin, "dns", f"127.0.0.1:{srv.port}"], input="a-servfail-aaaa-nodata.test\n", capture_output=True, text=True, timeout=15)
        gout = gp.stdout.strip()
        rest_m = res_mask.get("a-servfail-aaaa-nodata.test", (0, 0, ""))[2]
        if "server misbehaving" in gout and "server misbehaving" not in rest_m:
            fails.append(f"a-servfail-aaaa-nodata.test Go parity: Go returned {gout!r}, C returned {rest_m!r}")

    # 7. 2-server options rotate fairness (rotation++ % c->nservers must alternate 50/50, not 2:1!)
    srv2 = HostileDNS(handler)
    try:
        srv.asked.clear()
        srv2.asked.clear()
        conf_rot = f"nameserver [127.0.0.1]:{srv.port}\nnameserver [127.0.0.1]:{srv2.port}\noptions timeout:1 attempts:1 rotate\n"
        rot_names = [f"rot{i}.test" for i in range(10)]
        res_rot = run_dns(conf_rot, rot_names, secs=2.0)
        checked += 1
        c1 = len([x for x in srv.asked if x[1] == A])
        c2 = len([x for x in srv2.asked if x[1] == A])
        if c1 != 5 or c2 != 5 or any(not res_rot.get(nm, (0, 0, ""))[2].startswith("OK ") for nm in rot_names):
            fails.append(f"rotate-2-servers: expected 5/5 split, got srv1={c1} srv2={c2}")
    finally:
        srv2.close()

    srv.close()
    silent.close()
    shutil.rmtree(tmp, ignore_errors=True)
    print(f"test_hostile_dns: {checked} checks, {len(fails)} failed")
    for f in fails:
        print("  FAIL:", f)
    print("HOSTILE DNS OK" if not fails else "HOSTILE DNS FAILED")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
