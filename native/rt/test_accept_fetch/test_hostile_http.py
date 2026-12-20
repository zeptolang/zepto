"""Hostile and extreme HTTP response tests for native fetch.

Covers huge single headers (64KB, 1MB, 11MB), thousands of headers, huge status lines,
memory-amplification DoS checks (1xx flood, tiny-header flood), malformed/duplicate/overflow
Content-Length, CL+TE combinations, chunked size overflows & bad terminators, 1xx/204/304/HEAD
with stray bytes, EOF mid-stream, trailing garbage on keep-alive connections, and gzip edge cases.
"""
import gzip, os, random, socket, subprocess, sys, threading, time


def hx(b):
    if isinstance(b, str):
        b = b.encode()
    return b.hex() or "-"


def run_wire_case(harness, payload, method="GET", end_mode=0, chunk_sz=0, arena_mb=64):
    line = f"{method} {end_mode} {chunk_sz} {arena_mb} {hx(payload)}\n".encode()
    p = subprocess.run([harness, "wire"], input=line, capture_output=True, timeout=30)
    out = p.stdout.decode().strip()
    err = p.stderr.decode(errors="replace").strip()
    return p.returncode, out, err


def parse_wire(out):
    toks = out.split()
    if not toks:
        return ("EMPTY", 0, 0, "")
    if toks[0] == "OK":
        return ("OK", int(toks[1]), int(toks[2].split("=")[1]), int(toks[3].split("=")[1]), int(toks[4].split("=")[1]))
    if toks[0] == "CRASH":
        alloc = int(toks[1].split("=")[1])
        return ("CRASH", alloc, out)
    alloc = int(toks[1].split("=")[1])
    msg = bytes.fromhex(toks[2].replace("-", "")).decode(errors="replace")
    return ("ERR", alloc, msg)


class ScriptServer:
    def __init__(self, scripts):
        self.s = socket.socket()
        self.s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.s.bind(("127.0.0.1", 0))
        self.s.listen(32)
        self.port = self.s.getsockname()[1]
        self.scripts = list(scripts)
        self.conn_ids = []
        self.stop_ev = threading.Event()
        threading.Thread(target=self._loop, daemon=True).start()

    def _loop(self):
        k = 0
        self.s.settimeout(0.1)
        while not self.stop_ev.is_set():
            try:
                c, _ = self.s.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._serve, args=(c, k), daemon=True).start()
            k += 1

    def _serve(self, c, k):
        c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        steps = self.scripts[min(k, len(self.scripts) - 1)]
        try:
            for st in steps:
                if isinstance(st, float):
                    time.sleep(st)
                elif isinstance(st, tuple) and st[0] == "push":
                    c.sendall(st[1])
                else:
                    b = b""
                    c.settimeout(2.0)
                    while b"\r\n\r\n" not in b:
                        x = c.recv(65536)
                        if not x:
                            return
                        b += x
                    self.conn_ids.append(k)
                    c.sendall(st)
            while c.recv(128):
                pass
        except OSError:
            pass
        finally:
            c.close()

    def close(self):
        self.stop_ev.set()
        self.s.close()


def main():
    harness = sys.argv[1]
    non_asan = sys.argv[sys.argv.index("--non-asan") + 1] if "--non-asan" in sys.argv else None
    go_bin = sys.argv[sys.argv.index("--go") + 1] if "--go" in sys.argv else None
    fails = []
    checked = 0

    def chk(name, payload, expect, method="GET", end_mode=0, chunk_sz=0, arena_mb=64, max_alloc_mb=None, compare_go=False):
        nonlocal checked
        checked += 1
        rc, out, err = run_wire_case(harness, payload, method=method, end_mode=end_mode, chunk_sz=chunk_sz, arena_mb=arena_mb)
        if rc != 0:
            fails.append(f"{name}: rc={rc} err={err[:250]}")
            return
        parsed = parse_wire(out)
        if parsed[0] == "CRASH":
            fails.append(f"{name}: CRASHED ({parsed[2]}) alloc={parsed[1]}")
            return
        if expect[0] == "OK":
            if parsed[0] != "OK" or parsed[1] != expect[1] or (len(expect) > 2 and parsed[3] != expect[2]):
                fails.append(f"{name}: got {parsed}, expected {expect}")
            elif len(expect) > 3 and parsed[2] != expect[3]:
                fails.append(f"{name}: keep={parsed[2]}, expected keep={expect[3]}")
            alloc = parsed[4] if parsed[0] == "OK" else parsed[1]
        else:
            if parsed[0] != "ERR" or expect[1] not in parsed[2]:
                fails.append(f"{name}: got {parsed}, expected ERR containing {expect[1]!r}")
            alloc = parsed[1] if parsed[0] == "ERR" else parsed[4]
        if max_alloc_mb is not None and alloc > max_alloc_mb * (1 << 20):
            fails.append(f"{name}: excessive memory amplification: {alloc / (1 << 20):.1f} MB > {max_alloc_mb} MB limit")
        if compare_go and go_bin:
            gline = f"{method} {end_mode} {hx(payload)}\n".encode()
            gp = subprocess.run([go_bin, "answers"], input=gline, capture_output=True, timeout=30)
            gout = gp.stdout.decode().strip().split()
            if gout:
                gkind = gout[0]
                if gkind != parsed[0]:
                    gdetail = bytes.fromhex(gout[1].replace("-", "")).decode(errors="replace") if gkind == "ERR" else f"status={gout[1]}"
                    fails.append(f"{name}: Go parity mismatch: C={parsed[0]} ({parsed[-1]!r}) vs Go={gkind} ({gdetail!r})")

    # 1. Huge single header lines (64KB, 1MB, 11MB)
    chk("hdr-64KB", b"HTTP/1.1 200 OK\r\nX-Big: " + b"A" * 65536 + b"\r\nContent-Length: 2\r\n\r\nok", ("OK", 200, 2), compare_go=True)
    chk("hdr-1MB", b"HTTP/1.1 200 OK\r\nX-Big: " + b"B" * (1 << 20) + b"\r\nContent-Length: 2\r\n\r\nok", ("OK", 200, 2), compare_go=True)
    chk("hdr-11MB-over-limit", b"HTTP/1.1 200 OK\r\nX-Big: " + b"C" * (11 << 20) + b"\r\n\r\n", ("ERR", "exceeded 10485760 bytes"), compare_go=True)
    chk("hdr-11MB-no-nl", b"HTTP/1.1 200 OK\r\nX-Big: " + b"D" * (11 << 20), ("ERR", "exceeded 10485760 bytes"), compare_go=True)

    # 2. Huge status lines (64KB, 1MB, 11MB)
    chk("status-64KB", b"HTTP/1.1 200 " + b"S" * 65536 + b"\r\nContent-Length: 2\r\n\r\nok", ("OK", 200, 2), compare_go=True)
    chk("status-1MB", b"HTTP/1.1 200 " + b"S" * (1 << 20) + b"\r\nContent-Length: 2\r\n\r\nok", ("OK", 200, 2), compare_go=True)
    chk("status-11MB-over-limit", b"HTTP/1.1 200 " + b"S" * (11 << 20) + b"\r\n\r\n", ("ERR", "exceeded 10485760 bytes"), compare_go=True)

    # 3. Thousands of headers
    chk("headers-5000", b"HTTP/1.1 200 OK\r\n" + b"".join(f"X-H{i}: v\r\n".encode() for i in range(5000)) + b"Content-Length: 2\r\n\r\nok", ("OK", 200, 2), compare_go=True)
    chk("headers-50000-dup", b"HTTP/1.1 200 OK\r\n" + b"X-Dup: 1\r\n" * 50000 + b"Content-Length: 2\r\n\r\nok", ("OK", 200, 2), compare_go=True)

    # 4. Content-Length edge cases
    for name, hdrs, body, exp in [
        ("cl-negative", b"Content-Length: -5\r\n", b"a", ("ERR", "bad Content-Length")),
        ("cl-plus", b"Content-Length: +5\r\n", b"aaaaa", ("ERR", "bad Content-Length")),
        ("cl-overflow-i64", b"Content-Length: 9223372036854775808\r\n", b"a", ("ERR", "bad Content-Length")),
        ("cl-overflow-huge", b"Content-Length: 99999999999999999999999999999\r\n", b"a", ("ERR", "bad Content-Length")),
        ("cl-malformed", b"Content-Length: 12abc\r\n", b"a", ("ERR", "bad Content-Length")),
        ("cl-empty", b"Content-Length: \r\n", b"a", ("ERR", "invalid empty Content-Length")),
        ("cl-dup-differing", b"Content-Length: 2\r\nContent-Length: 3\r\n", b"abc", ("ERR", "multiple Content-Length")),
        ("cl-dup-zero-pad", b"Content-Length: 2\r\nContent-Length: 02\r\n", b"ab", ("ERR", "multiple Content-Length")),
        ("cl-dup-same", b"Content-Length: 2\r\nContent-Length: 2\r\n", b"ab", ("OK", 200, 2)),
        ("cl-and-te-chunked", b"Content-Length: 99\r\nTransfer-Encoding: chunked\r\n", b"2\r\nok\r\n0\r\n\r\n", ("OK", 200, 2)),
        ("cl-bad-and-te-chunked", b"Content-Length: bogus\r\nTransfer-Encoding: chunked\r\n", b"2\r\nok\r\n0\r\n\r\n", ("ERR", "bad Content-Length")),
        ("cl-dup-bad-and-te", b"Content-Length: 1\r\nContent-Length: 2\r\nTransfer-Encoding: chunked\r\n", b"2\r\nok\r\n0\r\n\r\n", ("ERR", "multiple Content-Length")),
    ]:
        chk(name, b"HTTP/1.1 200 OK\r\n" + hdrs + b"\r\n" + body, exp, compare_go=True)

    # 5. Chunked encoding edge cases (overflows, bad terminators, EOF mid-chunk)
    CH = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"
    for name, body, exp in [
        ("chunk-hex-u64-max", b"FFFFFFFFFFFFFFFF\r\nabc", ("ERR", "unexpected EOF")),
        ("chunk-hex-i64-max", b"7FFFFFFFFFFFFFFF\r\nabc", ("ERR", "unexpected EOF")),
        ("chunk-hex-2p63", b"8000000000000000\r\nabc", ("ERR", "unexpected EOF")),
        ("chunk-hex-2p62", b"4000000000000000\r\nabc", ("ERR", "unexpected EOF")),
        ("chunk-hex-17digits", b"10000000000000000\r\nabc", ("ERR", "http chunk length too large")),
        ("chunk-bare-lf", b"2\nab\r\n0\r\n\r\n", ("ERR", "chunked line ends with bare LF")),
        ("chunk-extra-cr", b"2\r\rab\r\n0\r\n\r\n", ("ERR", "invalid CR in chunked line")),
        ("chunk-bad-data-term", b"2\r\nabXX0\r\n\r\n", ("ERR", "malformed chunked encoding")),
        ("chunk-eof-mid-data", b"5\r\nabc", ("ERR", "unexpected EOF")),
        ("chunk-eof-mid-term", b"2\r\nab\r", ("ERR", "unexpected EOF")),
        ("chunk-eof-no-zero", b"2\r\nab\r\n", ("ERR", "unexpected EOF")),
        ("chunk-eof-mid-trailer", b"2\r\nab\r\n0\r\n", ("ERR", "unexpected EOF reading trailer")),
        ("chunk-excess-nondata", (b"1;" + b"x" * 4000 + b"\r\na\r\n") * 5 + b"0\r\n\r\n", ("ERR", "too much non-data")),
        ("chunk-line-too-long", b"1;" + b"x" * 4200 + b"\r\na\r\n0\r\n\r\n", ("ERR", "header line too long")),
    ]:
        chk(name, CH + body, exp, compare_go=True)

    # 6. 1xx, 204, 304, HEAD, stray bytes (verify keep=0 when stray bytes exist!)
    chk("100-then-200", b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", ("OK", 200, 2, 1), compare_go=True)
    chk("103-x3-then-200", b"HTTP/1.1 103 Early Hints\r\nLink: <a>\r\n\r\n" * 3 + b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", ("OK", 200, 2, 1), compare_go=True)
    chk("101-upgrade-raw", b"HTTP/1.1 101 Switching Protocols\r\nConnection: Upgrade\r\nUpgrade: ws\r\n\r\nRAWDATA", ("OK", 101, 7, 0), compare_go=True)
    chk("103-with-valid-cl-and-te", b"HTTP/1.1 103 Early Hints\r\nContent-Length: 5\r\nTransfer-Encoding: chunked\r\nTrailer: X-T\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", ("OK", 200, 2, 1), compare_go=True)
    chk("103-with-bad-cl", b"HTTP/1.1 103 Early Hints\r\nContent-Length: nope\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", ("ERR", "bad Content-Length"), compare_go=True)
    chk("103-with-bad-te", b"HTTP/1.1 103 Early Hints\r\nTransfer-Encoding: gzip\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", ("ERR", "unsupported transfer encoding"), compare_go=True)
    chk("103-with-bad-trailer", b"HTTP/1.1 103 Early Hints\r\nTransfer-Encoding: chunked\r\nTrailer: Content-Length\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", ("ERR", "bad trailer key"), compare_go=True)
    chk("103-70k-distinct-headers-skipped", b"HTTP/1.1 103 Early Hints\r\n" + b"".join(f"H{i}:1\n".encode() for i in range(70000)) + b"\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", ("OK", 200, 2, 1), max_alloc_mb=32)
    chk("204-stray-bytes-not-kept", b"HTTP/1.1 204 No Content\r\n\r\nSTRAY", ("OK", 204, 0, 0), compare_go=True)
    chk("304-stray-bytes-not-kept", b"HTTP/1.1 304 Not Modified\r\nContent-Length: 5\r\n\r\nSTRAY", ("OK", 304, 0, 0), compare_go=True)
    chk("head-stray-bytes-not-kept", b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nSTRAY", ("OK", 200, 0, 0), method="HEAD", compare_go=True)
    chk("head-clean-kept", b"HTTP/1.1 200 OK\r\nContent-Length: 500\r\n\r\n", ("OK", 200, 0, 1), method="HEAD", compare_go=True)
    chk("eof-mid-body", b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n12345", ("ERR", "unexpected EOF"), compare_go=True)
    chk("eof-mid-header", b"HTTP/1.1 200 OK\r\nX-A: 1\r\n", ("ERR", "unexpected EOF"), compare_go=True)
    chk("wire-cut-unsized", b"HTTP/1.1 200 OK\r\n\r\npartial", ("ERR", "unexpected EOF"), end_mode=1, compare_go=True)

    # 6b. MAX_HEADERS (65,536) boundary: exact 65,536 + dup succeeds; 65,537 & 65,536+Pragma:no-cache fail
    hdrs_65535 = b"".join(f"H{i}:1\n".encode() for i in range(65535))
    chk("headers-exact-65536-plus-dup", b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n" + hdrs_65535 + b"H0:2\n\r\n", ("OK", 200, 0, 1), max_alloc_mb=64)
    chk("headers-65537-over-cap", b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n" + hdrs_65535 + b"H65535:1\n\r\n", ("ERR", "too many response headers"), max_alloc_mb=64)
    chk("headers-65536-pragma-adds-cc-over-cap", b"HTTP/1.1 200 OK\r\nPragma: no-cache\r\n" + hdrs_65535 + b"\r\n", ("ERR", "too many response headers"), max_alloc_mb=64)

    # 7. Gzip edge cases: empty gzip, gzip bomb, corrupt CRC, 10MB incompressible, 10MB+1 incompressible, >cap overhead, >cap garbage, reset mid-gzip
    gz0 = gzip.compress(b"", mtime=0)
    chk("gzip-empty-member", b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(gz0) + gz0, ("OK", 200, 0), compare_go=True)
    gz_bomb = gzip.compress(b"\x00" * (20 << 20), mtime=0)
    chk("gzip-bomb-20MB", b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(gz_bomb) + gz_bomb, ("ERR", "the answer is larger than 10 MB"), compare_go=True)
    gz_bad_crc = gz0[:-8] + b"\xde\xad\xbe\xef" + gz0[-4:]
    chk("gzip-bad-crc", b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(gz_bad_crc) + gz_bad_crc, ("ERR", "gzip: invalid checksum"), compare_go=True)
    # 10 MB (exact LIMIT) of incompressible random data compressed with gzip -> compressed size ~10MB + 820B > LIMIT!
    rng = random.Random(42)
    raw10 = rng.randbytes(10 << 20)
    gz10 = gzip.compress(raw10, compresslevel=1, mtime=0)
    assert len(gz10) > (10 << 20), len(gz10)
    chk("gzip-10MB-incompressible-parity", b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(gz10) + gz10, ("OK", 200, 10 << 20, 1), arena_mb=128, compare_go=True)
    gz10_plus1 = gzip.compress(raw10 + b"Z", compresslevel=1, mtime=0)
    chk("gzip-10MB-plus1-incompressible", b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(gz10_plus1) + gz10_plus1, ("ERR", "the answer is larger than 10 MB"), arena_mb=128, compare_go=True)
    # > LIMIT + 128KB of valid empty gzip members -> bounded wire cap triggers "larger than 10 MB"
    gz_padded = gz0 * ((10 << 20) // len(gz0) + 10000)
    assert len(gz_padded) > (10 << 20) + (128 << 10)
    chk("gzip-over-wire-cap-empty-members", b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(gz_padded) + gz_padded, ("ERR", "the answer is larger than 10 MB"), arena_mb=128, max_alloc_mb=64)
    # > LIMIT + 128KB of non-gzip garbage -> still reports gzip: invalid header
    gz_junk = b"NOTGZIP!" * 1400000
    chk("gzip-over-wire-cap-garbage", b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(gz_junk) + gz_junk, ("ERR", "gzip: invalid header"), arena_mb=128, compare_go=True)
    # Truncated gzip with single-shot ECONNRESET -> preserves connection reset by peer
    chk("gzip-truncated-reset", b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(gz_bomb) + gz_bomb[:12], ("ERR", "connection reset by peer"), end_mode=2)

    # 8. Memory amplification checks (6 MB 1xx flood, 1xx with CL, & 8.8 MB tiny headers must NOT exceed 128 MB / blow 256 MB arena!)
    raw_1xx = b"HTTP/1.1 100 \n\n" * 400000 + b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"
    chk("1xx-flood-6MB-memory-amp", raw_1xx, ("OK", 200, 2), arena_mb=256, max_alloc_mb=32)
    raw_1xx_cl = b"HTTP/1.1 100 \nContent-Length: 0\n\n" * 300000 + b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"
    chk("1xx-cl-flood-9.9MB-memory-amp", raw_1xx_cl, ("OK", 200, 2), arena_mb=256, max_alloc_mb=64)
    if non_asan:
        checked += 1
        rc, out, err = run_wire_case(non_asan, raw_1xx, arena_mb=256)
        if rc != 0 or out.startswith("CRASH"):
            fails.append(f"1xx-flood-6MB-non-asan-256MB-arena: rc={rc} out={out} err={err}")

    raw_tiny = b"HTTP/1.1 200 OK\r\n" + b"A:1\n" * 2200000 + b"\r\n"
    chk("tiny-headers-8.8MB-memory-amp", raw_tiny, ("OK", 200, 0), arena_mb=256, max_alloc_mb=128)
    if non_asan:
        checked += 1
        rc, out, err = run_wire_case(non_asan, raw_tiny, arena_mb=256)
        if rc != 0 or out.startswith("CRASH"):
            fails.append(f"tiny-headers-8.8MB-non-asan-256MB-arena: rc={rc} out={out} err={err}")

    # 9. Trailing garbage on live kept-alive TCP connection (both immediate and delayed while idle)
    OK = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"
    for label, scripts, exp_conns in [
        ("trailing-garbage-same-seg", [[OK + b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nevil"], [OK]], [0, 1]),
        ("trailing-garbage-while-idle", [[OK, 0.03, ("push", b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nevil")], [OK]], [0, 1]),
        ("204-stray-live-not-reused", [[b"HTTP/1.1 204 No Content\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nevil"], [OK]], [0, 1]),
    ]:
        checked += 1
        srv = ScriptServer(scripts)
        try:
            p = subprocess.Popen([harness, "req"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            url = f"http://127.0.0.1:{srv.port}/"
            results = []
            for idx in range(2):
                if idx == 1 and "idle" in label:
                    time.sleep(0.1)
                p.stdin.write(f"{hx(url)} {hx('GET')} - 2\n".encode())
                p.stdin.flush()
                results.append(p.stdout.readline().decode().strip())
            p.stdin.write(b"DRAIN\n")
            p.stdin.flush()
            drain = p.stdout.readline().decode().strip()
            p.stdin.close()
            rc = p.wait(timeout=5)
            time.sleep(0.03)
            # Second response MUST be "ok" (6f6b), NOT "evil" (6576696c), and must use conn 1!
            if rc != 0 or srv.conn_ids != exp_conns or "6576696c" in results[1] or "6f6b" not in results[1] or "delta=0 " not in drain:
                fails.append(f"{label}: rc={rc} conns={srv.conn_ids} (want {exp_conns}) res={results} drain={drain}")
        finally:
            srv.close()

    print(f"test_hostile_http: {checked} checks, {len(fails)} failed")
    for f in fails:
        print("  FAIL:", f)
    print("HOSTILE HTTP OK" if not fails else "HOSTILE HTTP FAILED")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
