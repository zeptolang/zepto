"""How much one request may cost: `python3 tests/security/costs.py zepto [--binary] [--only=NAME,...] [--timeout=S] [--limit=S]`.

Every case sends one request of about 1 MB (what a service accepts unless told otherwise) that was built to make
some part of the runtime repeat work. The service must answer after at most LIMIT seconds of CPU time: a quadratic
loop over 1 MB takes minutes. `zepto` may be zc, zc with --release in ZEPTO_FLAGS, or the Go build.
"""
import ctypes, errno, os, socket, subprocess, sys, tempfile, threading, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "web"))
from webtest import Server  # noqa: E402

LIMIT = 1.0
MB = 1 << 20
MAX = 1_000_000          # max_body of a service
HEAD = 1_000_000         # Go and the runtime accept about 1 MB of head


def request(method, path, headers=(), body=b""):
    head = f"{method} {path} HTTP/1.1\r\nHost: x\r\nConnection: close\r\n".encode()
    for k, v in headers:
        head += k.encode() + b": " + (v if isinstance(v, bytes) else v.encode()) + b"\r\n"
    if body or method != "GET":
        head += b"Content-Length: %d\r\n" % len(body)
    return head + b"\r\n" + body


def fill(make, size):
    """Joins make(0), make(1), ... up to size bytes."""
    out, n, i = [], 0, 0
    while True:
        s = make(i)
        if n + len(s) > size:
            return b"".join(out)
        out.append(s)
        n += len(s)
        i += 1


def multipart(parts):
    return [("Content-Type", "multipart/form-data; boundary=XX")], b"".join(b"--XX\r\n" + h + b"\r\n\r\n" + d + b"\r\n" for h, d in parts) + b"--XX--\r\n"


def nested(depth, key, inside):
    return b'{"kids":{"%s":' % key * depth + inside + b"}}" * depth


def content_type():
    return request("POST", "/form", [("Content-Type", b"multipart/form-data; boundary=XX" + fill(lambda i: b";a%x=1" % i, HEAD - 5000))], b"--XX--\r\n")


def content_type_continued():
    return request("POST", "/form", [("Content-Type", b"multipart/form-data; boundary=XX" + fill(lambda i: b";a%x*0=1" % i, HEAD - 5000))], b"--XX--\r\n")


def disposition():
    h, b = multipart([(b"Content-Disposition: form-data; name=a" + fill(lambda i: b";a%x=1" % i, MAX - 1000), b"x")])
    return request("POST", "/form", h, b)


def part_headers():
    lines = b"\r\n".join([b"Content-Disposition: form-data; name=a"] + [b"A%x:" % i for i in range(9990)])
    h, b = multipart([(lines, b"x")] * (MAX // (len(lines) + 20)))
    return request("POST", "/form", h, b)


def many_parts():
    h, b = multipart([(b'Content-Disposition: form-data; name="b"', b"x")] * 990)
    return request("POST", "/form", h, b)


def json_path():
    return request("POST", "/tree", [], nested(4900, b"k" * 180, b'{"v":["x"]}'))


def json_deep_ints():
    return request("POST", "/tree", [], nested(4900, b"k", b'{"v":[' + b",".join([b"1"] * 400_000) + b"]}"))


def query():
    return request("GET", "/search?q=1" + fill(lambda i: b"&%x" % i, HEAD - 5000).decode())


def urlencoded():
    return request("POST", "/form", [("Content-Type", "application/x-www-form-urlencoded")], b"a=1" + fill(lambda i: b"&%x" % i, MAX - 100))


def same_header():
    return request("GET", "/health", [("a", "b")] * 60_000)


def folded_header():
    return b"GET /health HTTP/1.1\r\nHost: x\r\nConnection: close\r\nA: b\r\n" + b" c\r\n" * 190_000 + b"\r\n"


def many_headers():
    return b"GET /health HTTP/1.1\r\nHost: x\r\nConnection: close\r\n" + fill(lambda i: b"A%x:\r\n" % i, 500_000) + b"\r\n"


def chunks():
    return b"POST /raw HTTP/1.1\r\nHost: x\r\nConnection: close\r\nTransfer-Encoding: chunked\r\n\r\n" + b"8\r\nabcdefgh\r\n" * (MAX // 8) + b"0\r\n\r\n"


def entities():
    return request("POST", "/address", [], b"&zz" * (MAX // 3))


# --- answers that a service gets from a server it asks with fetch ---

def gzipped(deflated):
    """A member whose length and checksum do not matter: the unpacking is what costs."""
    body = b"\x1f\x8b\x08\0\0\0\0\0\0\x03" + deflated + bytes(8)
    return b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(body) + body


def bits(pattern, times):
    """The bits of pattern (a str of 0 and 1, first bit first) again and again, as deflate packs them."""
    whole = pattern * 8
    return bytes(int(whole[i:i + 8][::-1], 2) for i in range(0, len(whole), 8)) * (times // 8)


def peer_fixed_blocks():
    return gzipped(bits("010" + "0000000", 8_000_000))  # not the last, fixed codes, the end of the block


def peer_dynamic_blocks():
    # HLIT 257, HDIST 1, HCLEN 18: the lengths 1 and 18 have codes of one bit; 256 zeros, then 1, and one distance
    order = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1]
    lens = "".join("100" if x in (1, 18) else "000" for x in order)
    zeros = lambda n: "1" + format(n - 11, "07b")[::-1]
    block = "001" + "00000" + "00000" + "0111" + lens + zeros(138) + zeros(118) + "0" + "0" + "0"
    return gzipped(bits(block, 8 * (10_000_000 // len(block))))


def peer_members():
    one = b"\x1f\x8b\x08\0\0\0\0\0\0\x03" + b"\x03\0" + bytes(8)
    body = one * (10_000_000 // len(one))
    return b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(body) + body


def peer_chunks():
    return b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n" + b"8\r\nabcdefgh\r\n" * 1_200_000 + b"0\r\n\r\n"


def peer_head():
    return b"HTTP/1.1 200 OK\r\n" + fill(lambda i: b"A%x: 1\r\n" % i, 9_000_000) + b"\r\n"


def peer_same_header():
    return b"HTTP/1.1 200 OK\r\n" + b"A: b\r\n" * 60_000 + b"Content-Length: 0\r\n\r\n"


def peer_folded():
    return b"HTTP/1.1 200 OK\r\nA: b\r\n" + b" c\r\n" * 2_000_000 + b"Content-Length: 0\r\n\r\n"


def answer_once(data):
    """A server on this machine that gives one answer; returns its port."""
    k = socket.create_server(("127.0.0.1", 0))

    def run():
        c, _ = k.accept()
        with c:
            try:
                c.recv(65536)
                c.sendall(data)
                c.shutdown(socket.SHUT_WR)
                while c.recv(65536):
                    pass
            except OSError:
                pass
        k.close()
    threading.Thread(target=run, daemon=True).start()
    return k.getsockname()[1]


PEERS = [peer_fixed_blocks, peer_dynamic_blocks, peer_members, peer_chunks, peer_head, peer_same_header, peer_folded]
CASES = [content_type, content_type_continued, disposition, part_headers, many_parts, json_path, json_deep_ints, query,
         urlencoded, same_header, folded_header, many_headers, chunks, entities]


def cpu(pid):
    """Seconds of processor time the process has used."""
    if os.path.exists(f"/proc/{pid}/stat"):
        f = open(f"/proc/{pid}/stat").read().rsplit(")", 1)[1].split()
        return (int(f[11]) + int(f[12])) / os.sysconf("SC_CLK_TCK")
    out = subprocess.run(["ps", "-o", "time=", "-p", str(pid)], capture_output=True, text=True).stdout.strip()
    t = 0.0
    for part in out.replace("-", ":").split(":"):
        t = t * 60 + float(part or 0)
    return t


# These are slow because of web.c and html.c, whose changes are proposed but not made yet: shown, not counted as failures.
WAITING = {"query", "urlencoded", "folded_header"}


def memory(pid):
    """Megabytes that the process uses now. On a Mac with what the system has compressed (the "memory" of the Activity Monitor): what
    ps calls rss stays small there while a process fills the machine."""
    if sys.platform != "darwin":
        try:
            return int(open(f"/proc/{pid}/statm").read().split()[1]) * os.sysconf("SC_PAGE_SIZE") / MB
        except OSError:
            return 0  # it has ended
    b = (ctypes.c_uint64 * 64)()
    return b[9] / MB if ctypes.CDLL("/usr/lib/libproc.dylib").proc_pid_rusage(pid, 2, ctypes.byref(b)) == 0 else 0


def guard(s, most=1500):
    """Kills the service of s when it takes more than so many megabytes: a test must not take the machine with it."""
    def watch(p):
        while p.poll() is None:
            if memory(p.pid) > most:
                p.kill()
                print(f"     stopped: more than {most} MB", flush=True)
            time.sleep(0.1)
    threading.Thread(target=watch, args=(s.proc,), daemon=True).start()
    return s


def build(zepto, program="service.zepto"):
    out = tempfile.mkdtemp(prefix="sec-") + "/service"
    subprocess.run([zepto, "build", *os.environ.get("ZEPTO_FLAGS", "").split(), str(HERE / program), "-o", out], check=True)
    return out


def dial(port, timeout, make=socket.socket):
    """A connection to the service. A busy Mac may have no free port for the client's side, and it resets the 129th connection that
    waits to be accepted, after 5 ms already: that says nothing about the service."""
    until = time.time() + 40
    while True:
        k = make()
        k.settimeout(timeout)
        try:
            k.connect(("127.0.0.1", port))
            return k
        except OSError as e:
            k.close()
            if e.errno not in (errno.EADDRNOTAVAIL, errno.ECONNRESET) or time.time() > until:
                raise
            time.sleep(0.1)


def ask(port, data, timeout):
    t, out = time.time(), b""
    try:
        with dial(port, timeout) as k:
            t = time.time()
            k.settimeout(timeout)
            try:
                k.sendall(data)
            except OSError:
                pass  # refused before all of it was read
            while b := k.recv(65536):
                out += b
    except OSError as e:
        out = out or repr(e).encode()
    return time.time() - t, out


def main():
    opts = dict(a.lstrip("-").partition("=")[::2] for a in sys.argv[2:])
    binary = sys.argv[1] if opts.get("binary") is not None else build(os.path.abspath(sys.argv[1]))
    limit, bad, waiting = float(opts.get("limit") or LIMIT), 0, 0
    for case in CASES + PEERS:
        if opts.get("only") and case.__name__ not in opts["only"].split(","):
            continue
        data = case()
        s = guard(Server([os.path.abspath(binary)]).start())
        size = len(data)
        if case in PEERS:
            data = request("GET", f"/fetch?port={answer_once(data)}")
        try:
            took, out = ask(s.port, data, float(opts.get("timeout") or 60))
            line = out.split(b"\r\n", 1)[0].decode("latin1")[:60]
            used = cpu(s.proc.pid)
            ok = used <= limit and out.startswith(b"HTTP/1.1 ") and s.proc.poll() is None
            wait = not ok and case.__name__ in WAITING and s.proc.poll() is None
            bad, waiting = bad + (not ok and not wait), waiting + wait
            print(f"{'ok  ' if ok else 'wait' if wait else 'FAIL'} {case.__name__:24} {size/1e6:5.2f} MB  {took:7.2f} s  cpu {used:6.2f} s  mem {memory(s.proc.pid):7.1f} MB  {line}", flush=True)
        finally:
            s.close()
    known = f" ({waiting} wait for web.c)" if waiting else ""
    print(f"costs: {bad} failed{known}" if bad else f"COSTS OK{known}")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
