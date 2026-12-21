"""What one client may do to a service with its connections: `python3 tests/security/connections.py zepto [--binary] [--only=NAME,...] [--slow]`.

Every case is one misbehaving client on this machine. The service must refuse it, or carry it at little cost: LIMIT
seconds of CPU time and MEMORY megabytes, and it must still answer another client. --slow adds what takes minutes.
"""
import os, resource, socket, sys, threading, time
from costs import ask, build, cpu, guard, request, memory
from webtest import Server

LIMIT, MEMORY = 0.5, 80
HEAD = b"POST /raw HTTP/1.1\r\nHost: x\r\n"
CHUNKED = HEAD + b"Transfer-Encoding: chunked\r\n\r\n"


def connect(s):
    k = socket.create_connection(("127.0.0.1", s.port), 30)
    k.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    return k


def push(k, data, seconds=20):
    """Sends until everything is gone, the service closes, or it takes no more; returns the bytes sent."""
    k.settimeout(1.0)
    sent, until = 0, time.time() + seconds
    view = memoryview(data)
    while sent < len(data) and time.time() < until:
        try:
            sent += k.send(view[sent:sent + 65536])
        except socket.timeout:
            break
        except OSError:
            break
    return sent


def answer(k, seconds=3):
    k.settimeout(seconds)
    out = b""
    try:
        while b := k.recv(65536):
            out += b
            if b"\r\n\r\n" in out:
                break
    except OSError:
        pass
    return out[9:12].decode("latin1") or "none"


def drip(k, piece, times):
    """One small packet per millisecond: the service gets each of them alone."""
    for i in range(times):
        try:
            k.send(piece)
        except OSError:
            return
        time.sleep(0.001)


def tiny_after_long_line(s):
    """a first line of 900 KB, then its header lines byte by byte"""
    k = connect(s)
    push(k, b"GET /search?q=" + b"a" * 900_000 + b" HTTP/1.1\r\nHost: x\r\nX: ")
    drip(k, b"b", 2000)
    return k, None


def tiny_chunked_after_long_head(s):
    """a head of 900 KB, then a chunked body byte by byte"""
    k = connect(s)
    push(k, HEAD + b"X: " + b"a" * 900_000 + b"\r\nTransfer-Encoding: chunked\r\n\r\nffff\r\n")
    drip(k, b"b", 2000)
    return k, None


def one_byte_chunks(s):
    """a body of 1 MB in chunks of one byte"""
    k = connect(s)
    push(k, CHUNKED + b"1\r\na\r\n" * 990_000 + b"0\r\n\r\n")
    return k, "200"


def chunk_extensions(s):
    """100 MB of chunk extensions around a few bytes: refused after 16 KB, as 0.2.6 does"""
    k = connect(s)
    push(k, CHUNKED + (b"1;" + b"e" * 4000 + b"\r\na\r\n") * 25_000)
    return k, "400"


def trailers(s):
    """100 MB of header lines after the last chunk"""
    k = connect(s)
    push(k, CHUNKED + b"1\r\na\r\n0\r\n" + b"T: aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\r\n" * 1_000_000)
    return k, "400"


def bare_lf_in_chunks(s):
    """a line of a chunked body that ends with LF alone: other servers in front may see another request there"""
    k = connect(s)
    push(k, CHUNKED + b"1\na\r\n0\r\n\r\n")
    return k, "400"


def many_header_lines(s):
    """100,000 header lines, 431 in 0.2.6"""
    k = connect(s)
    push(k, HEAD + b"".join(b"A%x: b\r\n" % i for i in range(80_000)) + b"\r\n")
    return k, "431"


def pipelined_without_reading(s):
    """1,000 requests for 200 KB each, and the client reads none of the answers"""
    k = connect(s)
    k.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
    k.settimeout(0.2)
    for _ in range(1000):
        try:
            k.send(b"GET /big HTTP/1.1\r\nHost: x\r\n\r\n")
        except socket.timeout:
            break
        except OSError:
            break
        time.sleep(0.002)
    return k, None


def more_than_files(s):
    """more connections than the service may have files (limited to 64 here): it waits without burning time"""
    ks = []
    for _ in range(150):
        try:
            ks.append(connect(s))
        except OSError:
            break
    time.sleep(2)
    used = cpu(s.proc.pid)
    [k.close() for k in ks]
    time.sleep(0.3)
    return None, None, used


def soft_limit_of_files(s):
    """300 connections although the soft limit is 64: a service takes the hard limit, as programs of 0.2.6 do"""
    ks = [connect(s) for _ in range(300)]
    bad = 0
    for k in ks:
        push(k, request("GET", "/health"))
    for k in ks:
        bad += answer(k, 2) != "200"
        k.close()
        if bad > 3:
            break
    return None, None if bad == 0 else "some clients got no answer"


def slow_download(s):
    """a client that needs 150 s for one answer gets all of it"""
    k = connect(s)
    k.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
    k.sendall(request("GET", "/huge"))
    got, t = 0, time.time()
    k.settimeout(20)
    try:
        while b := k.recv(1 << 17):
            got += len(b)
            if time.time() - t < 150:
                time.sleep(150 / (30_000_000 / (1 << 17)))
    except OSError:
        pass
    print(f"     {got} bytes in {time.time() - t:.0f} s")
    return None, None if got > 30_000_000 else "the answer was cut"


CASES = [tiny_after_long_line, tiny_chunked_after_long_head, one_byte_chunks, chunk_extensions, trailers, bare_lf_in_chunks, many_header_lines,
         pipelined_without_reading, more_than_files, soft_limit_of_files]


def files(soft, hard):
    return lambda: resource.setrlimit(resource.RLIMIT_NOFILE, (soft, hard))


def main():
    opts = dict(a.lstrip("-").partition("=")[::2] for a in sys.argv[2:])
    binary = os.path.abspath(sys.argv[1] if opts.get("binary") is not None else build(os.path.abspath(sys.argv[1])))
    bad = 0
    for case in CASES + [slow_download] * ("slow" in opts):
        if opts.get("only") and case.__name__ not in opts["only"].split(","):
            continue
        limits = {more_than_files: "ulimit -n 64; ", soft_limit_of_files: "ulimit -S -n 64; "}.get(case, "")
        s = guard(Server(["sh", "-c", limits + 'exec "$0" "$@"', binary]).start())
        try:
            peak, stop = [0], threading.Event()

            def watch():
                while not stop.is_set():
                    peak[0] = max(peak[0], memory(s.proc.pid))
                    time.sleep(0.05)
            w = threading.Thread(target=watch)
            w.start()
            k, want, *used = case(s)
            said = answer(k) if k and want else ""
            used = used[0] if used else cpu(s.proc.pid)
            health = ask(s.port, request("GET", "/health"), 10)[1].endswith(b"ok")
            stop.set()
            w.join()
            wrong = [f"answered {said}, not {want}"] if k and want and said != want else [want] if want and not k else []
            most = MEMORY + 60 * (case is slow_download)  # the answer itself has 30 MB
            wrong += [f"{used:.2f} s of CPU"] * (used > LIMIT) + [f"{peak[0]:.0f} MB"] * (peak[0] > most) + ["no answer to others"] * (not health)
            bad += bool(wrong)
            print(f"{'FAIL' if wrong else 'ok  '} {case.__name__:30} {said:4} cpu {used:6.2f} s  mem {peak[0]:7.1f} MB  {'; '.join(wrong)}", flush=True)
            if k:
                k.close()
        finally:
            s.close()
    print(f"connections: {bad} failed" if bad else "CONNECTIONS OK")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
