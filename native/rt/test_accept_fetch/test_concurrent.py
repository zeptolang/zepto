"""1,000 concurrent in-flight fetches acceptance test (Linux container recommended).

Verifies:
- 1,000 simultaneous fetches waiting at once
- 64 fixed arenas + heap fallback for routes 65..1000 (wait.h DECISION #2)
- Mixed workload: normal 2-round Content-Length & chunked routes + mid-wait timeouts + mid-wait NET_STOP
- Arena isolation (wiped fixed arenas do not corrupt other paused routes)
- Connection pool safety under concurrency (pooled <= 100)
- Zero leaked fds after pool drain
- Stack high-water mark
"""
import asyncio, resource, subprocess, sys

CACHE = {}


def mk_token(i, salt, n):
    k = (i, salt, n)
    if k not in CACHE:
        x = (i * 2654435761 + salt) & 0xffffffff
        out = bytearray(n)
        for j in range(n):
            x = (x * 1103515245 + 12345) & 0xffffffff
            out[j] = 97 + (x >> 16) % 26
        CACHE[k] = bytes(out)
    return CACHE[k]


async def serve(r, w):
    try:
        while True:
            head = await r.readuntil(b"\r\n\r\n")
            first = head.split(b"\r\n", 1)[0].split(b" ")[1].decode()
            parts = first.strip("/").split("/")
            if parts[0] == "hang":
                await asyncio.sleep(30)
                return
            rid, rnd, size = int(parts[1]), int(parts[2]), int(parts[3])
            cl = int(head.split(b"Content-Length: ")[1].split(b"\r\n")[0])
            body = await r.readexactly(cl)
            tok = head.split(b"X-Token: ")[1].split(b"\r\n")[0]
            assert body == tok == mk_token(rid, 99, 256)
            resp_body = mk_token(rid, rnd, size)
            keep = rid % 3 != 0
            conn_hdr = b"" if keep else b"Connection: close\r\n"
            if rid % 2 == 0:
                msg = (
                    b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\n"
                    + conn_hdr
                    + b"X-Echo: " + tok + b"\r\n"
                    + b"Content-Length: %d\r\n\r\n" % size
                    + resp_body
                )
            else:
                msg = (
                    b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\n"
                    + conn_hdr
                    + b"X-Echo: " + tok + b"\r\n"
                    + b"Transfer-Encoding: chunked\r\n\r\n"
                    + b"%x\r\n" % size + resp_body + b"\r\n0\r\n\r\n"
                )
            # Split into 3 timed segments so all 1,000 routes overlap in-flight!
            c1, c2 = 30, len(msg) // 2
            for seg in (msg[:c1], msg[c1:c2], msg[c2:]):
                await asyncio.sleep(0.25)
                w.write(seg)
                await w.drain()
            if not keep:
                return
    except (ConnectionError, asyncio.IncompleteReadError, asyncio.CancelledError):
        pass
    finally:
        w.close()


async def main():
    harness = sys.argv[1]
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    resource.setrlimit(resource.RLIMIT_NOFILE, (min(hard, 10240) if hard > 0 else 10240, hard))
    # Precompute expected bodies
    for rid in range(1000):
        mk_token(rid, 99, 256)
        for rnd in (0, 1):
            mk_token(rid, rnd, 32 + (rid * 73 + rnd * 19) % 4096)

    servers = [await asyncio.start_server(serve, "127.0.0.1", 0, backlog=128) for _ in range(20)]
    ports = ",".join(str(s.sockets[0].getsockname()[1]) for s in servers)
    bad = False
    for label, total, n_to, n_stop in [
        ("1000-pure-concurrent", 1000, 0, 0),
        ("1000-mixed-timeout-stop", 1000, 150, 150),
    ]:
        p = await asyncio.create_subprocess_exec(
            harness, "concurrent", ports, str(total), str(n_to), str(n_stop),
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        out, _ = await p.communicate()
        text = out.decode(errors="replace")
        print(f"== {label}")
        print(text.strip())
        if p.returncode != 0 or f"good={total}/{total}" not in text or "fd_delta_after=0" not in text:
            bad = True
    for s in servers:
        s.close()
    print("CONCURRENT FAILED" if bad else "CONCURRENT OK")
    sys.exit(1 if bad else 0)


asyncio.run(main())
