"""Many fetches at once from routes on stacks of their own (harness many), against a slow server here.

    python3 many.py HARNESS [SLOW QUICK]      default: 1000 slow routes at once; then 200 slow ones while 3000 quick ones come and go

Every route has an arena that is wiped when it ends. A slow route fetches twice with 1.2 s of waiting each,
in four places of the answer; a quick one once, 0 to 19 ms. The harness checks every byte of the answers and of
what the routes held before they waited. The last line is MANY OK or MANY FAILED."""
import asyncio, resource, subprocess, sys, time

CACHE = {}
def text(i, part, n):
    k = (i, part, n)
    if k not in CACHE:
        x, out = (i * 2654435761 + part) & 0xffffffff, bytearray(n)
        for j in range(n):
            x = (x * 1103515245 + 12345) & 0xffffffff
            out[j] = 97 + (x >> 16) % 26
        CACHE[k] = bytes(out)
    return CACHE[k]

async def serve(r, w):
    keep = True
    try:
        while keep:    # two of three connections go on, the others are closed without a word
            head = await r.readuntil(b"\r\n\r\n")
            n = int(head.split(b"Content-Length: ")[1].split(b"\r\n")[0])
            sent = await r.readexactly(n)
            check = head.split(b"X-Check: ")[1].split(b"\r\n")[0]
            i, part, size, ms = [int(x) for x in head.split(b" ")[1].split(b"/")[1:]]
            assert sent == check == text(i, 7, 300)
            keep = i % 3 > 0
            b = text(i, part, size)
            a = b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nX-Echo: " + check + (b"\r\nContent-Length: %d\r\n\r\n" % size + b if i % 2 else b"\r\nTransfer-Encoding: chunked\r\n\r\n%x\r\n" % size + b + b"\r\n0\r\n\r\n")
            cuts = [0, 40, 200, len(a) - size // 2 - 8, len(a)] if ms >= 1000 else [0, len(a)]
            for s, e in zip(cuts, cuts[1:]):
                await asyncio.sleep(ms / 1000 / (len(cuts) - 1))
                w.write(a[s:e])
                await w.drain()
    except (ConnectionError, asyncio.IncompleteReadError): pass
    finally: w.close()

async def main():
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)    # 1,000 connections at once need more than 1,024 descriptors
    resource.setrlimit(resource.RLIMIT_NOFILE, (min(hard, 10240) if hard > 0 else 10240, hard))
    # macOS keeps at most 128 new connections waiting for one listener and resets the others: so 20 listeners
    ss = [await asyncio.start_server(serve, "127.0.0.1", 0, backlog=128) for _ in range(20)]
    ports = ",".join(str(s.sockets[0].getsockname()[1]) for s in ss)
    runs = [(int(sys.argv[2]), int(sys.argv[3]))] if len(sys.argv) > 3 else [(1000, 0), (200, 3000)]
    for slow, quick in runs:    # what the answers will be, before the clock runs
        for i in range(slow + quick):
            text(i, 7, 300)
            for part in (0, 1) if i < slow else (0,): text(i, part, 10 + i * 37 % 9000)
    bad = False
    for slow, quick in runs:
        p = await asyncio.create_subprocess_exec(sys.argv[1], "many", ports, str(slow), str(quick), stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out, _ = await p.communicate()
        print(out.decode()[-3000:], end="")
        bad = bad or p.returncode != 0
    sys.exit(bad)

asyncio.run(main())
