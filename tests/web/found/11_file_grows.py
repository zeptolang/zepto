"""While the service runs, its data file grows with every change, also when the number of rows stays
the same: it is only made small again at the next start. One row changed 200,000 times takes about
10 MB; the long test (hunt_soak.py) measured 26 MB a minute with 300 rows. A service that runs a
week without a restart fills the disk, and at the restart it reads the whole file into memory first
(peak memory about twice the file). Expected: the data on disk stay within a fixed multiple of the
data in the tables plus a constant."""
import http.client, os, threading
from pathlib import Path
from found import Checks, compile_or_fixed, service, start, verdict

prog = compile_or_fixed(service('''
table Counter { name: str unique, value: int = 0 }
route POST "/count" () -> int {
    let c = Counter.find(name="x") ?? Counter.add(name="x")
    c.value += 1
    return c.value
}
'''))
c, s = Checks("11"), start(prog)
N = 200000


def hammer():
    h = http.client.HTTPConnection("127.0.0.1", s.port, timeout=30)
    for _ in range(N // 8):
        h.request("POST", "/count"); h.getresponse().read()


T = [threading.Thread(target=hammer) for _ in range(8)]
[t.start() for t in T]; [t.join() for t in T]
size = sum(p.stat().st_size for p in Path(s.dir).rglob("*") if p.is_file())
c(s.post("/count").text == str(N + 1), "all changes counted", s.post("/count").text)
c(size < 2 << 20, f"one row changed {N} times: the data directory stays under 2 MB while the service runs", f"{size / 2**20:.1f} MB")
s.close()
verdict(c)
