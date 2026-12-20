"""When the disk is full in the middle of writing a change (simulated with the file size limit of the
process, RLIMIT_FSIZE), the route answers 500, which is right. But half of the line stays in the file,
and the next change, once there is space again, is written right after it, on the same line. The
service confirms that change (200), and at the next start it cannot read the file: it does not start
at all, and the confirmed change is lost. Expected: the service starts, with every confirmed change."""
import resource
from pathlib import Path
from found import Checks, compile_or_fixed, service, start, verdict
from webtest import Fail

prog = compile_or_fixed(service('''
table Counter { name: str unique, value: int = 0 }
route POST "/count" () -> int {
    let c = Counter.find(name="x") ?? Counter.add(name="x")
    c.value += 1
    return c.value
}
route GET "/value" () -> int { return (Counter.find(name="x") ?? fail(404, "none")).value }
'''))
c, s = Checks("14"), start(prog)
for _ in range(3): s.post("/count")
biggest = max((p for p in Path(s.dir).rglob("*") if p.is_file()), key=lambda p: p.stat().st_size)
resource.prlimit(s.proc.pid, resource.RLIMIT_FSIZE, (biggest.stat().st_size + 20, resource.RLIM_INFINITY))
full = s.post("/count")
c(full.status >= 500, "a change that cannot be stored is not confirmed", full.status)
resource.prlimit(s.proc.pid, resource.RLIMIT_FSIZE, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
again = s.post("/count")
confirmed = again.status == 200 and again.text
s.stop()
try:
    s.start()
    got = s.get("/value").text
    c(got == confirmed or (not confirmed and got == "3"), "after a restart, the confirmed value is there", (got, confirmed))
except Fail as e:
    c(False, "the service starts after the disk was full once", str(e)[-200:])
s.close()
verdict(c)
