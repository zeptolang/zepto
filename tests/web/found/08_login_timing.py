"""The login of the example service in SPEC.md tells by its time whether a user name exists: a wrong
password costs one hash (about 10 ms), an unknown name almost nothing (0.1 ms). So anyone can find
out which names are registered. The test compiles the example from SPEC.md as it is, so it follows
changes of the example; a fix can be there (always check a hash) or in check_password."""
import re, statistics, time
from pathlib import Path
from found import Checks, compile_or_fixed, start, verdict

spec = (Path(__file__).resolve().parents[3] / "SPEC.md").read_text()
web = spec[spec.index("## Web services"):]
example = "\n".join(re.findall(r"^`\w+\.zepto`:\n```\n(.*?)^```$", web, re.S | re.M))  # its files as one
prog = compile_or_fixed(example)
c, s = Checks("08"), start(prog)
c(s.post("/register", json={"username": "alice", "password": "password1"}).status == 201, "register alice")


def median_ms(name):
    ts = []
    for _ in range(40):
        t = time.perf_counter()
        a = s.post("/login", json={"username": name, "password": "wrongpass1"})
        ts.append(time.perf_counter() - t)
    c(a.status == 401, f"login of {name} with a wrong password: 401", a.status)
    return statistics.median(ts) * 1000


known, unknown = median_ms("alice"), median_ms("nobody")
c(abs(known - unknown) < max(2.0, 0.3 * max(known, unknown)), "a wrong password and an unknown name take about the same time",
  f"known name {known:.2f} ms, unknown name {unknown:.2f} ms")
s.close()
verdict(c)
