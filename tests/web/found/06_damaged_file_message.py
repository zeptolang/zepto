"""A damaged line in the data file stops the start (right), but the message does not say where:
"JSON: line 1, column 1: unexpected 'G'" names neither the file nor its line (it is the column in
that line). A damaged entry `[["Counter"]]` gives "index out of range [1] with length 1". SPEC (JSON):
"Wrong data fails with the place". The operator has to find the line by hand."""
from pathlib import Path
from found import Checks, compile_or_fixed, service, start, verdict
from webtest import Fail

prog = compile_or_fixed(service('''
table Counter { name: str unique, value: int = 0 }
route POST "/c/{name}" (name: str) -> int {
    let c = Counter.find(name=name) ?? Counter.add(name=name)
    c.value += 1
    return c.value
}
'''))
c = Checks("06")
for bad in [b"GARBAGE", b"\0" * 20, b'[["Counter"]]', b'[["Counter", {"id": 1, "name": 5}]]']:
    s = start(prog)
    for i in range(4): s.post(f"/c/x{i}")
    s.stop()
    f = max((p for p in Path(s.dir).rglob("*") if p.is_file()), key=lambda p: p.stat().st_size)
    lines = f.read_bytes().split(b"\n")
    f.write_bytes(b"\n".join(lines[:2] + [bad] + lines[2:]))
    try:
        s.start(); why = "it started"
        c(s.get("/c/x0").status == 200, f"{bad[:20]!r}: if it starts, it works", "")
    except Fail as e:
        why = str(e)
        c(f.name in why and "line 3" in why, f"{bad[:20]!r} in line 3: the message names the file and line 3", why[:200])
        c("index out of range" not in why, f"{bad[:20]!r}: no Go message", why[:200])
    s.close()
verdict(c)
