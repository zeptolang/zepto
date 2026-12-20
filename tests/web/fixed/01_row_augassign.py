"""`row.tags += [x]` and `row.seen |= {x}` change the row in memory, but are neither undone when the
route fails nor stored: after a restart they are gone. SPEC: "changing a field is saved", "when a
route fails, all its changes to tables are undone"."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "found"))
from found import Checks, compile_or_fixed, service, start, verdict

prog = compile_or_fixed(service('''
table Box { tags: [str] = [], seen: {str} = set(), n: int = 0 }

route POST "/boxes" () -> 201 Box { return Box.add() }
route GET "/boxes/{id}" (id: int) -> Box { return Box.get(id)! }

route POST "/boxes/{id}/plus" (id: int, undo: bool = false) -> Box {
    let b = Box.get(id)!
    b.tags += ["plus"]
    b.seen |= {"plus"}
    if undo { fail(418, "undo") }
    return b
}
'''))
c, s = Checks("01"), start(prog)
s.post("/boxes")
a = s.post("/boxes/1/plus?undo=true")
c(a.status == 418, "the failing route answers 418", a.status)
got = s.get("/boxes/1").json()
c(got["tags"] == [] and got["seen"] == [], "a failed route leaves no `+=` / `|=` change", got)
s.post("/boxes")
s.post("/boxes/2/plus")
before = s.get("/boxes/2").json()
s.restart()
after = s.get("/boxes/2").json()
c(after == before and after["tags"] == ["plus"], "`+=` / `|=` on a row survive a restart", f"before {before}, after {after}")
s.close()
verdict(c)
