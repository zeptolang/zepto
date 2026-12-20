"""Changing a field of a struct that sits in a list of a row (`row.parts[0].qty += 1`) changes memory
only: it is not undone when the route fails, and not stored, so a restart loses it."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "found"))
from found import Checks, compile_or_fixed, service, start, verdict

prog = compile_or_fixed(service('''
struct Part { name: str, qty: int }
table Box { parts: [Part] = [], by: {str: Part} = {} }

route POST "/boxes" () -> 201 Box { return Box.add(parts=[Part("a", 0)], by={"a": Part("a", 0)}) }
route GET "/boxes/{id}" (id: int) -> Box { return Box.get(id)! }

route POST "/boxes/{id}/part" (id: int, undo: bool = false) -> Box {
    let b = Box.get(id)!
    b.parts[0].qty += 1
    b.by["a"].qty = b.by["a"].qty + 1
    if undo { fail(418, "undo") }
    return b
}
'''))
c, s = Checks("02"), start(prog)
s.post("/boxes")
s.post("/boxes/1/part?undo=true")
got = s.get("/boxes/1").json()
c(got["parts"][0]["qty"] == 0 and got["by"]["a"]["qty"] == 0, "a failed route leaves no change in a struct inside a row", got)
s.post("/boxes"); s.post("/boxes/2/part"); s.post("/boxes/2/part")
before = s.get("/boxes/2").json()
s.restart()
after = s.get("/boxes/2").json()
c(after == before and after["parts"][0]["qty"] == 2, "the change survives a restart", f"before {before}, after {after}")
s.close()
verdict(c)
