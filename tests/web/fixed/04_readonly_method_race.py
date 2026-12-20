"""A GET route that calls a method of a struct inside a row (`b.parts[0].bump()`, where bump changes
self) is taken for read-only, so many of them run at the same time: Go's race detector reports data
races, increments are lost, and nothing is stored. SPEC: "Requests behave as if they ran one after
the other"."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "found"))
from found import Checks, compile_or_fixed, races, service, start, verdict

prog = compile_or_fixed(service('''
struct Part {
    name: str
    qty: int

    fn bump(self) { self.qty += 1 }
}

table Box { parts: [Part] = [] }

route POST "/boxes" () -> 201 Box { return Box.add(parts=[Part("a", 0)]) }
route GET "/boxes/{id}" (id: int) -> Box { return Box.get(id)! }

route GET "/boxes/{id}/bump" (id: int) -> int {
    let b = Box.get(id)!
    b.parts[0].bump()
    return b.parts[0].qty
}
'''), race=True)
c, s = Checks("04"), start(prog)
s.post("/boxes")
for _ in range(10):
    s.parallel([lambda: s.get("/boxes/1/bump").status for _ in range(30)])
qty = s.get("/boxes/1").json()["parts"][0]["qty"]
c(races(s) == 0, "no data race", f"{races(s)} DATA RACE reports")
c(qty == 300, "300 calls, 300 increments", qty)
s.restart()
c(s.get("/boxes/1").json()["parts"][0]["qty"] == qty, "the count survives a restart", s.get("/boxes/1").json())
s.close()
verdict(c)
