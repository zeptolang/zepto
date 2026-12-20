"""A list of a row passed to a function (`heappush(row.heap, x)`, or an own `fn push(xs: [int])`) is
silently not changed: the call works on a copy, and the route answers as if it had worked. SPEC:
"passing [a list] does not copy it"; only `let t = row.tags` is a copy. Either the row changes (and
is stored), or the compiler should refuse the call."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "found"))
from found import Checks, compile_or_fixed, service, start, verdict

prog = compile_or_fixed(service('''
table Box { heap: [int] = [], tags: [str] = [] }

fn tag(xs: [str], t: str) { xs.append(t) }

route POST "/boxes" () -> 201 Box { return Box.add() }
route GET "/boxes/{id}" (id: int) -> Box { return Box.get(id)! }

route POST "/boxes/{id}/push" (id: int, x: int) -> Box {
    let b = Box.get(id)!
    heappush(b.heap, x)
    tag(b.tags, "t")
    return b
}
'''))
c, s = Checks("03"), start(prog)
s.post("/boxes")
a = s.post("/boxes/1/push?x=5").json()
c(a["heap"] == [5], "heappush(row.heap, 5) changes the row", a)
c(a["tags"] == ["t"], "a function that appends to row.tags changes the row", a)
s.restart()
got = s.get("/boxes/1").json()
c(got["heap"] == [5] and got["tags"] == ["t"], "and the change is stored", got)
s.close()
verdict(c)
