"""Endless or very deep recursion in one route kills the whole service: Go's stack overflow is a fatal
error that no recover() catches. Here a client makes a comment its own parent, and a page that
counts the depth of a thread recurses forever. SPEC: runtime errors are errors like the others (a
route answers 500 and the service goes on); "no 500 and no crash from input" is the promise of the
night plan. Python stops at depth 1000 with RecursionError."""
from found import Checks, compile_or_fixed, service, start, verdict

prog = compile_or_fixed(service('''
table Comment { text: str, parent: int? }

fn depth(c: Comment) -> int {
    if c.parent == none { return 0 }
    let p = Comment.get(c.parent!) ?? fail(404, "no parent")
    return 1 + depth(p)
}

route POST "/comments" (text: str = body, parent: int? = body) -> 201 Comment {
    return Comment.add(text=text, parent=parent)
}
route PATCH "/comments/{id}" (id: int, parent: int = body) -> Comment {
    let c = Comment.get(id) ?? fail(404, "no such comment")
    c.parent = parent
    return c
}
route GET "/comments/{id}/depth" (id: int) -> int {
    return depth(Comment.get(id) ?? fail(404, "no such comment"))
}
'''))
c, s = Checks("05"), start(prog)
s.post("/comments", json={"text": "a"}); s.post("/comments", json={"text": "b", "parent": 1})
c(s.get("/comments/2/depth").text == "1", "depth of a reply is 1", s.get("/comments/2/depth").text)
s.patch("/comments/1", json={"parent": 2})          # now 1 -> 2 -> 1 -> ...
a = s.get("/comments/1/depth", timeout=60)
c(a.status in (400, 409, 500, 508), "endless recursion is answered with an error", a.status)
alive = s.proc.poll() is None
c(alive, "the service is still running", f"exit status {s.proc.poll()}; {s.output()[:200]!r}")
if alive:
    c(s.get("/health").status == 200, "and answers", "")
s.close()
verdict(c)
