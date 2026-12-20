"""When a changing method of a row's list fails and the program catches the error
(`try { row.tags.pop() } catch e { ... }` on an empty list, or `remove` of a missing value), the row
drops out of the indexes: find() and all() by any column no longer see it, and a unique column
takes a second equal value. The duplicate is stored, so it survives a restart. SPEC: "T.find(...) ->
T? (the first row with these values)", "unique columns: a second equal value fails with 409"."""
from found import Checks, compile_or_fixed, service, start, verdict

prog = compile_or_fixed(service('''
table Item { name: str unique, group: int = 0, tags: [str] = [], counts: {str: int} = {} }

route POST "/items" (name: str = body) -> 201 Item { return Item.add(name=name) }
route GET "/by/{name}" (name: str) -> Item { return Item.find(name=name) ?? fail(404, "none") }
route GET "/group/{g}" (g: int) -> int { return len(Item.all(group=g)) }
route GET "/count" (name: str) -> int { return len([i for i in Item if i.name == name]) }

route POST "/try/{id}" (id: int, how: str) -> str {
    let i = Item.get(id)!
    try {
        if how == "pop" { i.tags.pop() }
        if how == "remove" { i.tags.remove("zz") }
        if how == "mappop" { i.counts.pop("zz") }
    } catch e {
        return "caught"
    }
    return "done"
}
'''))
c = Checks("13")
for k, how in enumerate(["pop", "remove", "mappop"]):
    s = start(prog)
    s.post("/items", json={"name": "a"})
    c(s.post(f"/try/1?how={how}").text == "caught", f"{how}: the error is caught", "")
    c(s.get("/by/a").status == 200, f"{how}: find(name=) still finds the row", s.get("/by/a").status)
    c(s.get("/group/0").text == "1", f"{how}: all(group=) still has the row", s.get("/group/0").text)
    a = s.post("/items", json={"name": "a"})
    c(a.status == 409, f"{how}: a second equal unique value is refused", a.status)
    s.restart()
    c(s.get("/count?name=a").text == "1", f"{how}: after a restart there is one row named a", s.get("/count?name=a").text)
    s.close()
verdict(c)
