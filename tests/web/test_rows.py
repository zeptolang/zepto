"""Parts of rows (tests/web/rows.zepto): changes through the row are stored and undone with the route,
and what is read out of a row is a copy."""
import os, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from webtest import Server
s = Server([os.path.abspath(sys.argv[1])]).start()
new = s.post("/boxes").json()
assert s.post("/boxes/1/change?undo=true").status == 418
assert s.get("/boxes/1").json() == new, "a failed route leaves a change in a part of the row"
want = {"id": 1, "parts": [{"name": "a", "qty": 2, "tags": []}, {"name": "b", "qty": 0, "tags": ["x"]}],
        "by": {"a": {"name": "a", "qty": 1, "tags": []}}, "one": {"name": "one", "qty": 1, "tags": []},
        "grid": [[7, 1]], "tags": ["t"], "seen": ["s"]}
assert s.post("/boxes/1/change").json() == want
r = s.post("/boxes/1/copies").json()
assert r == ["A x2", "B x0", "a x102", "a x100", "x", "copy", "3"], r
assert s.get("/boxes/1").json() == want, "changing a copy changed the row"
assert s.get("/boxes/1/labels").json() == ["a x2", "one x1", "x"]
size = os.path.getsize(s.dir + "/tables.jsonl")
for _ in range(20): s.get("/boxes/1/labels"); s.post("/boxes/1/copies")
assert os.path.getsize(s.dir + "/tables.jsonl") == size, "routes that only look wrote to the file"
want["parts"][1]["qty"] = 5; want["parts"].append({"name": "c", "qty": 1, "tags": []})
assert s.post("/boxes/1/back").json() == want
assert s.post("/boxes/1/methods?undo=true").status == 418
assert s.get("/boxes/1").json() == want, "a failed route leaves what a method changed through another method"
want["parts"][0]["qty"] += 2; want["parts"][1]["tags"].append("m")
assert s.post("/boxes/1/methods").json() == want
size = os.path.getsize(s.dir + "/tables.jsonl")
assert s.post("/boxes/1/handed").status == 200
assert s.get("/boxes/1").json() == want, "what a built-in function made of a part of the row was not a copy"
assert os.path.getsize(s.dir + "/tables.jsonl") == size, "changing copies wrote to the file"
want["tags"].append("w")
assert s.post("/boxes/1/given").json() == want
s.restart()
assert s.get("/boxes/1").json() == want, "the changes did not survive a restart"
s.close(); print("parts of rows: changes are stored and undone, copies are copies")
