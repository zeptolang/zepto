"""After many changes of few rows the file is written anew, with the same data and without reusing ids.
Since 0.2 that happens while the service runs (2500 changes of three rows would be 224632 bytes), not only at a start."""
import os, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from webtest import Server
s = Server([os.path.abspath(sys.argv[1])]).start()
for n in "abc": s.post("/items", json={"name": n, "tags": ["x"]})
for _ in range(2500): s.post("/inc/2")
s.delete("/items/3")
f, before = s.dir + "/tables.jsonl", s.get("/items").json(); a = os.path.getsize(f)
assert a < 224632 / 4, a
s.restart(); b = os.path.getsize(f)
assert s.get("/items").json() == before and b <= a, (a, b)
assert s.post("/items", json={"name": "d"}).json()["id"] == 4
s.restart(); assert [i["id"] for i in s.get("/items").json()] == [1, 2, 4]
print(f"compacted while running: {a} bytes instead of 224632, {b} after a restart"); s.close()
