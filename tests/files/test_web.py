"""A service of several files works like one of a single file, and the log of a route that fails
names each file by its path inside the folder."""
import os, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "web"))
from webtest import Server
s = Server([os.path.abspath(sys.argv[1])]).start()
r = s.post("/notes", json={"text": "tea and cake"}); assert r.status == 201 and r.json() == {"id": 1, "text": "tea and cake"}, r.text
r = s.get("/notes/1/word/2"); assert r.status == 200 and "cake" in r.text, r.text
r = s.get("/notes/1/word/7"); assert r.status == 500, r.status
log = s.output()
assert "GET /notes/1/word/7: index out of range [7] with length 3\n    at api/words.zepto:2\n    at api/notes.zepto:10\n" in log, log
s.close(); print("a failing route names api/words.zepto and api/notes.zepto")
