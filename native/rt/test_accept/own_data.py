"""Data that a program stores and gets confirmed must be readable at the next start.   own_data.py REAL     in the container"""
import json, resource, shutil, subprocess, sys, tempfile
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
P = {"email": "a", "team": 1, "boss": None, "nick": None, "age": 1, "score": 0, "level": "Low", "tags": [], "by": {}, "addr": {"city": "x"}, "shape": "Dot", "js": None, "pos": [0, ""]}
first = [[{"k": "add", "t": "Team", "v": {"name": "t"}}, {"k": "add", "t": "Person", "v": P}]]
cases = {"a rule of a struct broken by row.addr.floor = 99": {"k": "nest", "t": "Person", "id": 1, "f": "floor", "x": 99}}
cases |= {f"Json nested {n} deep": {"k": "deep", "t": "Person", "id": 1, "n": n} for n in (9999, 10000, 30000, 1000000)}
for name, op in cases.items():
    for a in ([], ["arena"]):
        d = tempfile.mkdtemp()
        p = subprocess.run([sys.argv[1], "serve", d] + a, input="".join(json.dumps(x) + "\n" for x in first + [[op]]).encode(), capture_output=True)
        q = subprocess.run([sys.argv[1], "once", d], capture_output=True)
        print(f"{name}{' arena' if a else ''}: answers {[l[:40] for l in p.stdout.decode().split(chr(10))[1:3]]} ended {p.returncode}; next start: {q.returncode} {q.stderr.decode()[:200]!r}")
        shutil.rmtree(d)
