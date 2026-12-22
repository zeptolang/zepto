"""`zepto backup DATA DEST` copies into a folder on which a service is running, if its tables.jsonl was moved away meanwhile:
only the lock of the folder tells then, and the command cannot ask for it. Zepto 0.2.6 refused: exit code 2, "a service is
running on DEST". With tables.jsonl in its place the copy is refused, as always (test_backup.py)."""
import os, shutil, subprocess, tempfile
from found import Checks, compile_or_fixed, service, start, verdict, zepto

prog = compile_or_fixed(service('table Note { text: str }\nroute POST "/notes" (text: str) -> 201 Note { return Note.add(text=text) }'))
c, s, held, work = Checks("17"), start(prog), start(prog), tempfile.mkdtemp()
c(s.post("/notes?text=copied").status == 201 and held.post("/notes?text=held").status == 201, "a row in each service")
s.stop()
os.rename(held.dir + "/tables.jsonl", work + "/moved")      # only the lock is left to tell
r = subprocess.run([os.path.abspath(zepto()), "backup", s.dir, held.dir], capture_output=True, text=True)
c(r.returncode == 2 and "a service is running on" in r.stderr, "a copy into a folder that a service holds is refused", (r.returncode, r.stdout + r.stderr))
c(not os.path.exists(held.dir + "/tables.jsonl"), "and nothing is written there")
s.close(); held.close(); shutil.rmtree(work, ignore_errors=True)
verdict(c)
