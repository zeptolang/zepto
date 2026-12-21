"""`zepto backup` and `zepto repair` write copies of the data that every user of the machine can read: mode 0644 in a
folder 0755, though the service keeps its file at 0600. Zepto 0.2.6 wrote 0600 in a folder 0700."""
import os, shutil, subprocess, tempfile
from found import Checks, compile_or_fixed, service, start, verdict, zepto

prog = compile_or_fixed(service('table Note { text: str }\nroute POST "/notes" (text: str) -> 201 Note { return Note.add(text=text) }'))
c, s, work = Checks("16"), start(prog), tempfile.mkdtemp()
c(s.post("/notes?text=private").status == 201, "a row is stored")
s.stop()
def private(path): return os.stat(path).st_mode & 0o077 == 0
def tool(*a): return subprocess.run([os.path.abspath(zepto()), *a], capture_output=True, text=True, umask=0o022)
c(private(s.dir + "/tables.jsonl"), "the file of the service is private")
r = tool("backup", s.dir, work + "/copy")
c(r.returncode == 0 and private(work + "/copy") and private(work + "/copy/tables.jsonl"), "a backup is private too", r.stderr)
with open(work + "/copy/tables.jsonl", "a") as f: f.write("not a line\n")
r = tool("repair", work + "/copy")
c(r.returncode == 0 and private(work + "/copy/tables.jsonl.repaired"), "the repaired copy is private too", r.stdout + r.stderr)
s.close(); shutil.rmtree(work, ignore_errors=True)
verdict(c)
