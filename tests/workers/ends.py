"""Nothing that a test has started may live longer than the test, however that ends: also after kill -9, or with a planted mistake whose
effect is just that nobody ends the readers.
    folder = ends.temp("workers-")      a new folder; when this process is gone, all processes that name it in their command line are ended, and it is removed"""
import os, shutil, signal, subprocess, sys, tempfile, time
kept = []

def temp(prefix):
    folder = tempfile.mkdtemp(prefix=prefix)
    # The other end of its input is open only here, so it closes with this process. A session of its own: who stops the test does not stop the guard.
    kept.append(subprocess.Popen([sys.executable, os.path.abspath(__file__), folder], stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True))
    return folder

def naming(folder):
    if sys.platform != "linux":
        rows = (x.split(None, 1) for x in subprocess.run(["ps", "-axwwo", "pid=,command="], capture_output=True, text=True, errors="replace").stdout.splitlines())
        return [int(x[0]) for x in rows if len(x) == 2 and folder in x[1] and int(x[0]) != os.getpid()]
    found = []
    for p in os.listdir("/proc"):
        try:
            if p.isdigit() and int(p) != os.getpid() and folder.encode() in open(f"/proc/{p}/cmdline", "rb").read(): found.append(int(p))
        except OSError: pass
    return found

if __name__ == "__main__":
    folder = sys.argv[1]
    if os.path.dirname(folder) != tempfile.gettempdir(): sys.exit("only for a folder that temp() has made")
    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP): signal.signal(s, signal.SIG_IGN)
    sys.stdin.read()
    calm = 0; end = time.time() + 20
    while calm < 3 and time.time() < end: # one of them may just be starting another one
        left = naming(folder); calm = 0 if left else calm + 1
        for p in left:
            try: os.kill(p, signal.SIGKILL)
            except OSError: pass
        time.sleep(.1)
    shutil.rmtree(folder, ignore_errors=True)
