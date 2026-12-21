"""Shared parts of the hunt_*.py tests: building a service, counting checks, raw HTTP.

Every hunt_*.py is run as `python3 tests/web/hunt_X.py path/to/zepto [--quick] [options]`. It builds
the service it needs with that compiler, prints one line per failed check, and a summary line
`hunt_X: N checks, K failed`; the exit status is 1 if a check failed. The tests check promises of
SPEC.md ("Web services"), not details of the present runtime.
"""
import faulthandler
import atexit, os, resource, shutil, socket, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from webtest import Server, Response  # noqa: E402,F401

try:   # thousands of connections need more than the usual 1024 descriptors
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    resource.setrlimit(resource.RLIMIT_NOFILE, (min(hard, 65536), hard))
except (ValueError, OSError):
    pass

_tmp = tempfile.mkdtemp(prefix="hunt-")
atexit.register(shutil.rmtree, _tmp, True)


def hooks(switch=""):
    """The environment for `zepto build` that makes a program obey ZEPTO_TEST_FSYNC, ZEPTO_TEST_KILL and ZEPTO_TEST_CUT:
    ZEPTO_TEST_RT names the runtime made for it (tests/test_runtime.sh; through LLVM, for x86-64, an option is enough).
    None if there is none here, or if a switch that is needed is not in the source that LLVM compiles: the checks that
    need it are left out, and say so."""
    rt = os.environ.get("ZEPTO_TEST_RT")
    if not rt:
        print("left out: checks that need the runtime of tests/test_runtime.sh (ZEPTO_TEST_RT)")
        return None
    if rt == "-" and switch not in (HERE.parent.parent / "native/rt/journal.c").read_text():   # "-": through LLVM only
        print(f"left out: checks that need {switch}, which native/rt/journal.c does not have")
        return None
    return dict(os.environ, ZEPTO_RT=os.path.abspath(rt), ZEPTO_RT_FLAGS="-DZEPTO_RUNTIME_TESTS")


def build(zepto, source):
    """Compiles a .zepto file (path, or source text) and returns the path of the program."""
    if "\n" in str(source):
        src = Path(_tmp) / f"src{len(os.listdir(_tmp))}.zepto"
        src.write_text(source)
    else:
        src = Path(source) if Path(source).is_absolute() else HERE / source
    out = Path(_tmp) / (src.stem + str(len(os.listdir(_tmp))))
    r = subprocess.run([os.path.abspath(zepto), "build", str(src), "-o", str(out)], capture_output=True, text=True)
    if r.returncode != 0:
        raise BuildError(r.stderr or r.stdout)
    return str(out)


class BuildError(Exception):
    pass


class Checks:
    """Counts checks; a failed one is printed at once with what was seen."""
    def __init__(self, name):
        self.name, self.n, self.failed = name, 0, []

    def __call__(self, ok, what, seen=""):
        self.n += 1
        if not ok:
            self.failed.append(what)
            print(f"FAIL {what}" + (f": {str(seen)[:400]}" if seen != "" else ""), flush=True)
        return ok

    def done(self):
        print(f"{self.name}: {self.n} checks, {len(self.failed)} failed", flush=True)
        sys.exit(1 if self.failed else 0)


# a test that stands still for 25 minutes says where, and ends
faulthandler.dump_traceback_later(1500, exit=True)


def args():
    """The compiler, --quick, and other --name=value options."""
    a = sys.argv[1:]
    if not a or not os.path.exists(a[0]):
        sys.exit(f"usage: {sys.argv[0]} path/to/zepto [--quick] [--name=value ...]")
    opts = {}
    for x in a[1:]:
        k, _, v = x.lstrip("-").partition("=")
        opts[k] = v or True
    return a[0], opts


class HServer(Server):
    """webtest.Server with a log file of its own: several servers may run in one thread."""
    def __init__(self, cmd):
        self.cmd, self.dir = cmd, tempfile.mkdtemp(prefix="web-")
        self.log = tempfile.NamedTemporaryFile("w+", prefix="weblog-", delete=False)
        self.proc = None


def start(binary):
    return HServer([os.path.abspath(binary)]).start()


def raw(port, data, timeout=5, wait_close=True):
    """Sends bytes and returns what comes back until the server closes or the time is up."""
    out = b""
    try:
        with socket.create_connection(("127.0.0.1", port), timeout) as k:
            k.sendall(data)
            while chunk := k.recv(65536):
                out += chunk
                if not wait_close and b"\r\n\r\n" in out:
                    break
    except OSError:
        pass
    return out


def status_of(answer: bytes) -> int:
    """The status of the first answer in raw bytes, 0 if there is none."""
    try:
        return int(answer.split(b" ", 2)[1]) if answer.startswith(b"HTTP/") else 0
    except (IndexError, ValueError):
        return 0


def log_text(server):
    server.log.flush(); server.log.seek(0)
    return server.log.read()


def health_time(server, n=5, timeout=30):
    """The longest of n GET /health, in seconds; inf if one of them did not answer 200."""
    worst = 0.0
    for _ in range(n):
        t = time.time()
        if server.get("/health", timeout=timeout).status != 200:
            return float("inf")
        worst = max(worst, time.time() - t)
    return worst
