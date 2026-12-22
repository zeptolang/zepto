"""The frozen reference of the differential tests: Zepto 0.2.6, the last compiler written in Go. The environment variable
ZEPTO_REF names it; a test that needs it and does not find it says so and ends with status 2. It is a program for Linux
on ARM64 and builds with the Go toolchain. On a Mac it therefore runs in the dev container (bin/dx above this checkout,
or ZEPTO_DX) and builds for macOS there; the container sees the files of this checkout only, so the tests work in build/."""
import os, re, subprocess, sys, tempfile

root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MAC = sys.platform == "darwin"

def path():
    ref = os.environ.get("ZEPTO_REF", "")
    if not os.path.isfile(ref):
        print("no reference: ZEPTO_REF must name the program of Zepto 0.2.6 (it is %r)" % ref, file=sys.stderr)
        sys.exit(2)
    return os.path.abspath(ref)

def find_dx():
    d = root
    while not os.environ.get("ZEPTO_DX"):
        if os.path.isfile(os.path.join(d, "bin", "dx")): return os.path.join(d, "bin", "dx")
        if os.path.dirname(d) == d: sys.exit("no bin/dx above %s to run the reference in: set ZEPTO_DX" % root)
        d = os.path.dirname(d)
    return os.environ["ZEPTO_DX"]

def run(args, cwd=None, env={}, timeout=300):
    """Runs the reference with these arguments, and with env besides the variables of its environment."""
    cmd = ([find_dx()] if MAC else []) + ["env"] + ["%s=%s" % kv for kv in env.items()] + [path()] + args
    return subprocess.run(cmd, cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True, timeout=timeout)

def build(src, out, env={}, timeout=300):
    """Builds a program with the reference for the system of this machine."""
    return run(["build", src, "-o", out], env=dict(env, GOOS="darwin", GOARCH="arm64") if MAC else env, timeout=timeout)

def both(zepto, src, nat, ref, may_refuse=False):
    """Builds a program with the compiler under test (nat) and with the reference (ref); the test ends if it cannot.
    False if may_refuse and both refuse the program with the same status and text."""
    new, old = subprocess.run([zepto, "build", src, "-o", nat], capture_output=True), build(src, ref)
    if may_refuse and new.returncode and (new.returncode, new.stderr) == (old.returncode, old.stderr): return False
    for who, r in ((zepto, new), ("the reference", old)):
        if r.returncode != 0: sys.exit("FAILED: %s does not build %s\n%s" % (who, src, r.stderr.decode("utf-8", "replace")))
    return True

def temp():
    """A new folder in build/, which the reference sees too."""
    os.makedirs(os.path.join(root, "build"), exist_ok=True)
    return tempfile.mkdtemp(prefix="test-", dir=os.path.join(root, "build"))

def service(text):
    """The source of a service with a port of its own (bytes): port and data folder come from its arguments instead, so
    that two of them can run at the same time, and one without arguments ends where it would begin to serve."""
    return re.sub(rb'\bserve\(port=[0-9][0-9 +]*, data="[^"\n]*"', b"serve(port=int(args()[0]), data=args()[1]", text)
