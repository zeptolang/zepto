"""The differential test of diff.py on macOS, run on a Mac with Apple Silicon from the working copy:

    python3 tests/native/macos_diff.py build/zepto build/zepto-next PROGRAM.zepto...

Both compilers are Linux executables of the dev container (bin/dx). In the container each program is
built twice for darwin/arm64: through Go by the reference (GOOS=darwin) and natively (ZEPTO_TARGET);
both are run here on the Mac, in an empty folder of their own, with the .in file next to the
program as input. stdout, the exit status and the runtime error with its `at` lines must agree.
The last line is MACOS DIFF OK or MACOS DIFF FAILED."""
import os, re, shlex, shutil, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
def find_dx():
    """bin/dx of the night's folder: $ZEPTO_DX, else the nearest bin/dx above this clone, wherever it lies."""
    if os.environ.get("ZEPTO_DX"): return os.environ["ZEPTO_DX"]
    d = here
    while os.path.dirname(d) != d:
        if os.path.isfile(os.path.join(d, "bin", "dx")) and not os.path.isfile(os.path.join(d, "go.mod")): return os.path.join(d, "bin", "dx")
        d = os.path.dirname(d)
    sys.exit("no bin/dx above %s; set ZEPTO_DX" % here)

def run(exe, data):
    cwd = tempfile.mkdtemp()
    try:
        p = subprocess.run([exe], input=data, capture_output=True, timeout=60, cwd=cwd)
    except subprocess.TimeoutExpired:
        return None
    finally:
        shutil.rmtree(cwd, ignore_errors=True)
    err = p.stderr.decode("utf-8", "replace")
    m = re.search(r"^runtime error: .*", err, re.M | re.S)
    return [p.stdout.decode("utf-8", "replace"), p.returncode, m.group(0) if m else ""]

def main():
    if len(sys.argv) < 4: sys.exit(__doc__)
    zepto, ref, progs = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), sys.argv[3:]
    top = tempfile.mkdtemp(dir=os.path.dirname(zepto))
    bad = same = refused = 0
    try:
        for k, prog in enumerate(progs):
            # a folder of its own for every program: macOS remembers the signature of a file it ran,
            # and kills a new program written over it
            t = os.path.join(top, str(k))
            os.mkdir(t)
            src = "p"  # a folder is one program, as for zepto build DIR
            if os.path.isdir(prog): shutil.copytree(prog, os.path.join(t, src))
            else: src = "p.zepto"; shutil.copy(prog, os.path.join(t, src))
            build = ("cd %s && ZEPTO_TARGET=darwin/arm64 %s build --native " + src + " -o nat; echo native $?; "
                     "GOOS=darwin GOARCH=arm64 %s build " + src + " -o ref >/dev/null 2>&1; echo ref $?") % (shlex.quote(t), shlex.quote(zepto), shlex.quote(ref))
            out = subprocess.run([find_dx(), "sh", "-c", build], capture_output=True, text=True, cwd=t).stdout
            codes = dict(l.split() for l in out.splitlines() if l.startswith(("native ", "ref ")))
            if codes.get("native") in ("1", "4"):
                refused += 1
                print("refused or unsupported (%s): %s" % (codes.get("native"), prog))
                continue
            if codes.get("native") != "0" or codes.get("ref") != "0":
                print("DIFFERENT %s: a build failed: %s" % (prog, out.strip()))
                bad += 1
                continue
            base = os.path.splitext(prog)[0]
            data = open(base + ".in", "rb").read() if os.path.exists(base + ".in") else b""
            want, got = run(os.path.join(t, "ref"), data), run(os.path.join(t, "nat"), data)
            if want == got:
                same += 1
                continue
            bad += 1
            print("DIFFERENT %s" % prog)
            for name, w, g in zip(["stdout", "exit status", "error"], want or [None] * 3, got or [None] * 3):
                if w != g:
                    wl, gl = str(w).split("\n"), str(g).split("\n")
                    for i, (a, b) in enumerate(zip(wl + [None] * len(gl), gl + [None] * len(wl))):
                        if a != b:
                            print("  %s line %d: reference %r, native %r" % (name, i + 1, a, b))
                            break
    finally:
        shutil.rmtree(top, ignore_errors=True)
    print("programs %d: same %d, different %d, refused or unsupported %d" % (len(progs), same, bad, refused))
    print("MACOS DIFF OK" if bad == 0 else "MACOS DIFF FAILED")
    sys.exit(1 if bad else 0)

if __name__ == "__main__": main()
