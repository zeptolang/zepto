"""Web services on x86-64 against ARM64: tests/native/webdiff.py with both builds from the same zepto, the one for x86-64
in place of the frozen reference. On the Mac (clang, and ld.lld or ZEPTO_LLD), from the working copy:

    python3 native/x86/web.py path/to/zepto [--random N] [--seed S] SERVICE.zepto...

The two builds for Linux are made here; they run in the container, x86-64 there through the emulator of its kernel."""
import os, shutil, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(here + "/../..")
sys.path.insert(0, root + "/tests/native")
import webdiff

t = root + "/build/x86-web"
name = lambda svc: os.path.basename(svc)[:-6]

def build_both(zepto, svc, d):
    shutil.copy("%s/%s.amd64" % (t, name(svc)), d + "/ref")
    shutil.copy("%s/%s.arm64" % (t, name(svc)), d + "/nat")
    return True

def main():
    a = [os.path.abspath(x) if x.endswith(".zepto") else x for x in sys.argv[1:]]
    if "--built" not in a:
        services = [x for x in a if x.endswith(".zepto")]
        if not services: sys.exit(__doc__)
        shutil.rmtree(t, ignore_errors=True)
        os.makedirs(t)
        for s in services:
            for p in ("arm64", "amd64"):
                subprocess.run([a[0], "build", "--target", "linux/" + p, s, "-o", "%s/%s.%s" % (t, name(s), p)], check=True)
        sys.exit(subprocess.run([root + "/../bin/heavy", "python3", "native/x86/web.py", "--built"] + a, cwd=root).returncode)
    webdiff.build_both = build_both
    sys.argv = ["webdiff.py"] + [x for x in a if x != "--built"]
    webdiff.main()

main()
