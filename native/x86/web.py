"""Web services on x86-64 against ARM64: tests/native/webdiff.py with two C builds in place of the Go and the native one.
On the Mac, from the working copy:

    python3 native/x86/web.py ZEPTO [--linux] [--random N] [--seed S] SERVICE.zepto...

ZEPTO is a compiler for the container that knows ZEPTO_C (branch release). --linux: the Linux builds, in the container."""
import os, shutil, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(here + "/../..")
sys.path.insert(0, root + "/tests/native")
import webdiff

t = root + "/build/x86-web"
name = lambda svc: os.path.basename(svc)[:-6]

def build_both(zepto, ref, svc, d):
    shutil.copy("%s/%s.arm64" % (t, name(svc)), d + "/ref")
    shutil.copy("%s/%s.x86-64" % (t, name(svc)), d + "/nat")

def main():
    a = sys.argv[1:]
    if "--built" not in a:
        linux = "--linux" in a
        dx = root + "/../bin/dx"
        services = [x for x in a if x.endswith(".zepto")]
        shutil.rmtree(t, ignore_errors=True)
        os.makedirs(t)
        targets = {"arm64": "aarch64-linux-gnu", "x86-64": "x86_64-linux-gnu"} if linux else {"arm64": "arm64-apple-darwin", "x86-64": "x86_64-apple-darwin"}
        for g in targets.values(): subprocess.run(["sh", here + "/rtlib.sh", g, "%s/%s.a" % (t, g)], check=True)
        for s in services:
            c = "%s/%s.c" % (t, name(s))
            subprocess.run([dx, "env", "ZEPTO_C=" + c, os.path.abspath(a[0]), "build", "--native", os.path.abspath(s), "-o", t + "/elf"], cwd=root, check=True)
            for p, g in targets.items():
                subprocess.run(["sh", here + "/link.sh", g, "%s/%s.a" % (t, g), c, "%s/%s.%s" % (t, name(s), p)], check=True)
        if linux:
            sys.exit(subprocess.run([root + "/../bin/heavy", "python3", "native/x86/web.py", "--built"] + [x for x in a if x != "--linux"], cwd=root).returncode)
    webdiff.build_both = build_both
    sys.argv = ["webdiff.py"] + [x for x in a if x != "--built"]
    webdiff.main()

main()
