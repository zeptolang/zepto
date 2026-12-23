"""The command line of zc, the compiler in lib/zepto beside the command `zepto`: wrong command lines end with the usage
and status 2, --target wins over ZEPTO_TARGET, the output has its default name, and `zc emit-ir` followed by `zc link`
writes the executable of `zc build`, which is the one of `zepto build`.

    python3 compiler/ir/tests/cli.py path/to/zepto          ends with ZC COMMAND LINE OK or FAILED"""
import os, shutil, subprocess, sys, tempfile

if len(sys.argv) != 2: sys.exit(__doc__)
zepto = os.path.abspath(sys.argv[1])
lib = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(zepto))), "lib", "zepto")
here = os.path.dirname(os.path.abspath(__file__))
d = tempfile.mkdtemp()
prog, folder, out = d + "/p.zepto", d + "/multi", d + "/out"
shutil.copyfile(here + "/_cases/json-defaults.zepto", prog)
shutil.copytree(here + "/../../../tests/native/multi", folder)
ok, bad = 0, 0

def check(cond, what):
    global ok, bad
    ok, bad = ok + bool(cond), bad + (not cond)
    if not cond: print("FAIL", what)

def run(cmd, *args, target=""):
    env = dict(os.environ, ZEPTO_RT=lib + "/rt_arm64.elf", ZEPTO_TARGET=target)
    r = subprocess.run([cmd] + list(args), capture_output=True, text=True, timeout=60, env=env, stdin=subprocess.DEVNULL)
    return r.returncode, r.stderr

def zc(*args, target=""): return run(lib + "/zc", *args, target=target)

def same(what, r, a, b):
    check(r[0] == 0 and os.path.exists(a) and open(a, "rb").read() == open(b, "rb").read(), "%s: status %d %s" % (what, r[0], r[1][:200]))
    if os.path.exists(a): os.remove(a)

try:
    zc("emit-ir", prog, "-o", d + "/ir")
    for args in ([], ["build"], ["emit-ir", prog], ["frob", prog], ["link", d + "/ir"], ["emit-ir", prog, "-o"], ["build", prog, prog],
                 ["emit-ir", prog, "-o", out, "--target"], ["build", prog, "-o", out, "--rt"]):
        code, err = zc(*args)
        check(code == 2 and err.startswith("usage: zc "), "zc %s: status %d %s" % (" ".join(args), code, err[:200]))
    want = {}
    for target, other in (("linux/arm64", "darwin/arm64"), ("darwin/arm64", "linux/arm64")):
        want[target] = d + "/want-" + target[:5]
        code, err = run(zepto, "build", "--target", target, prog, "-o", want[target])
        check(code == 0, "zepto build --target %s: status %d %s" % (target, code, err[:200]))
        same("zc build --target " + target, zc("build", prog, "--target", target, "-o", out, target=other), out, want[target])
        r = zc("emit-ir", prog, "--target", target, "-o", d + "/ir")
        same("zc link for " + target, zc("link", d + "/ir", "-o", out) if r[0] == 0 else r, out, want[target])
    check(open(want["linux/arm64"], "rb").read() != open(want["darwin/arm64"], "rb").read(), "the two systems have the same executable")
    same("zc build p.zepto without -o", zc("build", prog, target="linux/arm64"), d + "/p", want["linux/arm64"])
    run(zepto, "build", "--target", "linux/arm64", folder, "-o", d + "/want-multi")
    same("zc build multi without -o", zc("build", folder, target="linux/arm64"), folder + "/multi", d + "/want-multi")
finally:
    shutil.rmtree(d, ignore_errors=True)
print("zc command line: %d right, %d wrong" % (ok, bad))
print("ZC COMMAND LINE FAILED" if bad else "ZC COMMAND LINE OK")
sys.exit(1 if bad else 0)
