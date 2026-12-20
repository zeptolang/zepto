"""The command line of zc, checked by diff.py and mutate.py: wrong command lines end with the usage and
status 2; --target, --rt and the default names of the output give what `zepto build --native` gives;
`zc link` of a text of the Go generator writes the same executable. check() returns (passed, failures)."""
import os, resource, shutil, subprocess, tempfile


def limited():  # a mutant may allocate or write without end: 4 GB of memory, 256 MB a file, no core files
    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    resource.setrlimit(resource.RLIMIT_FSIZE, (256 << 20, 256 << 20))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def bounded_run(args, timeout, **kw):
    """subprocess.run with the limits above, and its output through files, of which the first MB is kept
    (a mutant that prints its usage in a loop must not fill the memory of the test)."""
    with tempfile.TemporaryFile() as o, tempfile.TemporaryFile() as e:
        r = subprocess.run(args, stdout=o, stderr=e, timeout=timeout, preexec_fn=limited, **kw)
        o.seek(0)
        e.seek(0)
        return subprocess.CompletedProcess(args, r.returncode, o.read(1 << 20), e.read(1 << 20))

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))


def check(zepto, zc, work):
    rt = os.path.join(root, "native", "rt", "rt_arm64.elf")
    src = os.path.join(here, "_cases", "json-defaults.zepto")
    d = os.path.join(work, "cli")
    os.makedirs(d)
    prog = os.path.join(d, "p.zepto")
    shutil.copyfile(src, prog)
    folder = os.path.join(d, "multi")
    shutil.copytree(os.path.join(root, "tests", "native", "multi"), folder)
    ok, bad = 0, []

    def run(args, env=None):
        return bounded_run(args, 60, cwd=root, env=env)

    out = os.path.join(d, "out")
    for args in [[], ["build"], ["emit-ir", prog], ["frob", prog], ["link", prog], ["emit-ir", prog, "-o"], ["build", prog, prog],
                 ["emit-ir", prog, "-o", out, "--target"], ["build", prog, "-o", out, "--rt"]]:
        try:
            r = run([zc] + args)
        except subprocess.TimeoutExpired:
            r = None
        if r is not None and r.returncode == 2 and r.stderr.startswith(b"usage: zc "):
            ok += 1
        else:
            bad.append(f"zc {' '.join(args)}: {'timeout' if r is None else r.returncode}")

    def same(name, mine, ref, rz, rr):
        nonlocal ok
        try:
            if rz.returncode == 0 and rr.returncode == 0 and open(mine, "rb").read() == open(ref, "rb").read():
                ok += 1
                return
        except FileNotFoundError:
            pass
        bad.append(f"{name}: exit {rz.returncode} {rz.stderr[:200]!r}")

    for target in ["linux/arm64", "darwin/arm64"]:
        env = dict(os.environ, ZEPTO_TARGET=target)
        ir, a, b = os.path.join(d, "p.ir"), os.path.join(d, "a"), os.path.join(d, "b")
        rr = run([zepto, "build", "--native", "--emit-ir", ir, "-o", a, prog], env)
        same(f"zc link for {target}", b, a, run([zc, "link", ir, "-o", b, "--rt", rt]), rr)
        other = "darwin/arm64" if target == "linux/arm64" else "linux/arm64"  # --target wins over ZEPTO_TARGET
        same(f"zc build --target {target}", b, a, run([zc, "build", prog, "--target", target, "--rt", rt, "-o", b], dict(os.environ, ZEPTO_TARGET=other)), rr)
    env = dict(os.environ, ZEPTO_TARGET="linux/arm64")
    for p, mine, ref in [(prog, prog[:-6], os.path.join(d, "ref1")), (folder, os.path.join(folder, "multi"), os.path.join(d, "ref2"))]:
        rr = run([zepto, "build", "--native", "-o", ref, p], env)
        for f in [mine]:
            if os.path.exists(f): os.remove(f)
        same(f"zc build {os.path.basename(p)} without -o", mine, ref, run([zc, "build", p], env), rr)
    shutil.rmtree(d)
    return ok, bad
