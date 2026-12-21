"""Builds a driver program (*_drv.zepto) several ways and runs each on the same input; used by *_check.py.
Variants: own own0 ll lto stress (LTO=0, a collection at every 13th allocation), lin-own lin-lto (Linux, in the container),
ref (the frozen zepto-026, in the container). VARIANTS=own,lto,... chooses."""
import cap  # first: the memory limit on a Mac
import concurrent.futures as cf, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
WT = os.path.dirname(ROOT)
ZC = ROOT + "/build/zc"
WORK = ROOT + "/build/drv"
ALL = ["own", "own0", "ll", "lto", "stress", "lin-own", "lin-lto", "ref"]


def build(name, v):
    src, out = f"{HERE}/{name}.zepto", f"{WORK}/{name}.{v}"
    newest = max(os.path.getmtime(src), os.path.getmtime(ZC))
    if os.path.exists(out) and os.path.getmtime(out) > newest: return out
    env = dict(os.environ, ZEPTO_RT=ROOT + "/native/rt/rt_arm64.elf")
    if v in ("own", "own0", "lin-own"):
        if v == "own0": env["ZEPTO_NATIVE_OPT"] = "0"
        cmd = [ZC, "build", src, "-o", out] + (["--target", "linux/arm64"] if v == "lin-own" else [])
    elif v == "ref":
        cmd = [WT + "/bin/dx", os.path.dirname(WT) + "/zepto/build/zepto-026", "build", src, "-o", out]
    else:
        env.update(RT=ROOT + ("/build/rts" if v == "stress" else "/build/rt"), LTO="1" if v.endswith("lto") else "0")
        if v == "stress": env["STRESS"] = "13"
        if v == "lin-lto": env["TARGET"] = "linux/arm64"
        cmd = ["sh", ROOT + "/native/release_test/ll.sh", ZC, src, out]
    p = subprocess.run(cmd, capture_output=True, env=env, cwd=ROOT)
    if p.returncode: sys.exit(f"{name}: the build {v} failed: {(p.stdout + p.stderr).decode()[-1500:]}")
    return out


def run(exe, v, data, timeout=600):
    cmd = [exe]
    if v.startswith("lin") or v == "ref": cmd = [WT + "/bin/dx"] + cmd
    p = subprocess.run(cmd, input=data, capture_output=True, timeout=timeout, env={"PATH": "/usr/bin:/bin:/usr/local/bin:/opt/homebrew/bin", "HOME": os.environ["HOME"]}, cwd=ROOT)
    return p.stdout, p.stderr, p.returncode


def outputs(name, data, variants=None, skip_stress=False):
    """{variant: (stdout, stderr, exit status)}"""
    os.makedirs(WORK, exist_ok=True)
    vs = variants or os.environ.get("VARIANTS", ",".join(ALL)).split(",")
    exes = {v: build(name, v) for v in vs}
    with cf.ThreadPoolExecutor(4) as ex:
        return dict(zip(vs, ex.map(lambda v: run(exes[v], v, data, 1800), vs)))


def compare(name, outs, sep, inputs, limit=12, known=lambda i, a, b: False):
    """Compares every variant with the first, record by record. Returns the records of the first and the number of differences."""
    vs = list(outs)
    base = outs[vs[0]]
    recs = base[0].split(sep)
    bad = 0
    for v in vs[1:]:
        o = outs[v]
        if o == base: continue
        r = o[0].split(sep)
        n = k = 0
        for i, (a, b) in enumerate(zip(recs, r)):
            if a != b:
                if v == "ref" and known(i, a, b): k += 1; continue
                n += 1
                if n <= limit: print(f"DIFFERS {name} {v} record {i}: input {inputs[i][:300]!r}\n    {vs[0]}: {a[:300]!r}\n    {v}: {b[:300]!r}")
        if len(r) != len(recs) or o[1:] != base[1:]: n += 1; print(f"DIFFERS {name} {v}: {len(recs)} / {len(r)} records, exit {base[2]} / {o[2]}, stderr {base[1][-300:]!r} / {o[1][-300:]!r}")
        print(f"{name} {v}: {n} differ, {k} known")
        bad += n
    return recs, bad
