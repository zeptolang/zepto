#!/usr/bin/env python3
"""The sources of the runtime for release/rt_inline.sh: rt_src.py OUTDIR

They are native/rt/*.[ch] with the changes that native/release_test/rt.sh makes before it compiles them: what the assembly
uses is marked, and calls that fail are never merged.
"""
import re, shutil, subprocess, sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
rt, x86 = root / "native/rt", root / "native/x86"
out = Path(sys.argv[1]).resolve()
if out.exists():
    shutil.rmtree(out)
work = out.parent / (out.name + ".work")
shutil.rmtree(work, ignore_errors=True)
src = work / "native/rt"
src.mkdir(parents=True)
for f in sorted([*rt.glob("*.c"), *rt.glob("*.h")]):
    shutil.copyfile(f, src / f.name)
if "CPU_GC_ASM" not in (src / "gc.c").read_text():
    subprocess.run(["patch", "-s", "-p1", "-i", str(x86 / "shared.patch")], cwd=work, check=True)


def change(name, edit):
    p = src / name
    p.write_text(edit(p.read_text()))


def core(s):
    # the assembly uses rt_try_top from outside of C: without the mark, link-time optimization would drop or rename it
    s, n = re.subn(r"(?m)^TryFrame \*rt_try_top;", r"__attribute__((used)) \g<0>", s)
    assert n == 1, "core.c: rt_try_top"
    return s


def header(s):
    # calls that fail are never merged, so that each keeps its place when LLVM inlines the function around it
    s, n = re.subn(r"(?m)^_Noreturn void (fail|failc|failf)\(", r"__attribute__((nomerge)) _Noreturn void \1(", s)
    assert n == 3, "rt.h: fail, failc, failf"
    return s


change("core.c", core)
change("rt.h", header)
assert "\n__attribute__((used)) void rt_gc_from(" in (src / "gc.c").read_text(), "gc.c: rt_gc_from"
for f in src.glob("*.orig"):
    f.unlink()
src.rename(out)
shutil.rmtree(work)
