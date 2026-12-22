#!/usr/bin/env python3
"""The sources of the runtime as a package carries them for `zepto build --release`, ready for any clang: rt_src.py OUTDIR

They are native/rt/*.[ch] with the changes that native/release_test/rt.sh makes before it compiles them (the lines for
x86-64, the trace of the release build, its TLS loader, the start of a Linux program). rt.sh makes them on every build
and needs Python, patch and the sed of macOS; a user should need clang alone. `release/build.sh --check-rt` compares both.
"""
import re, shutil, subprocess, sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
rt, trial, x86 = root / "native/rt", root / "native/release_test", root / "native/x86"
out = Path(sys.argv[1]).resolve()
if out.exists():
    shutil.rmtree(out)
work = out.parent / (out.name + ".work")
shutil.rmtree(work, ignore_errors=True)
src = work / "native/rt"
src.mkdir(parents=True)
for f in sorted([*rt.glob("*.c"), *rt.glob("*.h"), trial / "tlsmap.c", x86 / "start.c"]):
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
    # the lines of runtime errors: the functions of lines.c instead of those of core.c
    parts = (trial / "lines.c").read_text().split("//---\n")
    for head, text in (("static Str *trace(bool names, u64 *stop) {", parts[0]), ("static i64 overflow_trace(", parts[1])):
        assert s.count(head) == 1, head
        a = s.index(head)
        s = s[:a] + text + s[s.index("\n}\n", a) + 3 :]
    return re.sub(r"(?s)// The entry of the table of lines for the return address lr.*?\n}\n", "", s)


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
