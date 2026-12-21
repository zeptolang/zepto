#!/bin/sh
# The numbers and layouts of Linux in the runtime against the headers of Linux for both processors (on the Mac: those of
# the Android NDK, HEADERS=its sysroot/usr/include), and that every system call in RT_DIR is in the list of sys_x86.h:
#   native/x86/abi.sh [RT_DIR...]           ends with ABI OK
here=$(cd "$(dirname "$0")" && pwd)
H=${HEADERS:-$(ls -d "$HOME"/Library/Android/sdk/ndk/*/toolchains/llvm/prebuilt/*/sysroot/usr/include | tail -1)}
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
bad=0
awk '/^#define SYS_X86_LIST/ {on = 1} on {print} on && !/\\$/ {exit}' "$here/../rt/sys_x86.h" > "$t/list.h"
for a in x86_64 aarch64; do
    clang -target $a-linux-gnu -std=gnu11 -ffreestanding -fsyntax-only -Wno-macro-redefined -I"$t" -isystem "$H/$a-linux-android" -isystem "$H" "$here/abi.c" && echo "$a: the same as in Linux's headers" || bad=1
done
[ $# -gt 0 ] || set -- "$here/../rt"
for d in "$@"; do
    python3 - "$t/list.h" "$d" <<'P' || bad=1
import glob, re, sys
have = {int(a) for a in re.findall(r"X\((\d+), \d+, \w+\)", open(sys.argv[1]).read())}
used = {}
for f in sorted(glob.glob(sys.argv[2] + "/*.[ch]")):
    if f.endswith(("sys_x86.h", "sys_arm64.h")): continue
    for n, line in enumerate(open(f), 1):
        line = line.split("//")[0]
        for m in re.finditer(r"\b(?:sys_call|sys_linux|sc|retry)\(([^,()]+),", line):
            a = m[1].strip()
            if a.isdigit(): used.setdefault(int(a), []).append("%s:%d" % (f.split("/")[-1], n))
            elif a not in ("linux_n", "ln", "i64 n", "i64 ln", "i64 linux_n"): print("not a number:", f, n, a)
missing = {k: v for k, v in used.items() if k not in have and k != 0}
print("%s: %d different calls of Linux, missing in sys_x86.h: %s" % (sys.argv[2].split("/")[-1], len(used) - (0 in used), missing or "none"))
sys.exit(1 if missing else 0)
P
done
[ $bad = 0 ] && echo "ABI OK" || echo "ABI FAILED"
exit $bad
