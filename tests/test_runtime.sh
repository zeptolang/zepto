#!/bin/sh
# The runtime with the switches of the tests: a program built with it obeys ZEPTO_TEST_FSYNC, ZEPTO_TEST_KILL and
# ZEPTO_TEST_CUT, which are not in the runtime of a release (native/rt/journal.c, ZEPTO_RUNTIME_TESTS).
# An empty file named by ZEPTO_TEST_FSYNC makes every fsync fail, one with something in it only the next.
# With ZEPTO_TEST_FULL there is no memory for the 503 of a login when too many wait (native/rt/web.c, hashes_wait).
# A route that allocates outside of its frame (native/rt/gc.c, rt_alloc) ends the service there, not only when there is no memory.
#   usage: tests/test_runtime.sh OUTDIR      writes OUTDIR/rt_arm64.elf, or rt_amd64.elf on x86-64, for programs of Linux and of macOS
# On ARM64 it needs GCC and binutils, as native/rt/build.sh, on x86-64 clang, lld and llvm, as native/x86/build.sh; exit
# status 3 if this system has none. A Mac has none: make the file in the Linux container and give it to the tests,
# ZEPTO_TEST_RT=OUTDIR/rt_arm64.elf tests/run.sh ...
[ $# = 1 ] || { echo "usage: tests/test_runtime.sh OUTDIR" >&2; exit 2; }
rt=$(cd "$(dirname "$0")/../native/rt" && pwd)
case $(uname -s)/$(uname -m)/$(gcc -dumpmachine 2> /dev/null) in
Linux/x86_64/*)
    arch=amd64 script=$rt/../x86/build.sh
    clang=$(command -v clang) && LLD=${LLD:-$(command -v ld.lld)} || { echo "test_runtime.sh: no clang and ld.lld here" >&2; exit 3; }
    LLVM=${LLVM:-$(dirname "$(readlink -f "$clang")")}
    [ -x "$LLVM/llvm-link" ] && [ -x "$LLVM/llvm-nm" ] && [ -x "$LLVM/llvm-strip" ] || { echo "test_runtime.sh: no llvm-link, llvm-nm and llvm-strip beside clang ($LLVM)" >&2; exit 3; }
    export LLVM LLD ;;
*/aarch64*linux*) arch=arm64 script=$rt/build.sh ;;
*) echo "test_runtime.sh: no GCC for ARM64 Linux here" >&2; exit 3 ;;
esac
# A recording holds what a program asks for, and would hold a switch, too: the runtime asks for its own with test_switch (record.h).
if grep -n 'env_(S("ZEPTO_TEST_' "$rt"/*.c "$rt"/*.h | grep -v '/test_rt\.c:'; then echo "test_runtime.sh: these switches need test_switch, not env_" >&2; exit 1; fi
set -e
mkdir -p "$1/rt"
cd "$1/rt"
cp "$rt"/*.c "$rt"/*.h "$rt/../x86/image.ld" .
# Another compiler may warn of more; and the copy of the script still finds release/rt_parts.py, which stays where it is.
sed 's/^CFLAGS="/&-DZEPTO_RUNTIME_TESTS /; s/ -Werror"$/"/; s|"$here/../../release/|"$ZEPTO_RELEASE/|' "$script" > build.sh
export ZEPTO_RELEASE="$rt/../../release"
grep -q '^CFLAGS="-DZEPTO_RUNTIME_TESTS ' build.sh || { echo "test_runtime.sh: $script has no line CFLAGS=\"...\"" >&2; exit 1; }
# ZEPTO_TEST_CUT, a disk that does not take back half a line either, is not in journal.c yet: it is added to the copy.
if ! grep -q ZEPTO_TEST_CUT journal.c; then
    sed '/^static bool cut_file(i64 size) {$/a\
    if (env_(S("ZEPTO_TEST_CUT"))) return !(journal.broken = true);' "$rt/journal.c" > journal.c
    grep -q ZEPTO_TEST_CUT journal.c || { echo "test_runtime.sh: native/rt/journal.c has no cut_file" >&2; exit 1; }
fi
if [ $arch = arm64 ]; then
    sh build.sh > build.log 2>&1 || { cat build.log >&2; exit 1; }
    mv rt_arm64.elf ..
else
    RT_DIR=. sh build.sh ../rt_amd64.elf > build.log 2>&1 || { cat build.log >&2; exit 1; }
fi
