#!/bin/sh
# The runtime with the switches of the tests: a program built with it obeys ZEPTO_TEST_FSYNC, ZEPTO_TEST_KILL and
# ZEPTO_TEST_CUT, which are not in the runtime of a release (native/rt/journal.c, ZEPTO_RUNTIME_TESTS).
#   usage: tests/test_runtime.sh OUTDIR      writes OUTDIR/rt_arm64.elf, for programs of Linux and of macOS
# It needs GCC and binutils for ARM64, as native/rt/build.sh; exit status 3 if this system has none. A Mac has none: make
# the file in the Linux container and give it to the tests, ZEPTO_TEST_RT=OUTDIR/rt_arm64.elf tests/run.sh ...
[ $# = 1 ] || { echo "usage: tests/test_runtime.sh OUTDIR" >&2; exit 2; }
case $(gcc -dumpmachine 2> /dev/null) in
aarch64*linux*) ;;
*) echo "test_runtime.sh: no GCC for ARM64 Linux here" >&2; exit 3 ;;
esac
set -e
rt=$(cd "$(dirname "$0")/../native/rt" && pwd)
mkdir -p "$1/rt"
cd "$1/rt"
cp "$rt"/*.c "$rt"/*.h "$rt/build.sh" .
sed 's/^CFLAGS="/&-DZEPTO_RUNTIME_TESTS /; s/ -Werror"$/"/' "$rt/build.sh" > build.sh # another GCC may warn of more
grep -q '^CFLAGS="-DZEPTO_RUNTIME_TESTS ' build.sh || { echo "test_runtime.sh: native/rt/build.sh has no line CFLAGS=\"...\"" >&2; exit 1; }
# ZEPTO_TEST_CUT, a disk that does not take back half a line either, is not in journal.c yet: it is added to the copy.
if ! grep -q ZEPTO_TEST_CUT journal.c; then
    sed '/^static bool cut_file(i64 size) {$/a\
    if (env_(S("ZEPTO_TEST_CUT"))) return !(journal.broken = true);' "$rt/journal.c" > journal.c
    grep -q ZEPTO_TEST_CUT journal.c || { echo "test_runtime.sh: native/rt/journal.c has no cut_file" >&2; exit 1; }
fi
sh build.sh > build.log 2>&1 || { cat build.log >&2; exit 1; }
mv rt_arm64.elf ../rt_arm64.elf
