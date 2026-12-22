#!/bin/sh
# Tests route coroutines, rt_wait (wait.h), GC root scanning, guard-page overflow isolation,
# SIGTERM cancellation, client disconnects, and data_sync response queue hooks (table.h).
# Runs on Linux (bin/dx sh native/rt/test_coro/run.sh) and macOS (sh native/rt/test_coro/run.sh),
# both plain (including real guard-page SIGSEGV/SIGBUS tests) and ASan+UBSan. Ends with CORO OK.
set -e
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT

OS=$(uname -s)
if [ "$OS" = "Darwin" ]; then
    CC=clang
    EXTRA="-Wno-constant-conversion" # base64.c: clang also looks at the branches of its table that are not taken
else
    CC=gcc
    EXTRA="-ffixed-x18"
fi

run_one() {
    mode=$1
    san=$2
    echo "== test_coro ($OS $CC $mode)"
    d="$t/$mode"
    mkdir -p "$d"
    objs=""
    for f in ../*.c; do
        b=$(basename "$f" .c)
        $CC -std=c11 -O1 -DZEPTO_RT_VISIBLE $EXTRA -fno-builtin -fno-math-errno -fno-omit-frame-pointer \
            -Wall -Wextra -Werror $san -I.. -c "$f" -o "$d/$b.o"
        objs="$objs $d/$b.o"
    done
    $CC -std=c11 -O1 -DZEPTO_RT_VISIBLE $EXTRA -fno-omit-frame-pointer \
        -Wall -Wextra -Werror $san -iquote .. harness.c $objs -lm -o "$d/harness"
    ASAN_OPTIONS="detect_leaks=0:detect_stack_use_after_return=0:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" "$d/harness"
}

run_one plain ""
run_one asan "-fsanitize=address,undefined"
echo "CORO OK"
