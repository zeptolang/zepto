#!/bin/sh
# Exhaustive equivalence test for native/rt/html.c (plain + ASan/UBSan).
set -e
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT

OS=$(uname -s)
if [ "$OS" = "Darwin" ]; then
    CC=clang
else
    CC=gcc
fi

for mode in plain asan; do
    if [ "$mode" = asan ]; then
        SAN="-fsanitize=address,undefined"
    else
        SAN=""
    fi
    echo "== test_html ($OS $CC $mode)"
    $CC -std=c11 -O2 -Wall -Wextra -Werror $SAN test_html.c -o "$t/test_html_$mode"
    ASAN_OPTIONS="detect_leaks=0:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" "$t/test_html_$mode"
done
