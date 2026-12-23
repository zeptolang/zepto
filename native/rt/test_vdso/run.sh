#!/bin/sh
# The search for the clock in Linux's vDSO: test_vdso.c. On a Mac for both processors (x86-64 through Rosetta), each plain and with
# ASan/UBSan; on Linux plain (memset is a hidden name in rt.h, which ASan's library does not give).
set -e
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
if [ "$(uname -s)" = Darwin ]; then CC=clang archs="-arch=arm64 -arch=x86_64" sans="- -fsanitize=address,undefined"; else CC=gcc archs=- sans=-; fi
for arch in $archs; do
    for san in $sans; do
        [ "$arch" = - ] && a= || a="-arch ${arch#*=}"
        [ "$san" = - ] && s= || s="$san -fno-sanitize-recover=all"
        $CC -std=c11 -O2 -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=0 -Wall -Wextra -Werror -Wno-unused-parameter $a $s test_vdso.c -o "$t/t"
        "$t/t"
    done
done
