#!/bin/sh
# Tests the arenas of requests in native/rt/gc.c (bin/dx sh native/rt/test_arena/run.sh). Last line ARENA OK.
cd "$(dirname "$0")" || exit 1
t=$(mktemp -d) || exit 1
trap 'rm -rf "$t"' EXIT
gcc -std=c11 -O1 -DZEPTO_RT_VISIBLE -ffixed-x18 -fno-builtin -I.. -c ../gc.c -o "$t/gc.o" && gcc -std=c11 -O1 -DZEPTO_RT_VISIBLE -I.. harness.c "$t/gc.o" -o "$t/h" && "$t/h"
