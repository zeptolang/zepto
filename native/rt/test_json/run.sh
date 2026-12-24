#!/bin/sh
# Standalone unit, differential, and sanitizer test for native/rt/json.c.
set -e
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
CC=${CC:-cc}
F="-std=gnu11 -DZEPTO_RT_VISIBLE -Wall -Wextra -Werror -I.."
SRCS="../json.c ../desc.c ../str.c ../float.c ../list.c ../flat.c harness.c"
$CC $F -O2 $SRCS -lm -o "$t/plain"
$CC $F -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all $SRCS -lm -o "$t/san"
echo "=== plain (-O2) ==="
"$t/plain"
echo "=== sanitizers (ASan + UBSan) ==="
"$t/san"
