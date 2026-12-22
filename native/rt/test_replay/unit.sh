#!/bin/sh
# Tests parts of record.c: plain and with the sanitizers.   native/rt/test_replay/unit.sh [SEED]
cd "$(dirname "$0")" || exit 1
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
F="-std=gnu11 -DZEPTO_RT_VISIBLE -Wall -Wextra -Werror -Wno-unused-function -ffunction-sections -fdata-sections -I.."
case $(uname -s) in Darwin) L="-Wl,-dead_strip" ;; *) L="-Wl,--gc-sections" ;; esac # the rest of the runtime is not called
CC=${CC:-cc}
$CC $F -O2 unit.c $L -o "$t/plain" && "$t/plain" "$@" &&
    $CC $F -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all unit.c $L -o "$t/san" && "$t/san" "$@"
