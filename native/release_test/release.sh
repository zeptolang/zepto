#!/bin/sh
# A trial of the release build: release.sh zepto PROGRAM.zepto OUT [cc]
set -e
here=$(cd "$(dirname "$0")" && pwd) z=$1 src=$2 out=$3 cc=${4:-gcc}
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
ZEPTO_C="$t/p.c" "$z" build --native "$src" -o "$t/native"
F="-O2 -std=gnu11 -w -fno-strict-aliasing -ffp-contract=off -fno-omit-frame-pointer -fno-math-errno -fwrapv"
lib=${RT_LIB:-$t/rt.a}
if [ ! -f "$lib" ]; then
    mkdir "$t/rt"; for f in "$here"/../rt/*.c; do case $f in */gc.c | */core.c) own=-fno-lto ;; *) own= ;; esac # they have assembly that calls C
        $cc $F -ffreestanding -fvisibility=hidden $RT_FLAGS $own -c "$f" -o "$t/rt/$(basename "$f" .c).o" & done; wait
    ar rcs "$lib" "$t"/rt/*.o
fi
$cc $F $RT_FLAGS "$t/p.c" -Wl,--whole-archive "$lib" -Wl,--no-whole-archive -o "$out"
[ -z "$KEEP" ] || cp "$t/p.c" "$KEEP"
