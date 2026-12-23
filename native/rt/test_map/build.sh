#!/bin/sh
# Builds one of the programs next to it with the runtime's map.c (or another version of it), without core.c.
#   build.sh OUT SOURCE.c [MAP.c [flags]]         on Linux (gcc) and on a Mac (clang)
#   OBJS=DIR                                      keeps the objects of all other files there, for many versions of map.c
here=$(cd "$(dirname "$0")" && pwd)
out=$1 src=$2 map=${3:-$here/../map.c}
[ $# -gt 3 ] && shift 3 || shift $#
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
FLAGS="-std=gnu11 -D_FORTIFY_SOURCE=0 -O2 -DZEPTO_RT_VISIBLE -ffp-contract=off -fno-math-errno -fno-stack-protector -fno-omit-frame-pointer -Wall -Wextra"
[ "$(uname)" = Darwin ] && sed -e '/^__asm__(.*);/d' -e '/^__asm__(/,/);/d' "$here/../gc.c" > "$t/gc.c" || cp "$here/../gc.c" "$t/gc.c"
echo 'u64 rt_live(void) { rt_gc(); return live_bytes; }' >> "$t/gc.c"   # for the test programs
cp "$map" "$t/map.c"
# map_weak gives every key the same hash (for x > 0 the two halves of x * (2^64-1) are each other's complement)
grep -q 'static u64 seed\[2\]' "$map" && w='seed[0] = 0, seed[1] = ~(u64)0;' || w=
echo "void map_weak(void) { $w }" >> "$t/map.c"
gc="$t/gc.c"
case " $* " in *PLAIN_ALLOC*) gc= ;; esac
for f in desc str list flat strings fmt float big math escape; do files="$files|$here/../$f.c"; done
IFS='|'
set -f
list=$(echo "$files" | sed 's/^|//')
IFS=' '
set -- $FLAGS "$@"
IFS='|'
if [ -n "$OBJS" ]; then # all but map.c is compiled once, into this folder
    if [ ! -d "$OBJS" ]; then
        mkdir "$OBJS"
        for f in "$here/$src" ${gc:+"$gc"} ${gc:+"$here/../store.c"} $list; do
            cc "$@" -I"$here/.." -I"$here" -c "$f" -o "$OBJS/$(basename "$f").o" || exit 1
        done
    fi
    set +f
    IFS=' '
    cc "$@" -I"$here/.." -I"$here" -o "$out" "$t/map.c" "$OBJS"/*.o -lm
    exit
fi
cc "$@" -I"$here/.." -I"$here" -o "$out" "$here/$src" "$t/map.c" ${gc:+"$gc"} ${gc:+"$here/../store.c"} $list -lm
