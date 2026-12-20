#!/bin/sh
# Build and run adv_sim.c with sanitizers (Mac clang ASan+UBSan+local-bounds, or Linux gcc ASan+UBSan).
set -e
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-/tmp/accept-tables-2-sim}
cc=${CC:-clang}
mkdir -p "$out/src"
cp "$here"/../*.c "$here"/../*.h "$out/src/"
cp "$here/adv_sim.c" "$out/src/"
cp "$here/adv_sys.h" "$out/src/sys.h"
cd "$out/src"
if [ "$cc" = "clang" ]; then
    SAN="-Wno-everything -fsanitize=address,undefined,local-bounds -fno-sanitize-recover=undefined"
    LINK_FLAGS="-fsanitize=address,undefined -lm"
else
    SAN="-w -fsanitize=address,undefined -fno-sanitize=nonnull-attribute -fno-sanitize-recover=undefined"
    LINK_FLAGS="-fsanitize=address,undefined -lm"
fi
pids=""
for f in table journal json desc map list strings str float big files misc form schema math fmt adv_sim; do
    "$cc" -std=c11 -g -O1 -DZEPTO_RT_VISIBLE -fno-omit-frame-pointer $SAN -c "$f.c" -o "$f.o" &
    pids="$pids $!"
done
for p in $pids; do wait "$p"; done
"$cc" $LINK_FLAGS -o "$out/adv_sim" table.o journal.o json.o desc.o map.o list.o strings.o str.o float.o big.o files.o misc.o form.o schema.o math.o fmt.o adv_sim.o
ASAN_OPTIONS=detect_leaks=0 "$out/adv_sim"
