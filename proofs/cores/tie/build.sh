#!/bin/sh
# build.sh RUNTIME OUTDIR [flags]: OUTDIR/sched, the store of a runtime folder (native/rt) under the schedule of sched.c.
# STORE=mc.c names the glue. STORE_RT=DIR: table.c and what it includes come from there instead (mutants.sh); the rest is kept.
rt=$1 out=$2; shift 2
here=$(cd "$(dirname "$0")" && pwd)
F="-std=gnu11 -O2 -g -w -fPIC -fvisibility=hidden -ffp-contract=off -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno"
F="$F -fno-strict-aliasing -fwrapv"
[ "$(uname -s)" = Darwin ] || F="$F -ffixed-x18"
mkdir -p "$out" && rm -f "$out/failed"
cc_() { ${CC:-cc} $F -I"$rt" -I"$here" "$@" || touch "$out/failed"; }
n=0
for f in "$rt"/*.c; do
    o=$out/$(basename "$f" .c).o
    case $f in */table.c) continue ;; esac # mc.c includes it
    [ "$o" -nt "$f" ] && [ -z "$(find "$rt" -maxdepth 1 -name '*.h' ! -name 'mc_store.h' -newer "$o")" ] && continue
    cc_ -ffreestanding -c "$f" -o "$o" &
    n=$((n + 1)); [ $((n % 4)) != 0 ] || wait
done
wait
s=$out/${NAME:-sched}
${CC:-cc} $F -ffreestanding "$@" -I"${STORE_RT:-$rt}" -I"$rt" -I"$here" -c "$here/${STORE:-mc.c}" -o "$s.store_o" || exit 1
[ "$out/sched.main_o" -nt "$here/sched.c" ] && [ "$out/sched.main_o" -nt "$here/store.h" ] || cc_ -c "$here/sched.c" -o "$out/sched.main_o"
[ ! -f "$out/failed" ] || exit 1
${CC:-cc} -o "$s" "$out"/*.o -Wl,"$s.store_o" -Wl,"$out/sched.main_o"
