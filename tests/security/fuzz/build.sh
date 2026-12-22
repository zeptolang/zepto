#!/bin/sh
# Builds the fuzzers of the runtime: tests/security/fuzz/build.sh OUT [NAME...]     (on a Mac with LLVM of Homebrew)
# The files of native/rt are taken as they are, but for gc.c and sys.h, for which host.c and sys.h stand here.
# With RT=DIR the runtime is taken from another folder (an older version, a proposed patch). With OLD=DIR the form.c
# and json.c of that folder are linked too, under names with old_, and the fuzzers form and json compare the two.
here=$(cd "$(dirname "$0")" && pwd)
rt=${RT:-$here/../../../native/rt}
rt=$(cd "$rt" && pwd) || exit 2
out=$1
[ -n "$out" ] || { echo "usage: build.sh OUT [NAME...]"; exit 2; }
shift
[ $# = 0 ] && set -- web form json fetch dns text base64 data
CC=${CC:-/opt/homebrew/opt/llvm@22/bin/clang}
sdk=$(xcrun --show-sdk-path)
rm -rf "$out/src" && mkdir -p "$out/src" && out=$(cd "$out" && pwd) || exit 1
cp "$rt"/*.c "$rt"/*.h "$out/src/" && rm "$out/src/gc.c" && cp "$here"/*.c "$here"/*.h "$out/src/"
cd "$out/src" || exit 1
# the one cache of the runtime that lives as long as the program: host.c empties it after each run
sed -i '' 's/^static DescCache \*copy_cache;/DescCache *copy_cache;/; s/^static i64 ncopy_cache, capcopy_cache;/i64 ncopy_cache, capcopy_cache;/' table.c
# the limit of answers that a client leaves unread, small enough for the inputs of a fuzzer to reach it
sed -i '' 's/OUT_MAX = 1 << 20 /OUT_MAX = 2000 /' web.c
# CROWD=1: 1,500 bytes of room for unfinished requests instead of an eighth of the memory, and small is up to 64
if [ -n "$CROWD" ]; then
    sed -i '' 's/SMALL_REQUEST = 16 << 10,/SMALL_REQUEST = 64,/; s/i64 all = eighth(),/i64 all = 1500,/; s/if (max_body > all \/ 4)/if (0)/' web.c
    [ "$(grep -c 'SMALL_REQUEST = 64,\|i64 all = 1500,\|if (0)' web.c)" = 3 ] || { echo "CROWD: web.c has changed"; exit 1; }
fi
flags="-isysroot $sdk -std=gnu11 -g -O1 -DZEPTO_RT_VISIBLE -D_FORTIFY_SOURCE=0 -fno-omit-frame-pointer -fno-math-errno -ffp-contract=off ${CROWD:+-DCROWD} -Wno-everything -Werror=implicit-function-declaration
    -fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-sanitize=nonnull-attribute,pointer-overflow"
if [ -n "$OLD" ]; then
    for f in form json; do
        $CC $flags -I. -c "$OLD/$f.c" -o old.tmp || exit 1
        names=$(nm -gU old.tmp | sed 's/.* _//')
        { for n in $names; do echo "#define $n old_$n"; done; cat "$OLD/$f.c"; } >"old_$f.c"
    done
    rm old.tmp
    flags="$flags -DOLD=1"
fi
for f in *.c; do
    case $f in fuzz_*) continue ;; esac
    [ "$*" = data ] && continue
    $CC $flags -fsanitize=fuzzer-no-link -c "$f" -o "${f%.c}.o" || touch failed &
done
wait
[ -e failed ] && exit 1
for name in "$@"; do
    if [ $name = data ]; then # on the simulated disk of test_accept, with the files that build_sim.sh names
        acc=$here/../../../native/rt/test_accept
        rm -rf disk && mkdir disk && cp "$rt"/*.c "$rt"/*.h disk && cp "$acc"/acc.c "$acc"/acc.h "$acc"/sim.c "$here"/fuzz_data.c disk && cp "$acc"/sim_sys.h disk/sys.h
        sed -i "" "s/CAP = 1 << 21,/CAP = 1 << 17,/; s/char opened\[1 << 20\]/char opened[1 << 18]/" disk/sim.c # a child for each input: its disk has to be small
        cat >>disk/sys.h <<'END'
#ifndef STAT_MODE_LINUX // what files.c and misc.c have needed since sim_sys.h was written
#define STAT_MODE_LINUX 16
static inline i64 sys_darwin_pair(i64 n, i64 a, i64 b, i64 c, i64 *second) { (void)n, (void)a, (void)b, (void)c, (void)second; __builtin_trap(); }
#endif
END
        [ ! -f "$rt/test_replay/off.h" ] || sed 's|"../record.h"|"record.h"|' "$rt/test_replay/off.h" > disk/off.c # nothing is recorded here
        (cd disk && for f in $(ls off.c 2> /dev/null | sed 's/\.c//') table pack parts index journal json desc map list strings str float big files misc form schema schema_types math fmt acc; do
            $CC $flags -fsanitize=fuzzer-no-link -c $f.c -o $f.o || exit 1
        done && $CC $flags -fsanitize=fuzzer fuzz_data.c *.o -Wl,-stack_size,0x10000000 -o "$out/fuzz_data") || exit 1
        continue
    fi
    objs=$(ls *.o | grep -v '^fuzz_')
    grep -q "^#include \"$name.c\"" "fuzz_$name.c" && objs=$(echo "$objs" | grep -v "^$name.o") # it is a part of the fuzzer
    $CC $flags -fsanitize=fuzzer "fuzz_$name.c" $objs -Wl,-stack_size,0x2000000 -o "$out/fuzz_$name" || exit 1
done
