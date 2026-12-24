#!/bin/sh
# build.sh OUT                        drive-today and drive-fixed: the runtime of RT (this worktree) on a simulated disk; only drive-fixed if its
#                                     journal.c has the content of journal-fix.patch already
# build.sh OUT NAME BASE OLD=>NEW     drive-NAME: journal.c of BASE (today, fixed), or jproc.c, with NEW in the place of OLD (~ is a line end)
# On a Mac with clang, on Linux with gcc; both with the sanitizers for addresses and undefined behaviour.
here=$(cd "$(dirname "$0")" && pwd)
rt=$(cd "${RT:-$here/../../../native/rt}" && pwd) || exit 2
mkdir -p "$1/src" && out=$(cd "$1" && pwd) && cd "$out" || exit 2
cc="${CC:-cc} -std=gnu11 -g -O1 -w -DZEPTO_RT_VISIBLE -fno-omit-frame-pointer -fno-math-errno -ffp-contract=off"
cc="$cc -fsanitize=address,undefined -fno-sanitize-recover=undefined"
rest="table json desc map list strings str float big files misc form schema schema_types math fmt host"
[ ! -f "$rt/pack.c" ] || { rest="$rest pack index"; cc="$cc -DSTORE"; } # the tables have a store of their own
[ ! -f "$rt/parts.c" ] || rest="$rest parts" # and what a method puts into its own row is a copy
[ ! -f "$rt/jproc.c" ] || { rest="$rest jproc view versions shared trees vindex flat escape"; cc="$cc -DJPROC"; } # several processes, which nobody asks for here; and the lines of a turn
[ ! -f "$rt/test_replay/off.h" ] || rest="$rest off" # nothing is recorded here
drive() { $cc -I"$1" -Isrc -c src/drive.c -o "$1/drive.o" && $cc -o "drive-$1" "$1/drive.o" $(for f in $rest; do [ -f "$1/$f.o" ] && echo "$1/$f.o" || echo "src/$f.o"; done); }
if [ $# = 1 ]; then
    cp "$rt"/*.c "$rt"/*.h src/ && cp "$here"/*.c "$here"/sys.h src/ && mkdir -p today fixed || exit 1
    [ ! -f "$rt/test_replay/off.h" ] || sed 's|"../record.h"|"record.h"|' "$rt/test_replay/off.h" > src/off.c
    [ ! -f "$rt/test_map/no_gc.h" ] || sed 's|"../rt.h"|"rt.h"|' "$rt/test_map/no_gc.h" > src/no_gc.h
    # the limit of mostly_history is asked for, so that a run can decide when the file is written anew; and that goes in pieces of 200 bytes, not 1 MB
    sed 's/ + 1000; }/ + tie_limit(); }/; s/^static bool mostly_history/i64 tie_limit(void);\n&/; s/o\.b\.n >= 1 << 20/o.b.n >= 200/' src/journal.c >today/journal.c &&
        rm src/journal.c
    [ "$(grep -c -e 'tie_limit(); }' -e 'o\.b\.n >= 200' today/journal.c)" = 2 ] || { echo "the two limits were not found in journal.c"; exit 1; }
    if [ -f src/jproc.c ]; then # a turn writes 400 bytes at once, not 256 KB, and room is reserved for 128 bytes, not 64 KB: so either often ends in the middle of a turn
        sed 's/^#define KEPT .*/#define KEPT 400/; s/P\.chunk = 1 << 16/P.chunk = 1 << 7/; s/P\.chunk < 1 << 20/P.chunk < 1 << 7/' src/jproc.c >src/jproc.new && mv src/jproc.new src/jproc.c
        [ "$(grep -c -e '^#define KEPT 400$' -e 'P\.chunk = 1 << 7;' -e 'P\.chunk < 1 << 7)' src/jproc.c)" = 3 ] || { echo "KEPT or P.chunk was not found in jproc.c"; exit 1; }
    fi
    cp today/journal.c fixed/journal.c && both=today
    if grep -q '^static bool repair' fixed/journal.c; then both=; rm -f drive-today; else patch -s fixed/journal.c "$here/journal-fix.patch" || exit 1; fi
    if [ -f src/pack.c ]; then
        more=', copy_cache = 0, ncopy_cache = capcopy_cache = 0, rule_cache = 0, nrule_cache = caprule_cache = 0, all_tables = 0'
        echo 'void pack_new_process(void) { memset(&links, 0, sizeof links), memset(&image, 0, sizeof image), memset(&jobs, 0, sizeof jobs); }' >>src/pack.c
    fi
    [ ! -f src/jproc.c ] || echo 'void jproc_new_process(void) { memset(&P, 0, sizeof P), memset(&kept, 0, sizeof kept); }
void tie_kept(i64 *v) { v[0] = kept.n, v[1] = 0, v[2] = kept.lost != 0; for (i64 i = 0; i < kept.n; i++) v[1] += kept.p[i] == 10; }' >>src/jproc.c
    echo "void tx_new_process(void) { memset(&tx, 0, sizeof tx), data_is_open = false$more; }" >>src/table.c
    for f in $rest; do echo "src/$f"; done | xargs -P 2 -I F $cc -c F.c -o F.o && { [ -z "$both" ] || drive today; } && drive fixed
else
    mkdir -p "$2" && rm -f "$2"/*.o && python3 - "$3/journal.c" src/jproc.c "$2" "$4" <<'PY' || exit 1
import os, sys
*froms, to, change = sys.argv[1:]
a, b = change.replace("~", "\n").split("=>")
texts = {f: open(f).read() for f in froms if os.path.exists(f)}
n = sum(s.count(a) for s in texts.values())
if n != 1: sys.exit(f"found {n} times: {a}")
for f, s in texts.items(): open(to + "/" + os.path.basename(f), "w").write(s.replace(a, b))
PY
    [ ! -f "$2/jproc.c" ] || $cc -Isrc -c "$2/jproc.c" -o "$2/jproc.o" || exit 1
    drive "$2"
fi
