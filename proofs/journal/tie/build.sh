#!/bin/sh
# build.sh OUT                        drive-today and drive-fixed: the runtime of RT (this worktree) on a simulated disk
# build.sh OUT NAME BASE OLD=>NEW     drive-NAME: journal.c of BASE (today, fixed) with NEW in the place of OLD (~ is a line end)
# On a Mac with clang, on Linux with gcc; both with the sanitizers for addresses and undefined behaviour.
here=$(cd "$(dirname "$0")" && pwd)
rt=$(cd "${RT:-$here/../../../native/rt}" && pwd) || exit 2
mkdir -p "$1/src" && out=$(cd "$1" && pwd) && cd "$out" || exit 2
cc="${CC:-cc} -std=gnu11 -g -O1 -w -DZEPTO_RT_VISIBLE -fno-omit-frame-pointer -fno-math-errno -ffp-contract=off"
cc="$cc -fsanitize=address,undefined -fno-sanitize-recover=undefined"
rest="table json desc map list strings str float big files misc form schema schema_types math fmt host"
drive() { $cc -I"$1" -Isrc -c src/drive.c -o "$1/drive.o" && $cc -o "drive-$1" "$1/drive.o" $(for f in $rest; do echo "src/$f.o"; done); }
if [ $# = 1 ]; then
    cp "$rt"/*.c "$rt"/*.h src/ && cp "$here"/*.c "$here"/sys.h src/ && mkdir -p today fixed || exit 1
    # the limit of mostly_history is asked for, so that a run can decide when the file is written anew
    sed 's/ + 1000; }/ + tie_limit(); }/; s/^static bool mostly_history/i64 tie_limit(void);\n&/' src/journal.c >today/journal.c && rm src/journal.c
    grep -q 'tie_limit(); }' today/journal.c || { echo "the limit was not found in journal.c"; exit 1; }
    cp today/journal.c fixed/journal.c && patch -s fixed/journal.c "$here/journal-fix.patch" || exit 1
    echo 'void tx_new_process(void) { memset(&tx, 0, sizeof tx), data_is_open = false; }' >>src/table.c
    for f in $rest; do echo "src/$f"; done | xargs -P 2 -I F $cc -c F.c -o F.o && drive today && drive fixed
else
    mkdir -p "$2" && python3 - "$3/journal.c" "$2/journal.c" "$4" <<'PY' && drive "$2"
import sys
s = open(sys.argv[1]).read(); a, b = sys.argv[3].replace("~", "\n").split("=>")
if s.count(a) != 1: sys.exit(f"found {s.count(a)} times: {a}")
open(sys.argv[2], "w").write(s.replace(a, b))
PY
fi
