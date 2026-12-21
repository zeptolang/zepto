#!/bin/sh
# build_sim.sh OUT [HISTORY=1000]   on a Mac: the runtime's tables with clang's sanitizers on a simulated system.
# HISTORY is the number of lines from which the file is written anew (journal.c: 1000), smaller to have it happen often.
out=$1 history=${2:-1000}
cd "$(dirname "$0")" || exit 1
mkdir -p "$out/src" && cp ../*.c ../*.h "$out/src/" && cp acc.c acc.h sim.c "$out/src/" && cp sim_sys.h "$out/src/sys.h"
sed -i '' "s/ + 1000; }/ + $history; }/" "$out/src/journal.c"
grep -q " + $history; }" "$out/src/journal.c" || { echo "the limit was not found in journal.c"; exit 1; }
if [ -n "$UNDO_FIXED" ]; then # tx_undo with the memory of the request switched off, to look for what comes after that finding
    sed -i '' 's/^void tx_undo(void) {/static void undo_all(void);\nvoid tx_undo(void) { bool was = rt_arena_on; rt_arena_on = false; undo_all(); rt_arena_on = was; }\nstatic void undo_all(void) {/' "$out/src/table.c"
fi
if [ -n "$ALLOC_FIXED" ]; then # the undo of a new row is noted before the row is put into the table
    python3 - "$out/src/table.c" <<'PY'
import sys
s = open(sys.argv[1]).read()
for a, b in (("    put(t, r);\n    undo_later(U_ADD, t, r, 0, last);", "    undo_later(U_ADD, t, r, 0, last);\n    put(t, r);"),):
    assert s.count(a) == 1; s = s.replace(a, b)
if "2" in __import__("os").environ["ALLOC_FIXED"]:
    a, b = "    take(t, r);\n    undo_later(U_DELETE, t, r, 0, 0);", "    undo_later(U_DELETE, t, r, 0, 0);\n    take(t, r);"
    assert s.count(a) == 1; s = s.replace(a, b)
open(sys.argv[1], "w").write(s)
PY
fi
if [ -n "$MUTANT" ]; then # "old text=>new text" in journal.c: do the checks notice it?
    python3 - "$out/src/journal.c" <<'PY'
import os, sys
s = open(sys.argv[1]).read(); a, b = os.environ["MUTANT"].split("=>")
assert s.count(a) == 1, s.count(a); open(sys.argv[1], "w").write(s.replace(a, b))
PY
fi
cd "$out/src" || exit 1
for f in table journal json desc map list strings str float big files misc form schema schema_types math fmt acc sim; do
    clang -std=c11 -g -O1 -DZEPTO_RT_VISIBLE -fno-omit-frame-pointer -Wno-everything ${SAN--fsanitize=address,undefined,local-bounds -fno-sanitize-recover=undefined} -c $f.c -o $f.o || exit 1 &
done
wait
clang ${SAN--fsanitize=address,undefined} -Wl,-stack_size,0x10000000 -o "$out/sim" table.o journal.o json.o desc.o map.o list.o strings.o str.o float.o big.o files.o misc.o form.o schema.o schema_types.o math.o fmt.o acc.o sim.o
