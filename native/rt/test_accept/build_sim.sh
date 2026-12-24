#!/bin/sh
# build_sim.sh OUT [HISTORY=1000]   on a Mac: the runtime's tables with clang's sanitizers on a simulated system.
# HISTORY is the number of lines from which the file is written anew (journal.c: 1000), smaller to have it happen often.
out=$1 history=${2:-1000}
cd "$(dirname "$0")" || exit 1
mkdir -p "$out/src" && cp ../*.c ../*.h "$out/src/" && cp acc.c acc.h sim.c "$out/src/" && cp sim_sys.h "$out/src/sys.h"
sed -i '' "s/ + 1000; }/ + $history; }/" "$out/src/journal.c"
grep -q " + $history; }" "$out/src/journal.c" || { echo "the limit was not found in journal.c"; exit 1; }
if [ -n "$MUTANT" ]; then # "old text=>new text" in journal.c, or in $MUTATED: do the checks notice it?
    python3 - "$out/src/${MUTATED:-journal.c}" <<'PY'
import os, sys
s = open(sys.argv[1]).read(); a, b = os.environ["MUTANT"].split("=>")
assert s.count(a) == 1, s.count(a); open(sys.argv[1], "w").write(s.replace(a, b))
PY
fi
sed 's|"../record.h"|"record.h"|' ../test_replay/off.h > "$out/src/off.c" # nothing is recorded here
sed 's|"../rt.h"|"rt.h"|' ../test_map/no_gc.h > "$out/src/no_gc.h"
cd "$out/src" || exit 1
for f in off table pack parts index vindex trees shared versions view journal jproc json desc map escape list flat strings str float big files misc form schema schema_types math fmt acc sim; do
    clang -std=c11 -g -O1 -DZEPTO_RT_VISIBLE -fno-omit-frame-pointer -Wno-everything ${SAN--fsanitize=address,undefined,local-bounds -fno-sanitize-recover=undefined} $([ $f = table ] && echo -Dstore_same=checked_same) -c $f.c -o $f.o || exit 1 &
done
wait
clang ${SAN--fsanitize=address,undefined} -Wl,-stack_size,0x10000000 -o "$out/sim" off.o table.o pack.o parts.o index.o vindex.o trees.o shared.o versions.o view.o journal.o jproc.o json.o desc.o map.o escape.o list.o flat.o strings.o str.o float.o big.o files.o misc.o form.o schema.o schema_types.o math.o fmt.o acc.o sim.o
