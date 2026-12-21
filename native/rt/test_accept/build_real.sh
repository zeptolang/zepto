#!/bin/sh
# build_real.sh OUT [HISTORY=1000]   in the container: the runtime with the flags of build.sh and real.c
out=$1 history=${2:-1000}
cd "$(dirname "$0")" || exit 1
mkdir -p "$out/src" && cp ../*.c ../*.h "$out/src/" && cp acc.c acc.h real.c "$out/src/"
cd "$out/src" || exit 1
sed -i "s/ + 1000; }/ + $history; }/" journal.c && grep -q " + $history; }" journal.c || exit 1
# with ACC_STRESS=n a collection runs at every n-th allocation, so whatever the collector cannot see is gone at once
sed -i 's/^void \*rt_alloc(u64 size, int kind) {/i64 acc_stress;\nstatic i64 acc_count;\nvoid *rt_alloc(u64 size, int kind) {\n    if (acc_stress \&\& ++acc_count % acc_stress == 0) rt_gc();/' gc.c
CFLAGS="-std=c11 -O2 -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffixed-x18 -ffp-contract=off -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno -DZEPTO_RUNTIME_TESTS -DSTORE_POISON $MORE"
for f in table journal acc real $(ls ../src | sed -n 's/\.c$//p' | grep -v -x -e table -e journal -e acc -e real); do gcc $CFLAGS -Wall -Wextra -c $f.c -o $f.o || exit 1 & done
wait
gcc -o "$out/real" ./*.o
