#!/bin/sh
# selfgen/tests/diff.sh in N parts (PART=0/N ... PART=N-1/N), each a short run, with BIN=1 and the
# other settings of the environment (SEED, ONLY, RANDOM_N, ...). The log of part K is
# build/parts/part-K.txt; the last lines say how many parts ran and how many programs they compared, and
# PARTS OK only if every part ended with its own complete count and no difference.
#   selfgen/tests/parts.sh 10
n=${1:?usage: parts.sh N}
cd "$(dirname "$0")/../.." || exit 2
mkdir -p build/parts
rm -f build/parts/part-*.txt
bad=0 done=0 progs=0
k=0
while [ $k -lt "$n" ]; do
    env BIN=1 PART=$k/$n sh selfgen/tests/diff.sh > build/parts/part-$k.txt 2>&1
    st=$?
    [ $st -eq 3 ] || bad=1  # a part is always incomplete (3); 1 is a difference, others a failure
    grep -q DIFFERENT build/parts/part-$k.txt && bad=1
    m=$(sed -n "s/^part $k\/$n: programs //p" build/parts/part-$k.txt | tr ',' '\n' | awk '{s += $NF} END {print s}')
    grep -q '^всего: совпало' build/parts/part-$k.txt && [ -n "$m" ] && { done=$((done + 1)); progs=$((progs + m)); }
    echo "part $k/$n: exit $st, $(grep '^всего' build/parts/part-$k.txt)"
    k=$((k + 1))
done
echo "частей $done из $n, программ $progs (zc's command line is checked in every part besides)"
if [ $bad -eq 0 ] && [ $done -eq "$n" ]; then echo "PARTS OK"; else echo "PARTS FAILED"; exit 1; fi
