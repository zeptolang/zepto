#!/bin/sh
# run_sim.sh OUT [SEEDS=24] [N=1000]     random transactions against the model, on the Mac with sanitizers, with and without arenas,
#                                        and without room for any index or, at times, for one: the same answers, and the same file
out=$1 seeds=${2:-24} n=${3:-1000}
cd "$(dirname "$0")" || exit 1
mkdir -p "$out/r"
one() {
    python3 model.py gen "$1" "$n" "$out/r/$1.txt"
    for a in "" arena none some; do
        "$out/sim" script "$out/r/$1.txt" $a > "$out/r/$1.out" 2> "$out/r/$1.err" || { echo "seed $1 $a: ended with $?"; grep -m1 SUMMARY "$out/r/$1.err"; }
        echo "seed $1 $a: $(python3 model.py check "$out/r/$1.txt" "$out/r/$1.out" | cut -c1-500)"
        written=$(grep "^sim: written" "$out/r/$1.err")
        [ -n "$a" ] || first=$written
        [ -n "$written" ] && [ "$written" = "$first" ] || echo "seed $1 $a: another file than with indexes"
    done
}
for s in $(seq "$seeds"); do one "$s" & [ $((s % 8)) = 0 ] && wait; done
wait
