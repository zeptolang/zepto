#!/bin/sh
# The acceptance of table.c and journal.c, apart from the tests of their authors (test_table).
#   run.sh mac OUT                 sanitizers on a simulated system: the model, crashes at every call, failing memory, damage
#   run.sh linux ZEPTO OUT         in the container: the real runtime beside the Go build (zepto 0.2.4 or later)
# Found on 2026-12-21 and expected to fail until it is corrected: `sim script ... arena` (tx_undo allocates in the memory of
# the request), `sim alloc` (table_add and delete_row change the table before they note the undo), own_data.py, ids.py.
# UNDO_FIXED=1 and ALLOC_FIXED=12 build a copy with the first two corrected, to look behind them.
here=$(cd "$(dirname "$0")" && pwd)
case $1 in
mac)
    o=$2; mkdir -p "$o" && cd "$here" || exit 1
    sh build_sim.sh "$o/whole" && sh build_sim.sh "$o/short" 6 || exit 1
    sh run_sim.sh "$o/whole"
    for s in 101 102; do python3 model.py gen $s 60 "$o/$s.txt" crash; "$o/short/sim" crash "$o/$s.txt" 1 2>/dev/null; done
    python3 model.py gen 103 150 "$o/103.txt" notry; "$o/short/sim" alloc "$o/103.txt" | cut -c1-600
    "$o/whole/sim" regress
    ;;
linux)
    z=$(cd "$(dirname "$2")" && pwd)/$(basename "$2") o=$3; mkdir -p "$o/z"; o=$(cd "$o" && pwd); cd "$here" || exit 1
    sh build_real.sh "$o/r" && cp acc.zepto "$o/z/main.zepto" && ZEPTO_RUNTIME_TESTS=1 "$z" build "$o/z/main.zepto" -o "$o/acc_go" || exit 1
    for s in 1 2 3 4; do python3 exchange.py "$o/acc_go" "$o/r/real" $s 12 60 $([ $((s % 2)) = 0 ] && echo arena); done
    python3 folder.py "$o/acc_go" "$o/r/real" | tail -1
    python3 damage.py "$o/acc_go" "$o/r/real" 1 4000
    python3 own_data.py "$o/r/real"; python3 ids.py "$o/acc_go" "$o/r/real"
    for s in 1 2 3; do python3 model.py gen 30$s 300 "$o/$s.txt" mem; done; sh stress.sh "$o/r" "$o/1.txt" "$o/2.txt" "$o/3.txt"
    "$o/r/real" many 1000000 1000
    ;;
*) sed -n 2,7p "$0"; exit 2 ;;
esac
