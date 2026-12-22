#!/bin/sh
# checkers.sh OUTDIR: the Lean programs of the comparison: OUTDIR/replay (traces of sched.c), OUTDIR/history (what history.py wrote)
cd "$(dirname "$0")/.." || exit 2 # proofs/cores: ../journal/lean.sh looks for what was checked before in build/ there
lean=../journal/lean.sh last=../journal/build/Walk.olean
[ -f $last ] || (cd ../journal && sh lean.sh Walk.lean) || exit 1
for f in Model.lean Reclaim.lean Replay.lean ReplayMain.lean tie/History.lean; do # only what has changed, and what comes after it
    o=$(dirname "$f")/build/$(basename "$f" .lean).olean
    if [ ! "$o" -nt "$f" ] || [ "$last" -nt "$o" ]; then sh "$lean" "$f" || exit 1; fi
    last=$o
done
[ "$1/history" -nt "$last" ] && [ "$1/history" -nt build/ReplayMain.olean ] && exit # it is linked last
sh "$lean" -o "$1/replay" ../journal/Walk.lean Model.lean Reclaim.lean Replay.lean ReplayMain.lean &&
    sh "$lean" -o "$1/history" Model.lean tie/History.lean
