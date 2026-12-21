#!/bin/sh
# lean.sh OUTDIR: the checkers, compiled from Model.lean as it is now: OUTDIR/replay (traces of sched) and OUTDIR/history (of history.py)
here=$(cd "$(dirname "$0")" && pwd)
P=${LEAN:-$here/../../../../lean/toolchain/bin}
mkdir -p "$1" && out=$(cd "$1" && pwd) && cd "$here/.." || exit 1
export LEAN_PATH="$out"
one() { # FILE NEEDS...: only if something is newer than its .olean
    for d in "$1.lean" $2; do
        case $d in *.lean) ;; *) d="$out/$d.olean" ;; esac
        [ "$out/$1.olean" -nt "$d" ] || { "$P/lean" -o "$out/$1.olean" -c "$out/$1.c" "$1.lean"; return; }
    done
}
one Model "" && one Replay Model && one ReplayMain "Model Replay" || exit 1
[ "$out/replay" -nt "$out/ReplayMain.olean" ] || "$P/leanc" -O2 -o "$out/replay" "$out/Model.c" "$out/Replay.c" "$out/ReplayMain.c"
