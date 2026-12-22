#!/bin/sh
# Does the store of a runtime do what Model.lean says?
#   run.sh [fixed] [SECONDS=20] | [fixed] linux [SECONDS] | mutants [SECONDS [NAME or FILE.patch...]] | check FILE...
#   A  sched.c: the real store under random schedules; Replay.lean makes every step in the model and compares
#   B  history.py: parallel clients of a whole server, also killed; History.lean looks for the order that explains what they saw
# `fixed`: with mc_store-fix.patch. `linux`: in the container, which has no Lean: what A and B leave there is checked on the Mac.
# `mutants`: do A or B notice small mistakes in the repaired store? (in the container too)  `check`: a trace or history from elsewhere.
# Exit code 0: everything agrees, but for what is known.
# RUNTIME=DIR (native/rt, with release_test and x86 beside it), STORE=mc.c (what this runtime calls its store), BUILD=DIR, SEED=N,
# LATER=--later (a word for bin/heavy: every other job in the container goes first).
#
# Known mistakes of the prototype (branch mc-proto). 1 to 3 are in no run but their own; `fixed` puts mc_store-fix.patch into a copy of the
# runtime and lets them happen everywhere: then nothing may differ.
#   1  a route stores a list that equals the old one and then fails: the row keeps a list that is given back (mc_restore, mc_ended)
#   2  the same in a request without an arena (64 are held): the row points into the memory of one process (mc_walk)
#   3  a reader that stands still twice in mc_begin announces an epoch that it read from a block that was given back
#   4  a worker dies while it has the lock: the journal process waits for the lock, does not see it, and the server hangs (web.c, mc_batch)
# and where it does less than the model on purpose or not yet: counted by the checkers, never an error
#      the clock of a reading route may be ahead of a change that it does not see (rule clockCapped)
#      `fetch` does not wait for the disk (rule effectWaits; `send` does wait, the model has one rule for both)
#      a section after a pause that looks at no table takes no lock, so its answer does not wait for what the route has seen before
ulimit -c 0 # a store that dies would leave gigabytes
here=$(cd "$(dirname "$0")" && pwd) wt=$(cd "$(dirname "$0")/../../../.." && pwd) bad=0
rt=$(cd "${RUNTIME:-$wt/mc-proto/native/rt}" && pwd) || exit 2
mkdir -p "${BUILD:-$here/../build/tie}" && b=$(cd "${BUILD:-$here/../build/tie}" && pwd) || exit 2
fix= os=; [ "$1" != fixed ] || { fix=-fixed; shift; }
[ "$(uname -s)" = Darwin ] || os=-linux
slow() { if [ "$os" ]; then nice -n 10 "$@"; else taskpolicy -c background nice -n 10 "$@"; fi; }
capped() { if [ "$os" ]; then slow "$@"; else slow "$wt/bin/memcap" -g 1.5 "$@"; fi; }
service() { TARGET=${1:-darwin/arm64} slow sh "$here/build_service.sh" "$rt" "$b/service$fix${1:+-linux}" || exit 2; } # [linux/arm64]
checkers() { slow sh "$here/checkers.sh" "$b" || exit 2; }
check() { # FILE: a trace or a history, by its first word
    case $(head -c 5 "$1") in "case ") "$b/replay" < "$1" ;; "run "*) "$b/history" "$1" ;; *) echo "BAD $1: nothing in it"; false ;; esac
}
trace() { # FILE KNOWN SECONDS [SEED CASES]: A, added to FILE; if a process of the store dies, the trace says so
    f=$1 k=$2 s=$3; shift 3; [ $# != 0 ] || set -- "${SEED:-1}"
    mkdir -p "$b/data$os"; SCHED_KNOWN=$k capped "$b/store$fix$os/sched" "$b/data$os" "$s" "$@" >> "$f" 2> "$b/sched.err"
}
history() { f=$1; shift; capped python3 "$here/history.py" "$b/service$fix$os" "$f" --seed "${SEED:-1}" "$@"; } # FILE OPTIONS...: B
both() { # SECONDS: A and B
    rm -f "$b/ab$fix$os.trace" "$b/ab$fix$os.history"
    slow sh "$here/build.sh" "$rt" "$b/store$fix$os" || exit 2
    if [ "$fix" ]; then trace "$b/ab$fix$os.trace" 9 "$1"; trace "$b/ab$fix$os.trace" 13 "$(($1 / 3 + 1))"; else trace "$b/ab$os.trace" 0 "$1"; fi
    history "$b/ab$fix$os.history" --rounds "$(($1 / 2 + 1))" --secs 1 ${fix:+--known 1}
}
repair() { # a copy of the runtime with the patch; only what is new is copied, so that what was built stays
    to=$b/fixed/native; mkdir -p "$to/rt" "$to/x86" "$to/release_test" "$b/new"
    for d in rt x86 release_test; do for f in "$rt/../$d"/*.*; do
        n=$b/new/$(basename "$f"); cp "$f" "$n"
        case $f in */mc_store.h) patch -s "$n" < "$here/mc_store-fix.patch" || exit 2 ;; esac
        cmp -s "$n" "$to/$d/$(basename "$f")" || cp "$n" "$to/$d/"
    done; done
    rm -r -- "${b:?}/new"; rt=$to/rt
}
results() { for f in "$b/ab$fix$os.trace" "$b/ab$fix$os.history"; do check "$f" || bad=1; done; }
known() { echo "    known mistake $1: $(if [ "$2" = 0 ]; then echo not seen this time; else echo still there; fi)"; } # NUMBER 0|1

if [ "$os" ]; then both "${1:-20}"; exit; fi # its files are checked on the Mac
case ${1:-20} in
check) checkers; shift; for f; do check "$f" || bad=1; done ;;
mutants) fix=-fixed; repair; checkers; service linux/arm64; shift; python3 "$here/mutants.py" "$rt" "$b" "$@" || bad=1 ;;
linux)
    [ ! "$fix" ] || repair; checkers; service linux/arm64
    "$wt/bin/heavy" $LATER env RUNTIME="$rt" STORE="$STORE" BUILD="$b" SEED="$SEED" sh "$here/run.sh" ${fix:+fixed} "${2:-20}"
    os=-linux; results ;;
*[!0-9]*) sed -n '2,9p' "$0"; exit 2 ;;
*)
    [ ! "$fix" ] || repair; checkers; service; both "${1:-20}"
    results; [ ! "$fix" ] || exit $bad
    for k in "1 1 1" "2 1 1" "3 10 1"; do # number, seed, cases: schedules that show it
        set -- $k; rm -f "$b/known"; trace "$b/known" "$1" 1 "$2" "$3"; check "$b/known" > "$b/known.out"; known "$1" $?; grep mc_begin: "$b/known.out"
    done
    history "$b/known" --rounds 1 --secs .4 --known 4; known 4 "$(grep -c '^hangs' "$b/known")" ;;
esac
exit $bad
