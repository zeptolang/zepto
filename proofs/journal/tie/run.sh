#!/bin/sh
# run.sh [SECONDS=20] [FIRST=1]             both variants of the C code (today; fixed: with journal-fix.patch) against Model.lean,
#                                           for so long each, from the run number FIRST on; on a Mac
# run.sh write VARIANT SECONDS FIRST >FILE  only the C part, also on Linux, where there is no Lean
# run.sh check <FILE                        such a file against the model, on a Mac
# run.sh one VARIANT NUMBER                 the lines of one run (drive.c says what they mean), after one of the first two
# RT=DIR: another native/rt; O=DIR: where to build it. LEAN_BIN: see lean.sh. More than a minute or so: through taskpolicy -c background nice.
cd "$(dirname "$0")/.." || exit 2
o=${O:-build/tie-$(uname)}
lean() { # build/replay, from the model as it is now
    files="Model.lean Walk.lean Small.lean Replay.lean ReplayMain.lean"
    [ -z "$(find $files -newer build/replay 2>&1)" ] && return
    sh lean.sh $files && sh lean.sh -o build/replay.new $files && mv build/replay.new build/replay # another run may still use the old one
}
case $1 in
write) sh tie/build.sh "$o" >&2 && "$o/drive-$2" "$2" "$4" "$3s" ;;
check) lean >&2 && build/replay ;;
one) "$o/drive-$2" "$2" "$3" 1 | tr '\t' '|' ;;
*) lean && sh tie/build.sh "$o" || exit 1
    bad=0
    for v in today fixed; do [ ! -x "$o/drive-$v" ] || "$o/drive-$v" $v "${2:-1}" "${1:-20}s" | build/replay || bad=1; done
    exit $bad ;;
esac
