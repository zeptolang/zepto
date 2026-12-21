#!/bin/sh
# lean.sh FILE.lean ... : checks files in this order and leaves FILE.olean and FILE.c in the folder build/ beside each of them.
# lean.sh -o PROGRAM FILE.lean ... : links what was checked before to a program.
# LEAN_BIN: the folder of lean and leanc; if it is not set, wt/lean/toolchain/bin in a folder above, or the PATH.
here=$(cd "$(dirname "$0")/.." && pwd -P)
if [ -z "$LEAN_BIN" ]; then
    d=$here
    while [ "$d" != / ] && [ ! -x "$d/lean/toolchain/bin/lean" ]; do d=$(dirname "$d"); done
    if [ -x "$d/lean/toolchain/bin/lean" ]; then LEAN_BIN=$d/lean/toolchain/bin; else LEAN_BIN=$(dirname "$(command -v lean)") || exit 2; fi
fi
export LEAN_PATH="$PWD/build:$here/journal/build" # both folders have a file Model.lean: the one of this folder counts
if [ "$1" = -o ]; then
    out=$2; shift 2; n=0
    for f in "$@"; do set -- "$@" "$(dirname "$f")/build/$(basename "$f" .lean).c"; shift; done
    exec "$LEAN_BIN/leanc" -O2 -o "$out" "$@"
fi
for f in "$@"; do
    b=$(dirname "$f")/build; mkdir -p "$b"
    "$LEAN_BIN/lean" -o "$b/$(basename "$f" .lean).olean" -c "$b/$(basename "$f" .lean).c" "$f" || { echo "FAILED: $f"; exit 1; }
done
