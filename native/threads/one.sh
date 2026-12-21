#!/bin/sh
# one.sh TAG SRC OUT: a release program with the runtime of branch mc-threads.
#   TAG b*: as today.   TAG t*: x28 reserved and every changing global relative to it (tstate.py), so a thread can have its own.
#   TAG r*: x28 reserved only, to see what the register costs.   RTX=flags more flags for the runtime (part of the TAG!)
set -e
abs() { echo "$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")"; }
tag=$1 src=$(abs "$2") out=$(abs "$3")
cd "$(dirname "$0")/.."
R=$(pwd -P) T=${MCT:-$R/../../mc-threads}
case $tag in b*) fl= ;; *) fl="-ffixed-x28 -DTHREAD_REG" ;; esac
RT=$R/build/rt$tag RT_FLAGS="$fl $RTX" ZC=1 sh "$T/native/release_test/ll.sh" "$R/../bin/zc" "$src" "$out" > "$out.log" 2>&1 || { tail -5 "$out.log"; exit 1; }
case $tag in t*)
  cat > "$R/build/tmain.s" <<'E2'
.text
.globl _tmain
.p2align 2
_tmain:
  adrp x28, segment$start$__DATA@PAGE
  b _main
E2
  clang -target arm64-apple-macos11 -c "$R/build/tmain.s" -o "$R/build/tmain.o"
  link() { clang -target arm64-apple-macos11 -Wl,-dead_strip -Wl,-e,_tmain -sectcreate __ZLINES __lines "$out.lines" "$1" "$R/build/tmain.o" -o "$2"; }
  link "$out.lto.o" "$out.u"                     # where everything lies
  dsymutil -f "$out.u" -o "$out.dwarf" 2> /dev/null
  "$R/../bin/zc" lltable "$out.dwarf" "$out.lines"
  link "$out.lto.o" "$out.u"
  /usr/bin/python3 "$R/tools/tstate.py" "$out.u" "$out.lto.o" "$out.t.o" >> "$out.log" 2>&1 || { tail -5 "$out.log"; exit 1; }
  link "$out.t.o" "$out"
  for x in "$out.u" "$out"; do nm -n "$x" | grep -i ' [bds] ' | sort > "$x.nm"; done
  cmp "$out.u.nm" "$out.nm" || { echo "globals moved"; exit 1; }
  strip -S "$out" 2> /dev/null || true
  tail -1 "$out.log" ;;
esac
