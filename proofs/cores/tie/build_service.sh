#!/bin/sh
# build_service.sh RUNTIME OUT: service.zepto with a runtime folder, by the release build beside it. TARGET=linux/arm64 for the container.
rt=$(cd "$1" && pwd) here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$(dirname "$2")" && out=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
[ "$out" -nt "$here/service.zepto" ] && [ -z "$(find "$rt" -maxdepth 1 -name '*.[ch]' -newer "$out")" ] && exit
t=$(echo "${TARGET:-darwin/arm64}" | tr / -)
(cd "$(dirname "$out")" && for d in "$(basename "$out").rt-$t"*; do [ ! -f "$d/stamp" ] || rm -r -- "./${d:?}"; done) # of an older runtime
zc=${COMPILER:-$here/../../../../multicore/bin/zc}
RT=$out.rt LTO=0 ZC=1 sh "$rt/../release_test/ll.sh" "$zc" "$here/service.zepto" "$out" > "$out.log" 2>&1 || { tail -5 "$out.log"; exit 1; }
