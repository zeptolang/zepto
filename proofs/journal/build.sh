#!/bin/sh
P="$1"; mkdir -p build; export LEAN_PATH=build
for f in Model Walk Small SmallMain; do "$P/lean" -o build/$f.olean -c build/$f.c $f.lean || exit 1; done
"$P/leanc" -O2 -o build/small build/Model.c build/Walk.c build/Small.c build/SmallMain.c
