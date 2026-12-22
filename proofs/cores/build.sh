#!/bin/sh
P="$1"; mkdir -p build; export LEAN_PATH=build
for f in Model Explore Cases Main; do "$P/lean" -o build/$f.olean -c build/$f.c $f.lean || exit 1; done
"$P/leanc" -O2 -o build/explore build/Model.c build/Explore.c build/Cases.c build/Main.c
