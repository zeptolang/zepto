#!/bin/sh
# builds ./_build/oracle
set -e
cd "$(dirname "$0")"
mkdir -p _build
for f in big ast lexer parser value lib check main; do [ -f src/$f.ml ] && cp src/$f.ml _build/; done
cd _build
S=""; for f in big ast lexer parser value lib check main; do [ -f $f.ml ] && S="$S $f.ml"; done
ocamlopt -O3 -w -a -I +unix unix.cmxa $S -o oracle 2>&1 | grep -v "options -O3" || true
