#!/bin/sh
# The trial of the release build on a Mac: RT=DIR ll.sh zepto PROGRAM.zepto OUT
#   RT      where the compiled runtime is kept between builds (DIR, and DIR-lto for LTO); RT_FLAGS go to its compilation
#   VIA=ll  (default) straight to LLVM IR; VIA=c through C with the same clang and the same objects of the runtime
#   LTO=1   link-time optimization with the bitcode of the runtime
#   CHECK=1 the check mode of llgen.go: the program tests every promise of the translator and the optimizer
#   ZEPTO_LL_HINTS=tbaa,-const,...  switches hints on and off (llgen.go)
# What lies between stays beside OUT: OUT.ll (or OUT.c), OUT.o, and OUT.native, the program of the own generator.
set -e
here=$(cd "$(dirname "$0")" && pwd) z=$1 src=$2 out=$3
rt=${RT:?}; lto=
[ -z "$LTO" ] || { rt=$rt-lto; lto=-flto; }
[ -z "$CHECK" ] || { rt=$rt-check; export ZEPTO_LL_CHECK=1; }
[ -f "$rt/web.o" ] || sh "$here/rtmac.sh" "$rt" $lto $RT_FLAGS
export ZEPTO_TARGET=darwin/arm64
if [ "$VIA" = c ]; then
    ZEPTO_C=$out.c "$z" build --native "$src" -o "$out.native"
    clang -O2 -std=gnu11 -w -fno-strict-aliasing -ffp-contract=off -fno-math-errno -fwrapv $lto -c "$out.c" -o "$out.o"
else
    ZEPTO_LL=$out.ll "$z" build --native "$src" -o "$out.native"
    # The processor that clang compiles for, as it writes it into the functions of the runtime: LLVM inlines a function
    # only into one that has the same.
    cpu=$rt/cpu.txt
    [ -f "$cpu" ] || echo 'void f(void) {}' | clang -O2 -S -emit-llvm -x c - -o - | grep -o '"target-[a-z]*"="[^"]*"' | tr '\n' ' ' > "$cpu"
    sed -i '' "s/ \"disable-tail-calls\"/ $(cat "$cpu")&/" "$out.ll"
    clang -O2 -Wno-override-module $lto -c "$out.ll" -o "$out.o"
fi
clang -O2 $lto -Wl,-dead_strip "$out.o" "$rt"/*.o -o "$out"
