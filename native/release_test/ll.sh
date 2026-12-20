#!/bin/sh
# The trial of the release build on a Mac: RT=DIR ll.sh zepto PROGRAM.zepto OUT
#   RT      where the compiled runtime is kept between builds (DIR, and DIR-lto for LTO); RT_FLAGS go to its compilation
#   VIA=ll  (default) straight to LLVM IR; VIA=c through C with the same clang and the same objects of the runtime
#   LTO=1   link-time optimization with the bitcode of the runtime
#   CHECK=1 the check mode of llgen.go: the program tests every promise of the translator and the optimizer
#   LLTABLE=PROGRAM  writes the table of the lines "at file:line in fn" (lltable/main.go; default: lltable beside zepto);
#           ZEPTO_LL_LINES=0 builds without them
#   ZEPTO_LL_HINTS=tbaa,-const,...  switches hints on and off (llgen.go)
# What lies between stays beside OUT: OUT.ll (or OUT.c), OUT.o, and OUT.native, the program of the own generator.
set -e
here=$(cd "$(dirname "$0")" && pwd) z=$1 src=$2 out=$3
rt=${RT:?}; lto=
[ -z "$LTO" ] || { rt=$rt-lto; lto=-flto; }
[ -z "$CHECK" ] || { rt=$rt-check; export ZEPTO_LL_CHECK=1; }
want=$(sh "$here/rtmac.sh" --stamp $lto $RT_FLAGS)
if [ ! -f "$rt/web.o" ]; then
    sh "$here/rtmac.sh" "$rt" $lto $RT_FLAGS
elif [ "$(cat "$rt/stamp" 2> /dev/null)" != "$want" ]; then
    echo "ll.sh: the runtime in $rt was made from other sources or flags (stamp $(cat "$rt/stamp" 2> /dev/null || echo none), now $want): use another RT" >&2
    exit 1
fi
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
    # splitting cold code would move the failing parts of a function into one of their own, without their places
    clang -O2 -Wno-override-module -Xclang -fno-split-cold-code $lto -c "$out.ll" -o "$out.o"
fi
if [ "$VIA" = c ] || [ "$ZEPTO_LL_LINES" = 0 ]; then
    clang -O2 $lto -Wl,-dead_strip "$out.o" "$rt"/*.o -o "$out"
    exit
fi
# With LTO the first link is only there for the object file that it makes of everything.
if [ -n "$LTO" ]; then
    clang -O2 -flto -Wl,-mllvm,-hot-cold-split=false -Wl,-dead_strip -Wl,-object_path_lto,"$out.lto.o" "$out.o" "$rt"/*.o -o "$out"
    set -- "$out.lto.o"
else
    set -- "$out.o" "$rt"/*.o
fi
# Link, let dsymutil link the debug information, make the table, and link again with the table. It has a segment of its
# own behind the others, so it moves nothing: the addresses of the first program hold for the second. -S leaves out the
# notes for the debugger.
table=${LLTABLE:-$(dirname "$z")/lltable}
[ -x "$table" ] || { echo "ll.sh: no program for the table of lines: $table (LLTABLE, or ZEPTO_LL_LINES=0)" >&2; exit 1; }
echo > "$out.lines"
clang -Wl,-dead_strip -sectcreate __ZLINES __lines "$out.lines" "$@" -o "$out"
dsymutil -f "$out" -o "$out.dwarf" 2> /dev/null
"$table" "$out.dwarf" "$out.lines"
[ "$(wc -c < "$out.lines")" -ge 24 ] && [ "$(od -An -tu8 -N8 "$out.lines" | tr -d ' ')" -gt 0 ] || { echo "ll.sh: the table of lines is empty" >&2; exit 1; }
clang -Wl,-dead_strip -Wl,-S -sectcreate __ZLINES __lines "$out.lines" "$@" -o "$out"
