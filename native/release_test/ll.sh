#!/bin/sh
# The release build for tests, on a Mac: ll.sh zepto PROGRAM.zepto OUT
# As it stands it builds as `zepto build --release` does (release/llvm.sh), step by step. The switches of the tests need
# a runtime that is compiled for them, and then Apple's linker or ld.lld joins everything: RT=DIR and one of
#   LTO=0, LTO=1, CHECK=1, STRESS=N, RT_FLAGS, ZEPTO_LL_LINES=0, TARGET=darwin/amd64
#   zepto   the command of a package, or the compiler alone, a file named zc*, which takes the images in native/rt
#   TARGET  darwin/arm64 (the default), darwin/amd64, linux/arm64 or linux/amd64 (linked with the ld.lld of rustup, LLD)
#   RT      where the compiled runtime is kept between builds (DIR-TARGET, -lto, -check); RT_FLAGS go to its compilation
#   LTO=1   link-time optimization with the bitcode of the runtime (with a switch the default), LTO=0 without
#   CHECK=1 the check mode of llgen.zepto: the program tests every promise of the translator and the optimizer
#   ZEPTO_LL_LINES=0 builds without the lines "at file:line in fn"
#   ZEPTO_LL_HINTS=tbaa,-const,...  switches hints on and off (llgen.zepto)
# What lies between stays beside OUT: OUT.ll, OUT.o, and OUT.native, the program of the own generator for the same
# system on ARM64 (it has no x86-64).
set -e
here=$(cd "$(dirname "$0")" && pwd) src=$2 out=$3
case $(basename "$1") in
zc*) lib=$here/../rt zc=$1 ;;
*) lib=$(dirname "$(realpath "$1")")/../lib/zepto zc=$lib/zc ;;
esac
[ -x "$zc" ] || { echo "ll.sh: no compiler $zc" >&2; exit 2; }
export TARGET=${TARGET:-darwin/arm64}
os=${TARGET%/*}
case $TARGET in
darwin/arm64) triple=arm64-apple-macos11 ;; darwin/amd64) triple=x86_64-apple-macos11 ;;
linux/arm64) triple=aarch64-linux-gnu ;; linux/amd64) triple=x86_64-linux-gnu ;;
*) echo "ll.sh: no target $TARGET" >&2; exit 1 ;;
esac
if [ -z "$LTO$CHECK$STRESS$RT_FLAGS" ] && [ "$ZEPTO_LL_LINES" != 0 ] && [ $TARGET != darwin/amd64 ]; then
    arch=${TARGET#*/}
    case $TARGET in darwin/arm64) cpu="-target aarch64-linux-gnu -mcpu=apple-m1 -ffixed-x18" ;; *) cpu="-target $triple" ;; esac
    ZEPTO_TARGET=$os/arm64 "$zc" build "$src" -o "$out.native" --rt "${ZEPTO_RT:-$lib/rt_arm64.elf}" --tls "$lib/tls_arm64.elf"
    "$zc" build --release --inline "$lib/rt_inline.ll" "$src" -o "$out.ll" --target $os/arm64 --rt "$lib/rt_arm64.elf"
    "${ZEPTO_CLANG:-clang}" $cpu -O2 -ffp-contract=off -fno-pic -Wno-override-module -mllvm -hotcoldsplit-threshold=1000000 -mllvm -force-target-max-scalar-interleave=1 -mllvm -enable-constraint-elimination=0 -x ir -c "$out.ll" -o "$out.o"
    "$zc" link --release "$out.o" -o "$out" --target $TARGET --rt "$lib/rt_$arch.elf" --tls "$lib/tls_$arch.elf"
    exit
fi
rt=${RT:?}-$os-${TARGET#*/}; lto=
[ "${LTO:-1}" = 0 ] || { rt=$rt-lto; lto=-flto; }
[ -z "$CHECK" ] || { rt=$rt-check; export ZEPTO_LL_CHECK=1; }
want=$(sh "$here/rt.sh" --stamp $lto $RT_FLAGS)
if [ ! -f "$rt/web.o" ]; then
    sh "$here/rt.sh" "$rt" $lto $RT_FLAGS
elif [ "$(cat "$rt/stamp" 2> /dev/null)" != "$want" ]; then
    echo "ll.sh: the runtime in $rt was made from other sources or flags (stamp $(cat "$rt/stamp" 2> /dev/null || echo none), now $want): use another RT" >&2
    exit 1
fi
lld=${LLD:-$(ls "$HOME"/.rustup/toolchains/stable-*/lib/rustlib/*/bin/rust-lld 2> /dev/null | head -1)}
[ "$os" = darwin ] || [ -x "$lld" ] || { echo "ll.sh: no ld.lld (LLD)" >&2; exit 1; }
export ZEPTO_TARGET=$os/arm64 ZEPTO_RT="${ZEPTO_RT:-$lib/rt_arm64.elf}" ZEPTO_TLS="$lib/tls_arm64.elf"
"$zc" build "$src" -o "$out.native"
"$zc" build --release "$src" -o "$out.ll" --tls "$lib/tls_${TARGET#*/}.elf"
# The processor that clang compiles for, as it writes it into the functions of the runtime: LLVM inlines a function
# only into one that has the same.
cpu=$rt/cpu.txt
[ -f "$cpu" ] || echo 'void f(void) {}' | clang -target $triple -O2 -S -emit-llvm -x c - -o - | grep -o '"target-[a-z]*"="[^"]*"' | tr '\n' ' ' > "$cpu"
sed -i '' "s/ \"disable-tail-calls\"/ $(cat "$cpu")&/" "$out.ll"
# splitting cold code would move the failing parts of a function into one of their own, without their places
# -ffp-contract=off: the .ll asks for no fusing, and nothing may add any (the same objects as without it today)
clang -target $triple -O2 -mllvm -enable-constraint-elimination=0 -Wno-override-module -Xclang -fno-split-cold-code -ffp-contract=off $lto -c "$out.ll" -o "$out.o"
lines=yes
[ "$ZEPTO_LL_LINES" != 0 ] || lines=
strip=
# link OUTPUT TABLE OBJECTS...: the table goes into a section of its own behind all others, so that it moves no code.
link() {
    o=$1 t=$2; shift 2
    if [ "$os" = darwin ]; then
        clang -target $triple -Wl,-dead_strip ${lines:+-sectcreate __ZLINES __lines "$t"} "$@" -o "$o"
    else
        if [ -n "$lines" ]; then
            printf '.section .zepto_lines,"aw"\n.p2align 3\n.globl zepto_lines\nzepto_lines:\n.incbin "%s"\n' "$t" > "$o.lines.s"
            clang -target $triple -c "$o.lines.s" -o "$o.lines.o"
            set -- "$@" "$o.lines.o"
        fi
        "$lld" -flavor gnu -static -z noexecstack --gc-sections ${lto:+--lto-O2 -mllvm -hot-cold-split=false} $strip -o "$o" "$rt/start.o" "$@"
    fi
}
# the objects, as the arguments of the script (the paths may have spaces)
set -- "$out.o"
for f in "$rt"/*.o; do [ "$f" = "$rt/start.o" ] || set -- "$@" "$f"; done
if [ -n "$lto" ] && [ "$os" = darwin ]; then # the first link of LTO is only there for the object file that it makes of everything
    clang -target $triple -O2 -flto -Wl,-mllvm,-hot-cold-split=false -Wl,-dead_strip -Wl,-object_path_lto,"$out.lto.o" "$@" -o "$out"
    set -- "$out.lto.o"
fi
if [ -z "$lines" ]; then
    link "$out" /dev/null "$@"
    exit
fi
# Link, read the debug information (on macOS after dsymutil has linked it), make the table, and link again with it:
# the addresses of the first program hold for the second.
echo > "$out.lines"
link "$out" "$out.lines" "$@"
if [ "$os" = darwin ]; then
    dsymutil -f "$out" -o "$out.dwarf" 2> /dev/null
    "$zc" lltable "$out.dwarf" "$out.lines"
else
    "$zc" lltable "$out" "$out.lines"
fi
[ "$(wc -c < "$out.lines")" -ge 24 ] && [ "$(od -An -tu4 -N4 "$out.lines" | tr -d ' ')" -gt 0 ] || { echo "ll.sh: the table of lines is empty" >&2; exit 1; }
cp "$out" "$out.first"
strip=--strip-debug
link "$out" "$out.lines" "$@"
if [ "$os" = darwin ]; then strip -S "$out" 2> /dev/null || true; fi
# The code must not have moved.
code() { "$zc" lltable -code "$1"; }
[ "$(code "$out")" = "$(code "$out.first")" ] || { echo "ll.sh: the code moved when the table of lines was added" >&2; exit 1; }
