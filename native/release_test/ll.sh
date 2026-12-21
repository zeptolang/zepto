#!/bin/sh
# The trial of the release build, on a Mac: RT=DIR ll.sh zepto PROGRAM.zepto OUT
#   zepto   the compiler: zc (selfll/, also when ZC=1) writes the .ll with `zc build --release` and the table of lines
#           with `zc lltable`; a zepto of branch release-full (the Go translator, frozen) with ZEPTO_LL and lltable
#   TARGET  darwin/arm64 (the default), darwin/amd64, linux/arm64 or linux/amd64 (linked with the ld.lld of rustup, LLD)
#   RT      where the compiled runtime is kept between builds (DIR-TARGET, -lto, -check); RT_FLAGS go to its compilation
#   VIA=ll  (default) straight to LLVM IR; VIA=c through C with the same clang and the same objects of the runtime
#   TLS_BLOB  the TLS part of fetch (default: native/rt/tls_arm64.elf or tls_amd64.elf, by TARGET)
#   LTO=0   no link-time optimization with the bitcode of the runtime (it is on by default: format, lcs, trees and
#           words of wt/postbench run 5-12% faster, the others the same, and a program takes about 0.5 s to build)
#   CHECK=1 the check mode of llgen.go: the program tests every promise of the translator and the optimizer
#   LLTABLE=PROGRAM  writes the table of the lines "at file:line in fn" (lltable/main.go; default: lltable beside zepto);
#           ZEPTO_LL_LINES=0 builds without them
#   ZEPTO_LL_HINTS=tbaa,-const,...  switches hints on and off (llgen.go)
# What lies between stays beside OUT: OUT.ll (or OUT.c), OUT.o, and OUT.native, the program of the own generator for the
# same system on ARM64 (it has no x86-64).
set -e
here=$(cd "$(dirname "$0")" && pwd) z=$1 src=$2 out=$3
case ${ZC:-$(basename "$z")} in zc* | 1) zc=1 ;; *) zc= ;; esac
export TARGET=${TARGET:-darwin/arm64}
os=${TARGET%/*}
case $TARGET in
darwin/arm64) triple=arm64-apple-macos11 ;; darwin/amd64) triple=x86_64-apple-macos11 ;;
linux/arm64) triple=aarch64-linux-gnu ;; linux/amd64) triple=x86_64-linux-gnu ;;
*) echo "ll.sh: no target $TARGET" >&2; exit 1 ;;
esac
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
export ZEPTO_TARGET=$os/arm64
if [ "$VIA" = c ]; then
    [ -z "$zc" ] || { echo "ll.sh: zc has no translator to C (VIA=c)" >&2; exit 1; }
    ZEPTO_C=$out.c "$z" build --native "$src" -o "$out.native"
    clang -target $triple -O2 -std=gnu11 -w -fno-strict-aliasing -ffp-contract=off -fno-math-errno -fwrapv -fno-omit-frame-pointer $lto -c "$out.c" -o "$out.o"
else
    if [ -n "$zc" ]; then
        export ZEPTO_RT="${ZEPTO_RT:-$here/../rt/rt_arm64.elf}"
        "$z" build "$src" -o "$out.native"
        # the TLS part of fetch is code for the processor of the target
        "$z" build --release --tls "${TLS_BLOB:-$here/../rt/tls_${TARGET#*/}.elf}" "$src" -o "$out.ll"
    else
        ZEPTO_LL=$out.ll "$z" build --native "$src" -o "$out.native"
        case $TARGET in */amd64) ! grep -q '^@ztls.text = ' "$out.ll" || { echo "ll.sh: $src uses fetch, whose TLS part exists only for ARM64 in the Go translator: no release build for $TARGET" >&2; exit 1; } ;; esac
    fi
    # The processor that clang compiles for, as it writes it into the functions of the runtime: LLVM inlines a function
    # only into one that has the same.
    cpu=$rt/cpu.txt
    [ -f "$cpu" ] || echo 'void f(void) {}' | clang -target $triple -O2 -S -emit-llvm -x c - -o - | grep -o '"target-[a-z]*"="[^"]*"' | tr '\n' ' ' > "$cpu"
    sed -i '' "s/ \"disable-tail-calls\"/ $(cat "$cpu")&/" "$out.ll"
    # splitting cold code would move the failing parts of a function into one of their own, without their places (only
    # Apple's clang does it at -O2 and knows the switch)
    case $(clang --version) in *Apple*) nosplit='-Xclang -fno-split-cold-code' ;; *) nosplit= ;; esac
    # -ffp-contract=off: the .ll asks for no fusing, and nothing may add any (the same objects as without it today)
    clang -target $triple -O2 -Wno-override-module $nosplit -ffp-contract=off $lto -c "$out.ll" -o "$out.o"
fi
lines=yes
[ "$VIA" != c ] && [ "$ZEPTO_LL_LINES" != 0 ] || lines=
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
table=${LLTABLE:-$(dirname "$z")/lltable}
# tab FILE OUT / tab -code PROGRAM: the table of lines, or where the code is
tab() { if [ -n "$zc" ]; then "$z" lltable "$@"; else "$table" "$@"; fi; }
[ -n "$zc" ] || [ -x "$table" ] || { echo "ll.sh: no program for the table of lines: $table (LLTABLE, or ZEPTO_LL_LINES=0)" >&2; exit 1; }
echo > "$out.lines"
link "$out" "$out.lines" "$@"
if [ "$os" = darwin ]; then
    dsymutil -f "$out" -o "$out.dwarf" 2> /dev/null
    tab "$out.dwarf" "$out.lines"
else
    tab "$out" "$out.lines"
fi
[ "$(wc -c < "$out.lines")" -ge 24 ] && [ "$(od -An -tu8 -N8 "$out.lines" | tr -d ' ')" -gt 0 ] || { echo "ll.sh: the table of lines is empty" >&2; exit 1; }
cp "$out" "$out.first"
strip=--strip-debug
link "$out" "$out.lines" "$@"
if [ "$os" = darwin ]; then strip -S "$out" 2> /dev/null || true; fi
# The code must not have moved.
code() { tab -code "$1"; }
[ "$(code "$out")" = "$(code "$out.first")" ] || { echo "ll.sh: the code moved when the table of lines was added" >&2; exit 1; }
