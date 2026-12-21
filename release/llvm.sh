#!/bin/sh
# The build through LLVM: `zepto build --release`, and every build for x86-64, for which the compiler has no generator.
#   llvm.sh build|test PATH OUT TARGET        TARGET is darwin/arm64, linux/arm64 or linux/amd64
# zc writes the program as LLVM IR; clang compiles it, and once per clang the runtime (rt-src/, C without a libc); then
# everything is linked, with ld.lld for Linux and with Apple's linker for macOS. The program is static and needs nothing
# installed where it runs, as every Zepto program.
#   ZEPTO_CLANG, ZEPTO_LLD   the programs to use instead of those found in PATH
#   ZEPTO_CACHE              where the compiled runtime is kept (default ~/.cache/zepto); it may be deleted at any time
#   ZEPTO_RT_FLAGS           more options for the compilation of the runtime, for its tests
# This is native/release_test/ll.sh, made to run on Linux too and with nothing but clang and lld.
set -e
lib=$(cd "$(dirname "$0")" && pwd)
cmd=$1 path=$2 out=$3 target=$4
least=18 # tested with 19, 20, 21 and 22; the IR and the options need nothing that 18 (Ubuntu 24.04) does not have

die() { printf 'zepto: %s\n' "$1" >&2; [ -z "$2" ] || printf '    help: %s\n' "$2" >&2; exit 2; }

case $(uname -s) in
Darwin) install='run `xcode-select --install`'; lldhelp='install LLVM'"'"'s linker, with Homebrew `brew install lld`, or set ZEPTO_LLD' ;;
*) install='install clang and lld, on Debian and Ubuntu `apt install clang lld`'; lldhelp=$install ;;
esac
case $target in
*/amd64) why="programs for x86-64 are compiled with clang (LLVM)" ;;
*) why="\`--release\` compiles with clang (LLVM)" ;;
esac

# the program of a tool: from its variable, from PATH, or with the number of a version behind it as Debian names them
tool() {
    if [ -n "$2" ]; then command -v "$2" || true; return; fi
    command -v "$1" && return
    for v in 25 24 23 22 21 20 19 18; do command -v "$1-$v" && return; done
    true
}

[ -z "$ZEPTO_CLANG" ] || install="ZEPTO_CLANG must name a program: correct it, or unset it to take clang from PATH"
[ -z "$ZEPTO_LLD" ] || lldhelp="ZEPTO_LLD must name a program: correct it, or unset it to take ld.lld from PATH"
clang=$(tool clang "$ZEPTO_CLANG")
[ -n "$clang" ] || die "$why, and ${ZEPTO_CLANG:-the command \`clang\`} was not found" "$install"
full=$("$clang" --version 2> /dev/null | head -n 1) || true
have=$(printf '%s\n' "$full" | sed -n 's/.*version \([0-9][0-9]*\)\..*/\1/p')
case $full in *Apple*) need=17 ;; *) need=$least ;; esac # Apple counts in its own way; its 17 is LLVM 19
[ -n "$have" ] || die "$why, and $clang does not run: $("$clang" --version 2>&1 | head -n 1)" "$install"
[ "$have" -ge $need ] || die "$why, and needs version $need or newer; $clang is $have" "install a newer clang, or set ZEPTO_CLANG"
os=${target%/*} arch=${target#*/}
lld=
if [ $os = linux ]; then
    lld=$(tool ld.lld "$ZEPTO_LLD")
    [ -n "$lld" ] || die "programs for Linux are linked with ld.lld here, and ${ZEPTO_LLD:-the command \`ld.lld\`} was not found" "$lldhelp"
fi
case $target in
darwin/arm64)
    triple=arm64-apple-macos11
    [ "$(uname -s)" = Darwin ] || die "an optimized program for macOS can only be made on a Mac" "leave out --release: zepto build --target darwin/arm64 $path"
    SDKROOT=${SDKROOT:-$(xcrun --show-sdk-path 2> /dev/null)} || die "$why, and needs the libraries of macOS" "$install"
    export SDKROOT ;; # Apple's clang finds them by itself, LLVM's does not
linux/arm64) triple=aarch64-linux-gnu ;;
linux/amd64) triple=x86_64-linux-gnu ;;
esac

tmp=$(mktemp -d "${TMPDIR:-/tmp}/zepto-llvm-XXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 129' HUP; trap 'exit 130' INT; trap 'exit 143' TERM
quiet() { "$@" > "$tmp/log" 2>&1 || { cat "$tmp/log" >&2; die "$(basename "$1") failed, which is a mistake in Zepto or a version of LLVM it does not know: $full"; }; }

# The program as LLVM IR. zc knows two systems, not processors: the IR for linux/amd64 is that of linux/arm64.
"$lib/zc" "$cmd" --release "$path" -o "$tmp/p.ll" --target $os/arm64 --rt "$lib/rt_arm64.elf" --tls "$lib/tls_$arch.elf" || exit

# The runtime, compiled once for this package, clang and target.
F="-target $triple -O2 -ffp-contract=off -flto"
C="-std=gnu11 -w -fno-strict-aliasing -fno-math-errno -fwrapv -ffreestanding -fvisibility=hidden -fno-stack-protector
   -fno-omit-frame-pointer -fno-asynchronous-unwind-tables $ZEPTO_RT_FLAGS"
stamp=$( (cat "$lib/VERSION" "$lib/rt-src.sum" "$0"; echo "$full $clang $F $C") | cksum | tr -cs '0-9\n' -)
if [ -n "$ZEPTO_CACHE" ]; then cache=$ZEPTO_CACHE
elif [ -n "$XDG_CACHE_HOME$HOME" ]; then cache=${XDG_CACHE_HOME:-$HOME/.cache}/zepto
else cache=$tmp # for this build only; never a folder like /tmp, where somebody else can have put a runtime of his own
fi
rt=$cache/rt-$os-$arch-$stamp
if [ ! -f "$rt/done" ]; then
    mkdir -p "$cache" 2> /dev/null && new=$(mktemp -d "$cache/new-XXXXXX" 2> /dev/null) || { # not a folder to write to
        rt=$tmp/rt cache=$tmp
        new=$(mktemp -d "$tmp/new-XXXXXX") || exit 2
    }
    n=0
    for f in "$lib"/rt-src/*.c; do
        [ $os = linux ] || [ "${f##*/}" != start.c ] || continue
        f=${f##*/}
        (cd "$lib/rt-src" && "$clang" $F $C -c "$f" -o "$new/${f%.c}.o" > "$new/${f%.c}.log" 2>&1 || echo "$f" >> "$new/failed") &
        n=$((n + 1)); [ $((n % 4)) != 0 ] || wait
    done
    wait
    if [ -f "$new/failed" ]; then
        f=$(head -n 1 "$new/failed"); cat "$new/${f%.c}.log" >&2; rm -rf "$new"
        die "clang could not compile the runtime ($f): $full"
    fi
    # the processor that this clang compiles for, as it writes it into functions: LLVM inlines only between equal ones
    echo 'void f(void) {}' | "$clang" -target $triple -O2 -S -emit-llvm -x c - -o - | grep -o '"target-[a-z]*"="[^"]*"' | tr '\n' ' ' > "$new/cpu"
    rm -f "$new"/*.log; : > "$new/done"
    mv "$new" "$rt" 2> /dev/null && [ ! -d "$rt/${new##*/}" ] || rm -rf "$new" "$rt/${new##*/}" # another build was faster
fi

sed "s/ \"disable-tail-calls\"/ $(sed 's/[&/\]/\\&/g' "$rt/cpu")&/" "$tmp/p.ll" > "$tmp/cpu.ll"
# Apple's clang splits cold code, which would move the failing parts of a function into one of their own, without their
# places; LLVM's own clang does not, and does not know the option.
case $full in *Apple*) nosplit='-Xclang -fno-split-cold-code' ;; *) nosplit= ;; esac
quiet "$clang" $F -Wno-override-module $nosplit -c "$tmp/cpu.ll" -o "$tmp/p.o"

# link OUTPUT TABLE STRIP OBJECTS...: the table of lines goes into a section of its own behind all others, and moves no code
link() {
    o=$1 t=$2 strip=$3; shift 3
    if [ $os = darwin ]; then
        quiet "$clang" -target $triple -Wl,-dead_strip -sectcreate __ZLINES __lines "$t" "$@" -o "$o"
    else
        printf '.section .zepto_lines,"aw"\n.p2align 3\n.globl zepto_lines\nzepto_lines:\n.incbin "%s"\n' "$t" > "$tmp/lines.s"
        quiet "$clang" -target $triple -c "$tmp/lines.s" -o "$tmp/lines.o"
        quiet "$lld" -static -z noexecstack --gc-sections --lto-O2 -mllvm -hot-cold-split=false $strip -o "$o" "$rt/start.o" "$@" "$tmp/lines.o"
    fi
}
set -- "$tmp/p.o"
for f in "$rt"/*.o; do [ "$f" = "$rt/start.o" ] || set -- "$@" "$f"; done
if [ $os = darwin ]; then # the first link of LTO is only there for the object file that it makes of everything
    quiet "$clang" -target $triple -O2 -flto -Wl,-mllvm,-hot-cold-split=false -Wl,-dead_strip -Wl,-object_path_lto,"$tmp/lto.o" "$@" -o "$tmp/none"
    set -- "$tmp/lto.o"
fi
# Link, make the table of lines from the debug information, and link again with it: the addresses of the first program
# must hold for the second.
echo > "$tmp/empty"
link "$tmp/first" "$tmp/empty" "" "$@"
from=$tmp/first
if [ $os = darwin ]; then
    from=$tmp/dwarf
    quiet dsymutil -f "$tmp/first" -o "$from"
fi
"$lib/zc" lltable "$from" "$tmp/table"
link "$tmp/prog" "$tmp/table" --strip-debug "$@"
[ $os != darwin ] || quiet strip -S "$tmp/prog"
"$lib/zc" lltable -code "$tmp/first" > "$tmp/code1"
"$lib/zc" lltable -code "$tmp/prog" > "$tmp/code2"
cmp -s "$tmp/code1" "$tmp/code2" && [ -s "$tmp/code1" ] || die "internal error: the code moved when the table of lines was added"
cp "$tmp/prog" "$out"
