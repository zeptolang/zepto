#!/bin/sh
# The build through LLVM: `zepto build --release`.
#   llvm.sh build|test PATH OUT TARGET        TARGET is darwin/arm64, linux/arm64 or linux/amd64; OUT is a new file
# zc writes the program as LLVM IR, with the small functions of the runtime that are worth inlining (rt_inline.ll);
# clang makes an object file of it; zc joins that with the runtime of every build (rt_*.elf) to a program.
# The object file is ELF for macOS too: zc writes the file of macOS itself, as in every build. So nothing but clang is
# needed, no linker and no SDK, and every system can compile for every other.
#   ZEPTO_CLANG   the clang to use instead of the one in PATH
lib=${0%/*}
cmd=$1 path=$2 out=$3 target=$4
os=${target%/*} arch=${target#*/}
least=18 # tested with 18, 21 and 22, and with Apple's 21

die() { printf 'zepto: %s\n' "$1" >&2; [ -z "$2" ] || printf '    help: %s\n' "$2" >&2; exit 2; }
why="\`--release\` compiles with clang (LLVM)"
help() { # how to come by a clang
    if [ -n "$ZEPTO_CLANG" ]; then echo "ZEPTO_CLANG must name a program: correct it, or unset it to take clang from PATH"
    elif [ "$(uname -s)" = Darwin ]; then echo 'run `xcode-select --install`'
    else echo 'install clang, on Debian and Ubuntu `apt install clang`'
    fi
}

# clang from PATH, or with the number of a version behind it as Debian names them
if [ -n "$ZEPTO_CLANG" ]; then
    clang=$ZEPTO_CLANG
    command -v "$clang" > /dev/null || die "$why, and $clang was not found" "$(help)"
else
    clang=
    for c in clang clang-25 clang-24 clang-23 clang-22 clang-21 clang-20 clang-19 clang-18; do
        if command -v $c > /dev/null; then clang=$c; break; fi
    done
    [ -n "$clang" ] || die "$why, and the command \`clang\` was not found" "$(help)"
fi

case $target in
darwin/arm64) set -- -target aarch64-linux-gnu -mcpu=apple-m1 -ffixed-x18 ;; # macOS keeps x18 for itself
linux/arm64) set -- -target aarch64-linux-gnu ;;
linux/amd64) set -- -target x86_64-linux-gnu ;;
esac
set -- "$@" -O2 -ffp-contract=off -fno-pic -Wno-override-module -x ir -c
# Three switches of LLVM's own. Apple's clang would move the failing parts of a function into one of their own
# (HotColdSplitting), and an error would name that one too: it is told that this never pays. And a small loop that LLVM
# cannot vectorize is not done four rounds at once: what that needs before the loop costs more than it gains. And the pass
# that leaves out comparisons whose answer is known does not run: that of Apple's clang 21 makes x of min(x, 9) where x is at
# least 10, in C as well (tests/loop_counters.zepto). Without it no program that we measure is slower in the mean.
inner="-mllvm -hotcoldsplit-threshold=1000000 -mllvm -force-target-max-scalar-interleave=1 -mllvm -enable-constraint-elimination=0"

# zc knows two systems here, not processors: the IR for linux/amd64 is that of linux/arm64.
emit() { "$lib/zc" "$cmd" --release --inline "$lib/rt_inline.ll" "$path" -o "$1" --target "$os/arm64" --rt "$lib/rt_arm64.elf"; }
link() { "$lib/zc" link --release "$1" -o "$out" --target "$target" --rt "$lib/rt_$arch.elf" --tls "$lib/tls_$arch.elf"; }

# A shell that is told to stop first waits for what it reads here, and zc holds that open: when this script
# ends, nothing of it still writes OUT, and zepto.sh can remove it. (clang does not write OUT, and may be a wrapper that
# leaves a server running.)
# A second signal must not stop what is removed at the end.
still='trap "" HUP INT TERM'
trap "$still; exit 129" HUP; trap "$still; exit 130" INT; trap "$still; exit 143" TERM
# The three side by side, without files between them. If one fails, the next has nothing to read and fails too.
if said=$({ emit /dev/stdout 2>&3 | "$clang" "$@" $inner - -o - 2> /dev/null 3>&- | link /dev/stdin 2> /dev/null; } 3>&1); then
    [ -z "$said" ] || printf '%s\n' "$said" >&2
    exit 0
fi

# Something is wrong: one after the other, to say what.
emit /dev/null || exit # a mistake in the program, most often
tmp=
trap "$still"'; [ -z "$tmp" ] || rm -rf "$tmp"' EXIT
tmp=$(trap "" HUP INT TERM; exec mktemp -d "${TMPDIR:-/tmp}/zepto-llvm-XXXXXX" 2> /dev/null) || # a signal waits, or nobody knows its name
    die "cannot make a folder for temporary files in ${TMPDIR:-/tmp}" "set TMPDIR to a folder that can be written"
said=$(emit "$tmp/p.ll" 2>&1) ||
    die "cannot write temporary files in ${TMPDIR:-/tmp}: ${said##*: }" "set TMPDIR to a folder with room for them"
full=$("$clang" --version 2> /dev/null | head -n 1)
have=$(printf '%s\n' "$full" | sed -n 's/.*version \([0-9][0-9]*\)\..*/\1/p')
case $full in *Apple*) need=17 ;; *) need=$least ;; esac # Apple counts in its own way; its 17 is LLVM 19
[ -n "$have" ] || die "$why, and $clang does not run: $("$clang" --version 2>&1 | head -n 1)" "$(help)"
[ "$have" -ge $need ] || die "$why, and needs version $need or newer; $clang is $have" "install a newer clang, or set ZEPTO_CLANG"
compile() { "$clang" "$@" "$tmp/p.ll" -o "$tmp/p.o" > "$tmp/log" 2>&1; } 2> /dev/null # what the shell says of a crash
# LLVM promises nothing about its own switches: a clang that has lost one compiles without this one, and still with the others.
known() { for s in $inner; do [ $s = -mllvm ] || grep -qF -- "argument '$s'" "$tmp/log" || printf ' -mllvm %s' "$s"; done; }
compile "$@" $inner || { grep -q "Unknown command line argument" "$tmp/log" && compile "$@" $(known); } || {
    cat "$tmp/log" >&2
    die "clang failed, which is a mistake in Zepto or a version of LLVM it does not know: $full"
}
link "$tmp/p.o"
