#!/bin/sh
# Compiles the C runtime with clang (on the Mac; nothing is installed):   native/x86/rtlib.sh TARGET OUT.a [RT_DIR]
# TARGET is x86_64-apple-darwin, arm64-apple-darwin, x86_64-linux-gnu or aarch64-linux-gnu. RT_DIR is native/rt unless
# given. shared.patch (the lines for core.c, gc.c and web.c, which belong to other people) is applied to a copy when
# the runtime does not have them yet. GC=often makes the copy collect garbage all the time. RT_FLAGS: more flags.
set -e
here=$(cd "$(dirname "$0")" && pwd)
target=$1 out=$2 rt=${3:-$here/../rt}
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
mkdir -p "$t/native/rt" "$t/o"; cp "$rt"/*.c "$rt"/*.h "$t/native/rt/"
grep -q CPU_GC_ASM "$t/native/rt/gc.c" || (cd "$t" && patch -s -p1 < "$here/shared.patch")
if [ "$GC" = often ]; then # at every new page and at every 64th allocation; as usual after 20,000 collections or with 2 MB alive (else hours)
    sed -i.x -e 's/^#define MIN_HEAP .*/&\n#define OFTEN (st_collections < 20000 \&\& live_bytes < (2ull << 20))/' -e 's/threshold = live_bytes > MIN_HEAP ? live_bytes : MIN_HEAP;/threshold = OFTEN ? 1 : live_bytes > MIN_HEAP ? live_bytes : MIN_HEAP;/' \
        -e 's/^void \*rt_alloc(u64 size, int kind) {/&\n    static u64 every; if (++every % 64 == 0 \&\& OFTEN) rt_gc();/' "$t/native/rt/gc.c"
    grep -q 'threshold = OFTEN' "$t/native/rt/gc.c" && grep -q 'static u64 every' "$t/native/rt/gc.c"
fi
case $target in *-apple-*) os=-mmacos-version-min=11 ;; *) os=-D__linux__=1 ;; esac
F="-std=c11 -O2 -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffp-contract=off -fno-stack-protector -fno-omit-frame-pointer
    -fno-math-errno -fno-asynchronous-unwind-tables -fno-unwind-tables -Wall -Wextra -Werror $os $RT_FLAGS"
pids=
for f in "$t"/native/rt/*.c; do clang -target "$target" $F -c "$f" -o "$t/o/$(basename "$f" .c).o" & pids="$pids $!"; done
for p in $pids; do wait "$p"; done
rm -f "$out"
ar=$(ls "$HOME"/Library/Android/sdk/ndk/*/toolchains/llvm/prebuilt/*/bin/llvm-ar 2>/dev/null | tail -1) # Apple's ar makes no index for ELF
case $target in *-apple-*) ar=ar ;; esac
"${ar:-ar}" rcs "$out" "$t"/o/*.o 2>/dev/null
