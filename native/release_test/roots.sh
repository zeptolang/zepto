#!/bin/sh
# The roots of the collector on a Mac: roots.sh zepto WORKDIR
# Builds two programs with a collection at every 7th rt_alloc. roots.zepto keeps everything in globals of the program,
# static.zepto leaves the text of stdin to a static variable of the runtime (in_p in io.c). Both must print what the
# own generator prints; without the roots in question they must not, or the test would prove nothing.
here=$(cd "$(dirname "$0")" && pwd); z=$1 w=$2; mkdir -p "$w"
export STRESS=7 RT="$w/rt7"
python3 -c "for i in range(3000): print('line', i, 'word%d' % (i % 97), 'x' * (i % 40))" > "$w/in.txt"
ok=1
try() { # try PROGRAM NAME expected(right|wrong)
    "$w/$1" < "$w/in.txt" > "$w/out.txt" 2> "$w/err.txt"; s=$?
    if cmp -s "$w/out.txt" "$w/own.txt"; then r=right; else r=wrong; fi
    echo "$2: $r (status $s), expected $3"; [ $r = "$3" ] || ok=0
}
for p in roots static; do
    for lto in "" 1; do
        LTO=${lto:-0} sh "$here/ll.sh" "$z" "$here/$p.zepto" "$w/$p" || exit 1
        "$w/$p.native" < "$w/in.txt" > "$w/own.txt"
        try $p "$p${lto:+ with LTO}" right
    done
    # pointers to the writable data of the executable (p4, p5) and to bss (p2, p3) taken out of ProgInfo
    sed -E 's/(store ptr) @"...segment.(start|end).__DATA", (ptr %p[45])/\1 null, \3/' "$w/$p.ll" > "$w/$p-bss.ll"
    sed -E 's/store ptr (@bss|getelementptr .i8, ptr @bss, i64 [0-9]+.), ptr %p([23])/store ptr null, ptr %p\2/' "$w/$p.ll" > "$w/$p-seg.ll"
    sed -E 's/store ptr (@bss|getelementptr .i8, ptr @bss, i64 [0-9]+.), ptr %p([23])/store ptr null, ptr %p\2/' "$w/$p-bss.ll" > "$w/$p-none.ll"
    for k in seg bss none; do clang -O2 -Wno-override-module "$w/$p-$k.ll" "$RT-darwin-arm64"/*.o -o "$w/$p-$k" || exit 1; done
    try $p-seg "$p, only the segment" right
    try $p-none "$p, no roots" wrong
    [ $p = roots ] || try $p-bss "$p, only bss" wrong
done
[ $ok = 1 ] && echo "ROOTS OK" || { echo "ROOTS FAILED"; exit 1; }
