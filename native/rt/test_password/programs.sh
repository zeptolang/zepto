#!/bin/sh
# Real programs: hashes made by programs.zepto built three ways (native on the Mac, native on Linux, through Go on Linux)
# are each checked by all three, with the right and a wrong password. On the Mac, after the compiler with password.c in its
# runtime has been built as build/zepto and build/zepto-darwin in the folder ROOT (default: this working copy):
#   native/rt/test_password/programs.sh [ROOT]      the last line is PROGRAMS OK or PROGRAMS FAILED
root=${1:-$(dirname "$0")/../../..} status=0
root=$(cd "$root" && pwd) && cd "$(dirname "$0")" || exit 1
dx=${DX-$(cd ../../../../bin && pwd)/dx} src=$(pwd)/programs.zepto
b=$root/build/programs && mkdir -p "$b" && cp "$src" "$b/pw.zepto" && cd "$b" || exit 1
"$root/build/zepto-darwin" build --native pw.zepto -o pw-mac && "$dx" "$root/build/zepto" build --native pw.zepto -o pw-linux &&
    "$dx" "$root/build/zepto" build pw.zepto -o pw-go || { echo "PROGRAMS FAILED"; exit 1; }
run() { if [ "$1" = mac ]; then ./pw-mac; else "$dx" "./pw-$1"; fi; }
pws="a password1 пароль-Ünï x$(printf '%064d' 7) y$(printf '%063d' 8) $(printf '%0500d' 9) p@ss,w0rd! 世界😀"
for maker in mac linux go; do
    line="" want=""
    for p in $pws; do line="$line;make $p" want="${want}true false "; done
    printf '%s\n' "${line#;}" | run $maker >"made-$maker"
    line="" i=0
    for p in $pws; do
        i=$((i + 1)) h=$(sed -n "${i}p" "made-$maker")
        line="$line;check $h $p;check $h ${p}x"
    done
    for checker in mac linux go; do
        got=$(printf '%s\n' "${line#;}" | run $checker | tr '\n' ' ')
        [ "$got" = "$want" ] && echo "made by $maker, checked by $checker: ok" || { echo "made by $maker, checked by $checker: $got"; status=1; }
    done
done
[ $status -eq 0 ] && echo "PROGRAMS OK" || echo "PROGRAMS FAILED"
exit $status
