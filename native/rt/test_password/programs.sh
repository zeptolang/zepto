#!/bin/sh
# Real programs: hashes made by programs.zepto built three ways (for the Mac and for Linux by this Zepto, and for Linux by
# the last compiler written in Go) are each checked by all three, with the right and a wrong password. On a Mac:
#   ZEPTO_REF=path/to/zepto-026 DX="a command that runs its arguments on Linux in the same folder" \
#       native/rt/test_password/programs.sh path/to/zepto      the last line is PROGRAMS OK or PROGRAMS FAILED
status=0 zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
[ -x "$zepto" ] && [ -n "$ZEPTO_REF" ] && [ -n "$DX" ] || { sed -n 2,5p "$0"; exit 2; }
ref=$(cd "$(dirname "$ZEPTO_REF")" && pwd)/$(basename "$ZEPTO_REF"); cd "$(dirname "$0")/../../.." || exit 1
b=$(pwd)/build/programs && mkdir -p "$b" && cp native/rt/test_password/programs.zepto "$b/pw.zepto" && cd "$b" || exit 1
"$zepto" build pw.zepto -o pw-mac && "$zepto" build pw.zepto -o pw-linux --target linux/arm64 && $DX "$ref" build pw.zepto -o pw-go ||
    { echo "PROGRAMS FAILED"; exit 1; }
run() { if [ "$1" = mac ]; then ./pw-mac; else $DX "./pw-$1"; fi; }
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
