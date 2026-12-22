#!/bin/sh
# All tests of TLS on this computer (Mac or container), after native/tls/build.sh. About two minutes.
#   run.sh SERVER [FOLDER]
# SERVER is the program with an authority of its own, servers that do right and wrong, and the client of Zepto 0.2.6 to
# compare with. It was written in Go and is frozen, as zepto-026 is (../../../README.md, "Code").
# mutate.py, which breaks the code on purpose and takes ten minutes, needs the Rust of build.sh and runs by itself.
here=$(cd "$(dirname "$0")" && pwd)
out=${2:-$(mktemp -d)}
mkdir -p "$out" && out=$(cd "$out" && pwd) || exit 1
blob="$here/../../tls/tls_arm64.elf"; [ -f "$blob" ] || blob="$here/../tls_arm64.elf" # the one just built, else the committed one
bad=0
check() { "$@" > "$out/said" 2>&1; s=$?; tail -${lines:-40} "$out/said"; [ $s = 0 ] && ! grep -q FAILED "$out/said" || bad=1; }
sh "$here/build.sh" "$out/harness" 2>/dev/null && sh "$here/build.sh" "$out/harness-asan" asan 2>/dev/null || { echo "the harness does not build"; exit 1; }
lines=2 check python3 "$here/compare.py" "$1" "$blob" "$out/harness" -q
lines=2 check python3 "$here/compare.py" "$1" "$blob" "$out/harness-asan" -q
check python3 "$here/more.py" "$1" "$blob" "$out/harness" damage=2000
check python3 "$here/more.py" "$1" "$blob" "$out/harness-asan" only=damage,pem,push,upload,early,raw,roots,hold damage=20000
# the list of blocked keys is that of Go
src=${GOROOT:-/usr/local/go}/src/crypto/x509/verify.go
if [ -f "$src" ]; then
    sed -n '/^var distrustedSPKIHashes/,/^}/s/.*"\([0-9a-f]*\)".*/\1/p' "$src" | sort > "$out/go"
    sed -n '/^const u8 tls_blocked/,/^};/p' "$here/../roots.c" | grep -o '0x[0-9a-f][0-9a-f]' | cut -c3- | tr -d '\n' | fold -w 64 | sed 's/$/ /' | tr ' ' '\n' | grep . | sort > "$out/ours"
    cmp -s "$out/go" "$out/ours" && echo "BLOCKED OK: $(grep -c . "$out/go") keys, as in Go" || { echo "BLOCKED FAILED: the list of Go differs"; bad=1; }
else
    echo "left out: the list of blocked keys against that of Go (GOROOT, crypto/x509/verify.go), which is not here"
fi
[ $bad = 0 ] && echo "TLS OK" || echo "TLS FAILED"
exit $bad
