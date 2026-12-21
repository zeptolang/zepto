#!/bin/sh
# All tests of TLS on this computer (Mac or container), after native/tls/build.sh. About two minutes.
#   run.sh SERVER [FOLDER]     SERVER: server/main.go, built with Go for this system:
#   CGO_ENABLED=0 GOOS=darwin go build -o SERVER native/rt/test_tls/server/main.go
# mutate.py, which breaks the code on purpose and takes ten minutes, needs the Rust of build.sh and runs by itself.
here=$(cd "$(dirname "$0")" && pwd)
out=${2:-$(mktemp -d)}
mkdir -p "$out" && out=$(cd "$out" && pwd) || exit 1
blob="$here/../../tls/tls_arm64.elf"
sh "$here/build.sh" "$out/harness" 2>/dev/null && sh "$here/build.sh" "$out/harness-asan" asan 2>/dev/null || { echo "the harness does not build"; exit 1; }
python3 "$here/compare.py" "$1" "$blob" "$out/harness" -q | tail -2
python3 "$here/compare.py" "$1" "$blob" "$out/harness-asan" -q | tail -2
python3 "$here/more.py" "$1" "$blob" "$out/harness" damage=2000
python3 "$here/more.py" "$1" "$blob" "$out/harness-asan" only=damage,pem,push,upload,early,raw,roots,hold damage=20000
# the list of blocked keys is that of Go
src=$(go env GOROOT 2>/dev/null)/src/crypto/x509/verify.go
if [ -f "$src" ]; then
    sed -n '/^var distrustedSPKIHashes/,/^}/s/.*"\([0-9a-f]*\)".*/\1/p' "$src" | sort > "$out/go"
    sed -n '/^const u8 tls_blocked/,/^};/p' "$here/../roots.c" | grep -o '0x[0-9a-f][0-9a-f]' | cut -c3- | tr -d '\n' | fold -w 64 | sed 's/$/ /' | tr ' ' '\n' | grep . | sort > "$out/ours"
    cmp -s "$out/go" "$out/ours" && echo "BLOCKED OK: $(grep -c . "$out/go") keys, as in Go" || echo "BLOCKED FAILED: the list of Go differs"
fi
