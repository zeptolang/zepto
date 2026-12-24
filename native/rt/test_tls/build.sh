#!/bin/sh
# Builds the harness: build.sh OUT [asan]   (clang on the Mac, gcc in the container)
cd "$(dirname "$0")" || exit 1
cc=${CC:-$(command -v clang || command -v gcc)}
t=$(mktemp -d) || exit 1
trap 'rm -rf "$t"' EXIT
sed 's#"http://%s:%d/#"https://%s:%d/#; s#"\.\./fetch\.c"#"fetch.c"#; s#"\.\./test_replay/#"test_replay/#; s#"\.\./test_map/#"test_map/#' ../test_fetch/harness.c > "$t/harness_https.c"
roots=../roots.c
if [ -n "$BLOCK" ]; then # one more blocked key, 64 hex digits
    sed "s/^const u8 tls_blocked.*/&{$(echo "$BLOCK" | sed 's/../0x&,/g')},/" ../roots.c > "$t/roots.c"
    roots="$t/roots.c"
fi
tls=../tls.c
if [ -n "$NORANDOM" ]; then # the system has no random numbers: it is asked to write them to address 1
    sed '/278/s/(i64)p, k,/1, k,/; /500/s/(i64)p, k,/1, k,/' ../tls.c > "$t/tls.c"
    tls="$t/tls.c"
fi
flags="-std=gnu11 -g -DZEPTO_RT_VISIBLE -D_FORTIFY_SOURCE=0 -fno-strict-aliasing -Wall -Wextra -Wno-unused-function -Wno-unused-parameter -ffp-contract=off"
[ "$2" = asan ] && flags="$flags -O1 -DASAN -fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-sanitize=nonnull-attribute -fno-omit-frame-pointer" || flags="$flags -O2"
$cc $flags $EXTRA -iquote "$t" -iquote .. -o "$1" harness.c "$tls" "$roots" ../dns.c ../wait.c ../str.c ../map.c ../escape.c ../desc.c ../list.c ../flat.c ../strings.c ../fmt.c ../files.c ../float.c ../math.c ../big.c -lm
