#!/bin/sh
# Builds the harness: build.sh OUT [asan]   (clang on the Mac, gcc in the container)
cd "$(dirname "$0")" || exit 1
cc=${CC:-$(command -v clang || command -v gcc)}
t=$(mktemp -d) || exit 1
trap 'rm -rf "$t"' EXIT
sed 's#"http://%c/#"https://%c/#; s#"\.\./fetch\.c"#"fetch.c"#' ../test_fetch/harness.c > "$t/harness_https.c"
flags="-std=gnu11 -g -DZEPTO_RT_VISIBLE -D_FORTIFY_SOURCE=0 -fno-strict-aliasing -Wall -Wextra -Wno-unused-function -Wno-unused-parameter -ffp-contract=off"
[ "$2" = asan ] && flags="$flags -O1 -DASAN -fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer" || flags="$flags -O2"
$cc $flags $EXTRA -iquote "$t" -iquote .. -o "$1" harness.c ../tls.c ../roots.c ../dns.c ../wait.c ../str.c ../map.c ../desc.c ../list.c ../strings.c ../fmt.c ../files.c ../float.c ../math.c ../big.c -lm
