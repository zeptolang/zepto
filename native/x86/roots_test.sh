#!/bin/sh
# Compiles and runs native-tls's roots.c against this branch's sys.h / sys_x86.h on macOS (Rosetta + arm64)
# and Linux (x86-64 + aarch64 in the container):
#   sh native/x86/roots_test.sh [PATH/TO/roots.c]        ends with ROOTS OK
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
if [ -n "$1" ]; then
    roots_src=$1
elif [ -f "$root/native/rt/roots.c" ]; then
    roots_src=$root/native/rt/roots.c
else
    roots_src=$root/../native-tls/native/rt/roots.c
fi
[ -d "$roots_src" ] && roots_src=$roots_src/roots.c
[ -f "$roots_src" ] || { echo "roots_test.sh: missing $roots_src" >&2; exit 1; }
tls_rt=$(cd "$(dirname "$roots_src")" && pwd)

t=$root/build/x86-roots
rm -rf "$t"
mkdir -p "$t/data/certs" "$t/data/other" "$t/data/file" "$t/data/empty" "$t/data/der"

# Copy roots.c into $t so #include "sys.h" resolves from this branch's native/rt first (not native-tls's).
cp "$roots_src" "$t/roots.c"

# Real PEM certificates + Debian-style same-folder hash symlink + cross-folder symlink.
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -keyout "$t/k1.pem" \
    -out "$t/data/certs/cert.pem" -days 1 -nodes -subj "/CN=zepto-x86-cert-1" 2>/dev/null
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -keyout "$t/k2.pem" \
    -out "$t/data/other/other.pem" -days 1 -nodes -subj "/CN=zepto-x86-cert-2" 2>/dev/null
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -keyout "$t/k3.pem" \
    -out "$t/data/file/single.pem" -days 1 -nodes -subj "/CN=zepto-x86-cert-3" 2>/dev/null
openssl x509 -in "$t/data/certs/cert.pem" -outform DER -out "$t/data/der/cert.der"
openssl x509 -in "$t/data/other/other.pem" -outform DER -out "$t/data/der/other.der"
openssl x509 -in "$t/data/file/single.pem" -outform DER -out "$t/data/der/single.der"
ln -s cert.pem "$t/data/certs/a1b2c3d4.0"
ln -s ../other/other.pem "$t/data/certs/ext.pem"

lld=${LLD:-$(ls "$HOME"/.rustup/toolchains/stable-*/lib/rustlib/*/bin/rust-lld | head -1)}
bad=0

for g in arm64-apple-darwin x86_64-apple-darwin aarch64-linux-gnu x86_64-linux-gnu; do
    sh "$here/rtlib.sh" "$g" "$t/$g.a" || exit 1
    case $g in
    *-apple-*) os=-mmacos-version-min=11; run= ;;
    *) os=-D__linux__=1; run="$root/../bin/dx" ;;
    esac
    RF="-target $g -std=c11 -O2 -ffreestanding -fPIC -fvisibility=hidden -ffp-contract=off -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno -Wall -Wextra -Werror $os"
    TF="-target $g -O2 -std=gnu11 -fno-strict-aliasing -fno-omit-frame-pointer -fno-stack-protector -ffreestanding -Wall -Wextra -Werror $os"
    if [ "$tls_rt" = "$root/native/rt" ]; then
        roots_obj=
    else
        clang $RF -I"$root/native/rt" -I"$tls_rt" -c "$t/roots.c" -o "$t/$g.roots.o" || exit 1
        roots_obj=$t/$g.roots.o
    fi
    case $g in
    *-apple-*)
        clang $TF "$here/roots_test.c" ${roots_obj:+"$roots_obj"} "$t/$g.a" -o "$t/$g" || exit 1 ;;
    *)
        clang $TF -c "$here/roots_test.c" -o "$t/$g.test.o" || exit 1
        clang $TF -c "$here/start.c" -o "$t/$g.start.o" || exit 1
        "$lld" -flavor gnu -static -z noexecstack -o "$t/$g" "$t/$g.start.o" "$t/$g.test.o" ${roots_obj:+"$roots_obj"} "$t/$g.a" || exit 1 ;;
    esac
    info=$(file "$t/$g")
    case $g in
    x86_64-apple-darwin) echo "$info" | grep -q 'Mach-O 64-bit executable x86_64' || { echo "FAIL $g: wrong binary: $info"; bad=1; } ;;
    arm64-apple-darwin) echo "$info" | grep -q 'Mach-O 64-bit executable arm64' || { echo "FAIL $g: wrong binary: $info"; bad=1; } ;;
    x86_64-linux-gnu) echo "$info" | grep -q 'ELF 64-bit LSB executable, x86-64' || { echo "FAIL $g: wrong binary: $info"; bad=1; } ;;
    aarch64-linux-gnu) echo "$info" | grep -q 'ELF 64-bit LSB executable, ARM aarch64' || { echo "FAIL $g: wrong binary: $info"; bad=1; } ;;
    esac

    run_case() {
        mode=$1
        shift
        out=$(cd "$root" && ${run:+"$run"} env -u SSL_CERT_FILE -u SSL_CERT_DIR "$@" ZEPTO_STACK_MB=64 "$t/$g" "$mode" "$t/data" < /dev/null 2>&1) || {
            echo "FAIL $g $mode: $out"
            bad=1
            return
        }
        [ "$out" = "$mode: ok" ] || { echo "FAIL $g $mode: unexpected output: $out"; bad=1; }
    }

    run_case readlink
    run_case dir-only "SSL_CERT_FILE=$t/data/no-such-file.pem" "SSL_CERT_DIR=$t/data/certs"
    run_case dir-env "SSL_CERT_DIR=$t/data/certs"
    run_case file "SSL_CERT_FILE=$t/data/file/single.pem" "SSL_CERT_DIR=$t/data/empty"
    run_case file-and-dir "SSL_CERT_FILE=$t/data/file/single.pem" "SSL_CERT_DIR=$t/data/certs"
    run_case empty "SSL_CERT_FILE=$t/data/no-such-file.pem" "SSL_CERT_DIR=$t/data/empty"
    echo "$g: all 6 cases ok ($info)"
done

[ $bad = 0 ] && echo "ROOTS OK" || echo "ROOTS FAILED"
exit $bad
