#!/bin/sh
# Makes the dumps of this folder again, on which Zepto/Example.lean and tests/refuses.py rest: needed when the format of the dump changes.
# After proofs/dump/build.sh and build-x86.sh. When the compiler makes other code, the old dumps stay right;
# after a change of what a function begins with they do not, and Example.lean speaks of single words of them.   ZC=build/zc
cd "$(dirname "$0")/../../.." || exit 2
zc=${ZC:-build/zc}; tmp=$(mktemp -d "${TMPDIR:-/tmp}/example.XXXXXX") || exit 2
trap 'rm -r -- "${tmp:?}"' EXIT
make() {  # make PROGRAM FUNCTION NAME...: the dump of the function, for ARM64 and x86-64
    "$zc" emit-ir "proofs/tests/example/$1.zepto" -o "$tmp/ir" && build/irdump "$tmp/ir" "$tmp/a" && build/irdump-x86 "$tmp/ir" "$tmp/x" build/rt_amd64.elf || exit 1
    sed -n "/^func $2\$/,/^end\$/p" "$tmp/a" > "proofs/tests/example/$3.dump"
    sed -n "/^func $2\$/,/^end\$/p" "$tmp/x" > "proofs/tests/example/$4.dump"
}
make main f_work arm64 amd64
make once f_once once-arm64 once-amd64
make soon f_soon soon-arm64 soon-amd64
make soon f_leaf leaf-arm64 leaf-amd64
