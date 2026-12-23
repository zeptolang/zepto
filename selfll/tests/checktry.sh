#!/bin/sh
# Builds checktry.zepto (what it does stands there) with the sources of the compiler and runs it.
# usage: ZC=compiler sh selfll/tests/checktry.sh [FIRST_SEED HOW_MANY]
set -e
cd "$(dirname "$0")/../.."
dir=build/checktry-src
sh selfgen/build.sh "$dir"
sed 's/^fn main() {$/fn compiler_main() {/' "$dir/selfgen/main.zepto" > "$dir/main.new" && mv "$dir/main.new" "$dir/selfgen/main.zepto"
cp selfll/tests/checktry.zepto "$dir/selfll/checktry.zepto"
"${ZC:-build/zc}" build "$dir" -o build/checktry --rt "native/rt/rt_$(uname -m | sed s/x86_64/amd64/).elf" --tls "native/rt/tls_$(uname -m | sed s/x86_64/amd64/).elf"
build/checktry "${1:-1}" "${2:-2000}"
