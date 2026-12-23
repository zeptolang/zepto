#!/bin/sh
# Copies the tools into DIR (a folder of build/zc-src) and writes DIR/texts.zepto: SPEC.md, which `zepto spec`
# prints, and the harness, which `zepto explore` compiles together with the program, as texts of the compiler.
#   tools/pack.sh DIR
set -e
cd "$(dirname "$0")/.."
mkdir -p "$1"
cp tools/*.zepto "$1/"
text() { # NAME FILE...
    name=$1
    shift
    printf 'let %s = """' "$name"
    cat "$@" | sed 's/\\/\\\\/g; s/"/\\"/g'
    printf '"""\n'
}
{
    echo "# Written by tools/pack.sh."
    text language_sheet SPEC.md
    text explore_harness tools/model.zepto tools/harness/*.zepto
    text hostile_harness tools/harness/stubs.zepto tools/hostile/*.zepto
} > "$1/texts.zepto"
