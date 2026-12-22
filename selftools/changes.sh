#!/bin/sh
# zepto diff [--json] OLD NEW: what the sources of two versions of a program tell (selftools/changes.zepto). Here is only
# what a program in Zepto cannot do, start others: two that open a data folder in a temporary place, one with the tables
# of the old version, one with those of the new. Nothing of the programs themselves runs.
#   ZEPTO_ZC is the compiler (default build/zc), ZEPTO_RT its runtime.
# Exit code: 0 no difference, 1 differences, 2 trouble.
unset CDPATH
json=
[ "$1" != --json ] || { json=--json; shift; }
here=$(cd "$(dirname "$(readlink -f "$0")")/.." && pwd)
zc=${ZEPTO_ZC:-$here/build/zc}
case $(uname -m) in x86_64 | amd64) cpu=amd64 ;; *) cpu=arm64 ;; esac
: "${ZEPTO_RT:=$here/native/rt/rt_$cpu.elf}"
export ZEPTO_RT
case $#$1$2 in 2-* | [!2]*) echo 'usage: zepto diff [--json] OLD NEW' >&2; exit 2 ;; esac
umask 077
d=$(mktemp -d "${TMPDIR:-/tmp}/zepto-diff-XXXXXX") || exit 2
trap 'rm -rf -- "${d:?}"' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
"$zc" changes plan "$1" "$2" "$d" || exit 2
if [ -e "$d/new" ]; then
    env -i "$d/old" "$d/data" > /dev/null 2> "$d/said" < /dev/null && cat "$d/rows" >> "$d/data/tables.jsonl" || {
        echo "zepto diff: the old program cannot start on an empty data folder:" >&2
        cat "$d/said" >&2
        exit 2
    }
    env -i "$d/new" "$d/data" > /dev/null 2> "$d/said" < /dev/null
fi
"$zc" changes show $json "$1" "$2" "$d"
