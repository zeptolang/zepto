#!/bin/sh
# short.sh PACKAGE [SECONDS]   the short form for the complete set of tests, about two minutes: the programs in found/ and compat/, then the
# names with the most meaning in every kind of thing of the programs in programs/. PACKAGE is an unpacked Zepto (bin/, lib/zepto/).
# On a Mac only the finished programs are compared (they run if they differ), since new programs start slowly there. Ends with SHORT OK.
# The large form before a version: rename.py PACKAGE WORKDIR --minutes 10, see wt/handoff/rename-test.md.
here=$(cd "$(dirname "$0")" && pwd); p=$(cd "$1" && pwd) || exit 2; s=${2:-100}; bad=0
w=$(mktemp -d "${TMPDIR:-/tmp}/rename.XXXXXX"); trap 'rm -r -- "${w:?}"' EXIT
run=--run; [ "$(uname -s)" = Darwin ] && run=
sh "$here/found/run.sh" "$p" > "$w/found.log" 2>&1 || { bad=1; cat "$w/found.log"; }
n=$(ls "$here/programs/"*.zepto | wc -l)
for f in "$here/programs/"*.zepto; do
    python3 "$here/rename.py" "$p" "$w/work" --sets own --only "own/$(basename "$f" .zepto)" --names first --join 0.2 $run --seed "${SEED:-1}" \
        --minutes "$(awk "BEGIN { print $s / $n / 60 }")" > "$w/log" 2>&1 || { bad=1; cat "$w/log"; }
    grep '^{' "$w/log" >> "$w/counts" || { bad=1; cat "$w/log"; }
done
python3 -c 'import json, sys; c = [json.loads(l) for l in open(sys.argv[1])]; print(*(f"{sum(x.get(k, 0) for x in c)} {k}" for k in ("trials", "names", "refusals", "finds")), sep=", ")' "$w/counts"
[ $bad = 0 ] && echo "SHORT OK" || echo "SHORT WRONG"; exit $bad
