#!/bin/sh
# The short form of places.py for the complete set: always the same bodies, one process, about two minutes in the container.
# usage: tests/places/short.sh PACKAGE [WORK]      PACKAGE holds bin/zepto and lib/zepto/; last line SHORT OK or SHORT WRONG
here=$(cd "$(dirname "$0")" && pwd)
if [ -n "$2" ]; then work=$2; mkdir -p "$work"; else work=$(mktemp -d "${TMPDIR:-/tmp}/places.XXXXXX") || exit 2; fi
python3 "$here/places.py" "$1" "$work" --batches "${BATCHES:-60}" --bodies 12 --seed "${SEED:-1}" --show 3 --seconds 15; status=$?
[ -n "$2" ] || rm -r -- "${work:?}"
if [ $status = 0 ]; then echo "SHORT OK"; else echo "SHORT WRONG"; fi
exit $status
