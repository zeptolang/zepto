#!/bin/sh
# Everything of the runtime hunt in one go, for a branch such as `next`. Run it through bin/heavy:
#   cd <working copy> && .../bin/dx sh -c 'CGO_ENABLED=0 go build -trimpath -o build/zepto .'
#   .../bin/heavy sh tests/web/hunt_all.sh build/zepto [--long] [--bench=path/to/zepto-bench] [--lose-ms=0]
# Without --long: the full (not --quick) passing tests and the findings, about 3 minutes.
# --long adds the 15-minute load test; --bench the services of zepto-bench (about 10 minutes).
[ -x "$1" ] || { echo "usage: tests/web/hunt_all.sh path/to/zepto [--long] [--bench=DIR] [--lose-ms=N]"; exit 2; }
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); shift
long= bench= lose=0
for a in "$@"; do case $a in --long) long=1 ;; --bench=*) bench=${a#--bench=} ;; --lose-ms=*) lose=${a#--lose-ms=} ;; esac; done
cd "$(dirname "$0")" || exit 1
bad=0
for t in http json escape atomic; do python3 hunt_$t.py "$zepto" || bad=1; done
python3 hunt_kill.py "$zepto" --lose-ms="$lose" || bad=1
sh found/run.sh "$zepto" || true
[ -n "$long" ] && { python3 hunt_soak.py "$zepto" --minutes=15 || bad=1; }
[ -n "$bench" ] && { python3 hunt_bench.py "$zepto" "$bench" || bad=1; }
[ $bad = 0 ] && echo "hunt: all passing tests pass (findings above)"
exit $bad
