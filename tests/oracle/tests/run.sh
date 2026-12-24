#!/bin/sh
# ok/: output and exit code as noted (.out, last line = code); no/: must be refused
cd "$(dirname "$0")"; O=../_build/oracle; bad=0
for f in ok/*.zepto; do b=${f%.zepto}
  if [ -f $b.in ]; then r=$($O run $f 2>&1 <$b.in; echo "[$?]"); else r=$($O run $f 2>&1 </dev/null; echo "[$?]"); fi
  if [ "$1" = new ] && [ ! -f $b.out ]; then printf "%s\n" "$r" > $b.out; fi
  [ "$r" = "$(cat $b.out)" ] || { echo "DIFFERS $b"; bad=1; }
done
for f in no/*.zepto; do $O run $f >/dev/null 2>&1; c=$?; [ $c = 2 ] || { echo "NOT REFUSED ($c) $f"; bad=1; }; done
[ $bad = 0 ] && echo "all fine"; exit $bad
