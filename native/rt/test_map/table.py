# Puts the lines "name value" of several runs side by side.   usage: table.py title=file ...   (several files of one title: the best of them)
import sys
cols = {}
for a in sys.argv[1:]:
    title, f = a.split('=')
    for line in open(f):
        w = line.split()
        if len(w) == 2:
            c = cols.setdefault(title, {})
            c[w[0]] = min(float(w[1]), c.get(w[0], 1e9))
names = list(dict.fromkeys(n for c in cols.values() for n in c))
print(f"{'ns':24}" + ''.join(f"{t:>10}" for t in cols))
for n in names:
    print(f"{n:24}" + ''.join(f"{c[n]:10.1f}" if n in c else f"{'':10}" for c in cols.values()))
