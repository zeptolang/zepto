#!/bin/sh
# Writes sigs.txt, from which compiler/llvm/sigs.sh makes compiler/llvm/sigs.zepto: the functions of the runtime with their LLVM types and the attributes that
# clang found by itself. To be run on a Mac after every change of native/rt.   usage: sigs.sh
set -e
here=$(cd "$(dirname "$0")" && pwd); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
sh "$here/rt.sh" "$t" -S -emit-llvm
python3 - "$t" > "$here/sigs.txt" <<'PY'
import glob, re, sys
keep = {'cold', 'nofree', 'norecurse', 'noreturn', 'nosync', 'nounwind', 'willreturn'}
rows = {}
for f in sorted(glob.glob(sys.argv[1] + '/*.o')):
    text = open(f).read()
    groups = {}
    for n, a in re.findall(r'^attributes #(\d+) = \{(.*)\}$', text, re.M):
        m = re.findall(r'memory\([^)]*\)', a)
        groups[n] = [w for w in re.sub(r'memory\([^)]*\)|"[^"]*"(="[^"]*")?', ' ', a).split() if w in keep] + m
    for head, name, rest in re.findall(r'^define ([^@]*)@([\w.]+)\((.*)$', text, re.M):
        if 'internal' in head.split(): continue
        depth, k = 1, 0
        while depth: depth += {'(': 1, ')': -1}.get(rest[k], 0); k += 1
        params, tail = rest[:k - 1], rest[k:]
        types = []
        parts, depth, cur = [], 0, ''  # split at the commas outside of parentheses: initializes((0, 72)) has some inside
        for c in params:
            depth += {'(': 1, ')': -1}.get(c, 0)
            if c == ',' and depth == 0: parts.append(cur.strip()); cur = ''
            else: cur += c
        if cur.strip(): parts.append(cur.strip())
        for p in parts:
            types.append(p.split()[0] if re.match(r'(ptr|i\d+|double|float|\.\.\.)\b|\.\.\.', p) else '?')
        ret = head.split()[-1]
        if '?' in types or '...' in types or not re.fullmatch(r'void|ptr|i\d+|double', ret): continue
        n = re.search(r'#(\d+)', tail)
        rows[name] = (ret, ','.join(types), ' '.join(groups.get(n.group(1), []) if n else []))
for k in sorted(rows): print(k, *rows[k], sep='\t')
PY
wc -l "$here/sigs.txt"
