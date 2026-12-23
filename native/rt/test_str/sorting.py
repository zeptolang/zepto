"""sorting.py ZC RT [LISTS] [SEED]: sort, sorted, min and max of texts, of pairs with a text and of keys with several fields against Python's (by bytes).
The texts share prefixes of all lengths, have equal beginnings and contain bytes above 127. Prints SORTING OK or the first difference."""
import os, random, subprocess, sys, tempfile
SRC = """struct Row { name: str, n: int, at: int }
fn main() {
    for line in read_lines() {
        let words = line.split(",")
        let rows: [Row] = []
        let pairs: [(int, str)] = []
        for i, w in enumerate(words) {
            rows.append(Row(w, len(w) % 3, i))
            pairs.append((len(w) % 3, w))
        }
        print(",".join(sorted(words)))
        print(",".join(sorted(words, reverse=true)))
        print(",".join([str(r.at) for r in sorted(rows, key=(r) => r.name)]))
        print(",".join([str(r.at) for r in sorted(rows, key=(r) => r.name, reverse=true)]))
        print(",".join([str(r.at) for r in sorted(rows, key=(r) => (r.n, r.name))]))
        print(",".join([str(r.at) for r in sorted(rows, key=(r) => (r.n, r.name), reverse=true)]))
        print(",".join([f"{a}{b}" for a, b in sorted(pairs)]))
        print(",".join([f"{a}{b}" for a, b in sorted(pairs, reverse=true)]))
        print(",".join([str(r.at) for r in sorted(rows, key=(r) => (r.name, -r.n, r.at))]))
        print(",".join([str(r.at) for r in sorted(rows, key=(r) => (-r.n, r.name, r.at % 3 == 0, float(r.at) / 2.0), reverse=true)]))
        print(",".join([str(r.at) for r in sorted(rows, key=(r) => float(r.n) - 1.5)]))
        words.sort()
        print(",".join(words))
        print(min(words) + "," + max(words))
    }
}
"""
zc, rt = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
lists = int(sys.argv[3]) if len(sys.argv) > 3 else 400
rnd = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
def words():
    n = rnd.choice([1, 2, 3, 10, 24, 25, 48, 49, 64, 65, 100, 255, 256, 300, 511, 512, 700, 1500])
    pre = 'k' * rnd.choice([0, 0, 1, 7, 8, 9, 30]); alpha = rnd.choice(['ab', 'abcdefgh', '0123456789', 'a\u0436\u4e2d~'])
    tail = rnd.choice([1, 3, 8, 9, 12, 20])
    ws = [pre + ''.join(rnd.choice(alpha) for _ in range(rnd.randint(0, tail))) for _ in range(n)]
    if rnd.random() < .3: ws[rnd.randrange(n)] = pre[:rnd.randint(0, len(pre))]  # one that is a prefix of the others
    return ws
data = [words() for _ in range(lists)]
def want(ws):
    b = [w.encode() for w in ws]; j = lambda xs: b','.join(xs); at = lambda xs: j([str(i).encode() for i in xs]); r = range(len(b))
    name, two = (lambda i: b[i]), (lambda i: (len(b[i]) % 3, b[i])); p = lambda xs: j([str(a).encode() + c for a, c in xs]); q = [two(i) for i in r]
    return [j(sorted(b)), j(sorted(b, reverse=True)), at(sorted(r, key=name)), at(sorted(r, key=name, reverse=True)), at(sorted(r, key=two)),
            at(sorted(r, key=two, reverse=True)), p(sorted(q)), p(sorted(q, reverse=True)), at(sorted(r, key=lambda i: (b[i], -(len(b[i]) % 3), i))),
            at(sorted(r, key=lambda i: (-(len(b[i]) % 3), b[i], i % 3 == 0, i / 2), reverse=True)), at(sorted(r, key=lambda i: len(b[i]) % 3)), j(sorted(b)), min(b) + b',' + max(b)]
with tempfile.TemporaryDirectory() as t:
    with open(t + '/p.zepto', 'w') as f: f.write(SRC)
    subprocess.run([zc, 'build', t + '/p.zepto', '-o', t + '/p', '--rt', rt], check=True)
    data = [ws for ws in data if ','.join(ws)]
    out = subprocess.run([t + '/p'], input='\n'.join(','.join(ws) for ws in data).encode(), capture_output=True)
got = out.stdout.split(b'\n'); at = 0
for i, ws in enumerate(data):
    for k, w in enumerate(want(ws)):
        if at >= len(got) or got[at] != w: sys.exit(f'DIFFERS in list {i} ({len(ws)} texts), line {k}\n got  {got[at][:300] if at < len(got) else out.stderr}\n want {w[:300]}')
        at += 1
print(f'SORTING OK ({len(data)} lists)')
