"""big_small.py ZC RT [CASES] [SEED]: big integers around the sizes of one and two limbs against Python's integers.
Builds one program with `ZC build ... --rt RT` in a temporary folder; prints BIG SMALL OK or the first difference."""
import os, random, subprocess, sys, tempfile
SRC = """fn main() {
    for line in read_lines() {
        let p = line.split(" ")
        let a = big(p[0])
        let b = big(p[1])
        let n = int(p[2])
        let q = if b == 0 { "-" } else { f"{a // b} {a % b} {trunc_div(a, b)} {trunc_mod(a, b)}" }
        let c = if a < b { -1 } else if a == b { 0 } else { 1 }
        print(f"{a + b} {a - b} {a * b} {q} {-a} {abs(a)} {c} {a << n} {a >> n} {a & b} {a | b} {a ^ b} {a * b - a} {(a + b) * (a - b)}")
    }
}
"""
zc, rt = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
cases = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
rnd = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
def num():
    k = rnd.choice([0, 1, 2, 5, 31, 32, 33, 62, 63, 64, 65, 96, 127, 128, 129, 200])
    v = rnd.choice([(1 << k) + rnd.randint(-2, 2), rnd.getrandbits(k) if k else 0, rnd.randint(0, 12), 10 ** rnd.randint(0, 40)])
    return rnd.choice([v, -v])
ins = [(num(), num(), rnd.choice([0, 1, 7, 63, 64, 65, 130])) for _ in range(cases)]
def trunc(a, b):  # toward zero, the remainder has the sign of a
    q = abs(a) // abs(b)
    return (q if (a < 0) == (b < 0) else -q), (abs(a) % abs(b)) * (-1 if a < 0 else 1)
def want(a, b, n):
    q = '-' if b == 0 else '%d %d %d %d' % (a // b, a % b, *trunc(a, b))
    return f'{a + b} {a - b} {a * b} {q} {-a} {abs(a)} {(a > b) - (a < b)} {a << n} {a >> n} {a & b} {a | b} {a ^ b} {a * b - a} {(a + b) * (a - b)}'
with tempfile.TemporaryDirectory() as t:
    with open(t + '/p.zepto', 'w') as f: f.write(SRC)
    subprocess.run([zc, 'build', t + '/p.zepto', '-o', t + '/p', '--rt', rt], check=True)
    out = subprocess.run([t + '/p'], input='\n'.join(f'{a} {b} {n}' for a, b, n in ins), capture_output=True, text=True)
got = out.stdout.split('\n')
for i, (a, b, n) in enumerate(ins):
    if i >= len(got) or got[i] != want(a, b, n):
        sys.exit(f'DIFFERS for {a} {b} {n}\n got  {got[i] if i < len(got) else out.stderr}\n want {want(a, b, n)}')
print(f'BIG SMALL OK ({cases} cases)')
