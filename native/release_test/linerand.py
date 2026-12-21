#!/usr/bin/env python3
"""Random programs that end with a runtime error in small functions that call each other, so that LLVM inlines them.
usage: linerand.py DIR FILES [SEED]     writes DIR/errSEED-N.zepto and 25 inputs each: the number of the place that fails"""
import os, random, sys
out, files = sys.argv[1], int(sys.argv[2]); seed = sys.argv[3] if len(sys.argv) > 3 else '1'
os.makedirs(out, exist_ok=True)
HEAD = '''struct Box {
    xs: [int], s: str?
    fn at(self, i: int) -> int {
        return self.xs[i]
    }
    fn text(self) -> str { return self.s! }
}
let table = {"a": 1, "b": 2}
let big_one = 9223372036854775807
'''
def fail(r, k):  # an expression that is an int, or fails when k is the place
    n = f'(if where == {k} {{ 1 }} else {{ 0 }})'
    return r.choice([
        f'[1, 2, 3][{n} * 5]', f'(10 // (1 - {n}))', f'(10 % (1 - {n}))', f'(big_one - 1 + 2 * {n})', f'(big_one // 2 * (2 + {n}))', f'Box([4, 5], none).at({n} * 2)',
        f'len(Box([], if {n} == 1 {{ none }} else {{ "text" }}).text())', f'table[if {n} == 1 {{ "zz" }} else {{ "a" }}]', f'int(if {n} == 1 {{ "x1" }} else {{ "7" }})',
        f'len("abc"[{n} * 3])', f'sum([100 // (x - 5 * {n}) for x in [5, 6]])', f'max([q // (1 - {n}) for q in [1, 2]])', f'sorted([3, 1], key=q => q // (1 - {n}))[0]', f'(-(0 - big_one - {n}))',
        f'apply(q => [7, 8][q * 2], {n})', f'ladder({n} * 9)', f'(2 ** (62 + {n}))', f'int(sqrt(1.0 - 2.0 * float({n})))'])
for f in range(files):
    r = random.Random(f'{seed}/{f}'); text, place = HEAD, 0
    text += 'fn apply(f: fn(int) -> int, x: int) -> int { return f(x) }\nfn ladder(n: int) -> int {\n    if n == 0 { return 1 }\n    if n == 4 { assert n != 4, "step four" }\n    return ladder(n - 1) + 1\n}\n'
    for j in range(8):
        body = []
        for _ in range(r.randint(1, 4)):
            c = r.random()
            if c < 0.45 and j:
                g = r.randrange(j); e = r.choice([f'g{g}(where, t)', f'g{g}(where,\n        t)'])
            else:
                e = fail(r, place); place += 1
            body.append(r.choice([f't = (t + {e}) % 1000', f'if where >= 0 {{ t = (t * 2 + {e}) % 1000 }}', f'for i in range(2) {{\n        t = ({e} + i) % 1000\n    }}', f'let v{len(body)} = {e}\n    t += v{len(body)} % 10']))
        text += f'fn g{j}(where: int, x: int) -> int {{\n    let t = x\n    ' + '\n    '.join(body) + '\n    return t\n}\n'
    text += 'fn main() {\n    let where = int(read_all().strip())\n' + ''.join(f'    print(g{j}(where, {j}))\n' for j in range(8)) + '}\n'
    open(f'{out}/err{seed}-{f}.zepto', 'w').write(text)
    for k in range(min(place, 25)): open(f'{out}/err{seed}-{f}-{k}.in', 'w').write(f'{k}\n')
