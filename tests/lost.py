"""Changes of a copy of a part of a row: those that nobody sees must be refused, all others must compile (compiler/front/lost.zepto).

    python3 tests/lost.py build/zepto
"""
import subprocess, sys, tempfile
from pathlib import Path
zepto, file = sys.argv[1], Path(tempfile.mkdtemp()) / "c.zepto"
head = '''struct Part {
    name: str
    qty: int = 0
    tags: [str] = []
    subs: [Sub] = []

    fn bump(self) { self.qty += 1 }
    fn show(self) -> str { return f"{self.name} {self.qty}" }
    fn take(self) -> int {
        self.qty -= 1
        return self.qty
    }
}
struct Sub { n: int }
table Box { parts: [Part] = [], one: Part?, by: {str: Part} = {}, nums: [int] = [] }
fn first(b: Box) -> Part { return b.parts[0] }
fn maybe(b: Box, i: int) -> Part? {
    if i >= len(b.parts) { return none }
    let p = b.parts[i]
    return p
}
fn raise(p: Part) { p.qty = p.qty + 1 }
fn pick(b: Box, all: [Part]) -> Part {
    if len(all) > 0 { return all[0] }
    return b.parts[0]
}
'''
LOST='''let p = b.parts[0]; p.bump()
for p in b.parts { p.bump() }
let o = b.one; if o != none { o.qty = 5 }
first(b).qty = 7
let p, q = b.parts[0], b.parts[1]; p.qty = 7; print(q.qty)
match b.one { none => {}, p => { p.qty = 7 } }
let p = b.by.get("x"); if p != none { p.qty = 7 }
let p = b.by.get("x")!; p.qty = 7
for p in b.parts { if p.qty > 3 { p.qty = 3 } }
let p = b.parts[0]; let t = p.tags; t.append("x")
let p = b.parts[0]; for s in p.subs { s.n = 1 }
let p = first(b); p.qty = 7
let p = maybe(b, 0)!; p.qty = 7
let p = b.parts[0]; raise(p)
raise(first(b))
first(b).bump()
for p in [x for x in b.parts if x.qty > 0] { p.qty = 0 }
for p in sorted(b.parts, key=x => x.qty) { p.qty = 0 }
for k, p in b.by.items() { p.qty = len(k) }
for i, p in enumerate(b.parts) { p.qty = i }
let p = b.one ?? fail("no"); p.qty = 7
let p = b.parts[0]; print(p.qty); p.qty = 7
let p = b.parts[0]; let i = 0; while i < 3 { p.qty = p.qty + 1; i += 1 }
let t = b.nums; t.append(4)
let t = b.nums; t.sort()
sorted(b.parts, key=x => x.qty)[0].qty = 1
b.parts[:1][0].qty = 9
let s = b.parts[0:1]; s[0].qty = 7
for p in b.parts + [] { p.qty = 3 }
for p in (if len(b.parts) > 0 { b.parts } else { [] }) { p.qty = 4 }
(b.one ?? fail("no")).qty = 4
b.by.get("x")!.bump()
let p = b.parts[0]; if p.qty > 2 { p.bump() } else { p.qty = 0 }
for p in b.parts { p.qty += 1; p.tags.append("z") }
for p in b.parts[:2] { p.qty += 1 }
let p = b.parts[-1]; try { p.qty = 1 } catch e { print(e) }'''
FINE='''let p = b.parts[0]; p.bump(); print(p.qty)
let p = b.parts[0]; p.qty = 5; b.parts[0] = p
let out: [Part] = []; for p in b.parts { p.qty = 0; out.append(p) }; print(out)
let out: [Part] = []; for p in b.parts { out.append(p); p.qty = 0 }; print(out)
let o = b.one; if o != none { o.qty = 5; b.one = o }
let t = b.nums; t.sort(); print(t)
let t = b.nums; let last = t.pop(); print(last)
let t = b.nums; while len(t) > 0 { t.pop() }
let t = b.nums; while len(t) > 0 { print(t.pop()) }
let p = b.parts[0]; print(p.take())
let p = b.parts[0]; let n = 0; while n < 3 { print(p.qty); p.qty += 1; n += 1 }
b.parts[0].bump()
b.parts[0].qty = 4
for i in range(len(b.parts)) { b.parts[i].qty += 1 }
b.by["x"].qty = 3
let p = Part("n"); p.qty = 4
for p in b.parts { let s = p.show(); print(s) }
let p = b.parts[0]; let t = p.tags; t.append("x"); print(p.tags)
let p = b.parts[0]; let t = p.tags; t.append("x"); print(t)
let p = b.parts[0]; p.qty = 3; print(f"{p}")
let p = b.parts[0]; p.qty = 3; if p == b.parts[0] { print("same") }
let p = b.parts[0]; let f = () => p.qty; p.qty = 8; print(f())
let all = [Part("a")]; pick(b, all).qty = 9; print(all)
let all = [Part("a")]; let p = pick(b, all); p.qty = 9; print(all)
let seen = b.nums; for n in [1, 2] { if n in seen { continue }; seen.append(n); print(n) }
let m = b.by; m["y"] = Part("y"); print(len(m))
let p = b.parts[0]; p.subs.append(Sub(1)); print([s.n for s in p.subs])
let ps = b.parts; ps.sort(key=x => x.qty); print(ps[0].name)
let ps = [p for p in b.parts]; for p in ps { p.qty = 0 }; print(ps)
match b.one { none => {}, p => { p.qty = 7; print(p) } }
let total = 0; for p in b.parts { p.qty += 1; total += p.qty }; print(total)
let p = b.parts[0]; p.qty = 5; p = Part("other"); print(p)
let x = Part("n"); for p in b.parts + [x] { p.qty = 3 }; print(x)
let s = b.parts[:1]; s[0].qty = 7; print(s)
let x = Part("n"); let p = b.one ?? x; p.qty = 3; print(x)
let s = [1, 2][:1]; s.append(3)
let x, y = b.nums, b.nums; x.append(1); y.append(2); print(x, y)'''
bad=0
for want,cases in ((True,LOST),(False,FINE)):
    for c in cases.split('\n'):
        body='\n'.join('    '+l for l in c.replace('; ','\n').split('\n'))
        file.write_text(head+'fn work(b: Box) {\n'+body+'\n}\nfn main() { }\n')
        r=subprocess.run([zepto, 'check', str(file)],capture_output=True,text=True).stderr
        got='is lost' in r or 'it gets a copy' in r; other=[l for l in r.split('\n') if 'error:' in l and 'is lost' not in l and 'gets a copy' not in l]
        if got!=want or other: bad+=1; print('LOST' if want else 'FINE','WRONG:',c,'|',(other or ['no error'])[0][:150] if not got or other else r.split('\n')[0][:150])
print(bad,'wrong of',len(LOST.split('\n'))+len(FINE.split('\n')))
sys.exit(bad > 0)
