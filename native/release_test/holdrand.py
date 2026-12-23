"""holdrand.py DIR FILES SEED: random programs around texts that grow, with assignments inside of expressions, loop heads and
match arms (growrand.py has them as statements only). They print what they see; two compilers, or the two builds, must agree."""
import random, sys, os
out, files, seed = sys.argv[1], int(sys.argv[2]), sys.argv[3]
os.makedirs(out, exist_ok=True)
HEAD='''struct M { log: [str], n: int
    fn put(self, s: str) { self.n = (self.n * 31 + len(s) * 7 + (if len(s) > 0 { ord(s[-1]) + ord(s[len(s) // 2]) } else { 3 })) % 1000003
        if len(self.log) < 60 { self.log.append(s[-24:]) } }
    fn both(self, a: str, b: str) -> str { self.put(a)
        self.put(b)
        return a[-3:] + b[:3] }
}
fn id(s: str) -> str { return s }
fn plus(s: str) -> str { return s + "+" }
fn half(s: str) -> str { return s[len(s) // 2:] }
fn err(n: int, s: str) -> str {
    if n % 4 == 3 { fail("E" + s[-2:]) }
    return s
}
'''
class G:
    def __init__(s, r): s.r=r; s.k=0
    def v(s): return s.r.choice(s.vars)
    def new(s,p): s.k+=1; return f'{p}{s.k}'
    def blk(s,d,val):  # an expression with a block that may assign
        p='    '*d
        return 'if %s {\n%s%s    %s\n%s} else { %s }' % (s.cond(), s.simple(d+1), p, val(), p, val())
    def text(s,d,deep=True):
        r=s.r; v=s.v() + ('[:90]' if d > 3 else ''); k=r.random()  # t += t in a loop in a loop would double it again and again
        if k<.2: return r.choice(['"ab"','"-"','"x y z"','"\u00e9"','"0123456789"','""'])
        if k<.3: return f'str({r.choice(s.ints)})'
        if k<.5: return v
        if k<.6: return f'{v}[{r.choice(["-3:",":4","1:3"])}]'
        if k<.66: return f'plus({v})'
        if k<.7: return f'half({v})'
        if k<.75: return f'id({v})'
        if k<.8: return f'err({r.choice(s.ints)}, {v})'
        if k<.86: return f'{v}.strip()'
        if k<.9 or not deep: return f'"z".join([{v}, {s.v()}])[:200]'
        if k<.96: return '('+s.blk(d,lambda:s.text(d,False))+')'
        return f'm.both({s.text(d,False)}, {s.blk(d,lambda:s.text(d,False))})'
    def cond(s):
        r=s.r; v=s.v(); i=r.choice(s.ints)
        return r.choice([f'{v} == ""',f'{v} != {s.v()}',f'len({v}) % 3 == 1',f'{v}.endswith("+")',f'"b" in {v}',f'{i} % 3 == 1',f'{v} < {s.v()}',f'{i} == 2'])
    def simple(s,d):
        r=s.r;p='    '*d;v=s.v()
        return p+r.choice([f'{v} += {s.text(d,False)}',f'{v} += "k"',f'{v} = {v} + {s.text(d,False)} + "q"',f'{v} = ""',f'm.put({v})',f'{v} = {s.text(d,False)}'])+'\n'
    def stmt(s,d,loop):
        r=s.r;p='    '*d;v=s.v();k=r.random()
        if k<.2: return f'{p}{v} += {s.text(d)}\n'
        if k<.28: return f'{p}{v} = {v} + {s.text(d,False)} + {s.text(d)}\n'
        if k<.34: return f'{p}{v} = {s.text(d)}\n'
        if k<.38: a,b=r.sample(s.vars,2) if len(s.vars)>1 else (v,v); return f'{p}{a}, {b} = {b}, {s.text(d,False)}\n' if a!=b else ''
        if k<.5: return f'{p}m.put({s.text(d)})\n'
        if k<.54: return f'{p}m.put(f"{{{v}}}|{{len({v})}}|{{{s.v()}}}")\n'
        if k<.58 and loop: return f'{p}if {s.cond()} {{ {r.choice(["break","continue","return "+s.v()])} }}\n'
        if d>6: return f'{p}{v} += "."\n'
        if k<.64:
            return f'{p}try {{\n{s.block(d+1,3,loop)}{p}}} catch e{d} {{\n{p}    {v} += e{d}[:9]\n{s.block(d+1,1,loop)}{p}}}\n'
        if k<.72: return f'{p}if {s.cond()} {{\n{s.block(d+1,3,loop)}{p}}} else {{\n{s.block(d+1,2,loop)}{p}}}\n'
        if k<.76:
            return f'{p}m.put(match {r.choice(s.ints)} % 3 {{\n{p}    0 => {{\n{s.simple(d+2)}{p}        {s.text(d+2,False)}\n{p}    }}\n{p}    1 => {s.text(d+1,False)}\n{p}    _ => "w"\n{p}}})\n'
        if k<.79: return f'{p}m.put(str(len([1 for q in {v}[:30] if q == {s.v()}[:1]])) + "".join([w + {s.v()}[:2] for w in {v}[:40].split("b")]))\n'
        if k<.82:
            w=s.new('t'); s.vars.append(w); keep=list(s.vars); b=s.block(d,3,loop); s.vars=[x for x in keep if x!=w]
            return f'{p}if true {{\n{p}    let {w} = {s.v()}\n'+''.join('    '+l+'\n' for l in b.splitlines())+f'{p}    for z{d} in range(2) {{ {w} += "t" }}\n{p}    m.put({w})\n{p}}}\n'
        if k<.85:
            keep=s.vars; s.vars=[v]; w=s.new('u')
            t=f'{p}if true {{\n{p}    let {v} = {v}[-5:] + "s"\n{p}    for {w} in range(3) {{\n{p}        {v} += "h"\n{p}        for x{w} in range(2) {{ m.put({v}) }}\n{p}    }}\n{p}}}\n'
            s.vars=keep; return t
        i=s.new('i')
        if k<.95:
            h=r.choice([f'for {i} in range({r.randint(1,5)})',f'for {i} in range(len({v}) % 5)',f'for {i} in range(if {s.cond()} {{\n{s.simple(d+1)}{p}    2\n{p}}} else {{ 3 }})'])
            s.ints.append(i); b=s.block(d+1,3,True)
            if r.random()<.5: b=f'{p}    m.put({s.v()} + str({i}))\n' if r.random()<.5 else f'{p}    if {s.cond()} {{ m.put({s.v()}) }}\n{p}    for y{i} in range(2) {{\n{p}        m.put({s.v()}[-7:] + str(y{i}))\n{p}        {r.choice(["if y%s == 0 { continue }"%i, "if m.n %% 5 == 0 { break }"%(), "if m.n % 97 == 0 { return "+s.v()+" }"])}\n{p}    }}\n'
            t=f'{p}{h} {{\n{b}{p}}}\n'
        else:
            s.ints.append(i); c=r.choice([s.cond(), s.blk(d,lambda:'true')])
            t=f'{p}let {i} = 0\n{p}while {i} < 4 and ({c}) {{\n{p}    {i} += 1\n{s.block(d+1,3,True)}{p}}}\n'
        s.ints.remove(i); return t
    def block(s,d,n,loop):
        return ''.join(s.stmt(d,loop) for _ in range(s.r.randint(1,n))) 
    def fn(s,j):
        r=s.r; s.vars=['a','b','c'][:r.randint(2,3)]; s.ints=['n','i']; 
        t=f'fn f{j}(g: str, n: int, m: M) -> str {{\n'+''.join(f'    let {v} = {r.choice(["g","chr(34)[:0]","id(g)","g[:9]"]).replace("chr(34)[:0]",chr(34)*2)}\n' for v in s.vars)
        t+='    for i in range(12) {\n        a += str(i)\n'+s.block(2,8,True)
        t+=''.join(f'        if len({v}) > {r.choice([300,3000,20000])} {{ {v} = {v}[:{r.choice([0,5,290])}] }}\n' for v in s.vars)
        t+=(f'        if n > 2 and i == 5 {{ b += f{j}(a[:50], n - 2, m) }}\n' if r.random()<.4 else '')+'    }\n'
        return t+'    m.put(a)\n    return a + "/" + b\n}\n'
for f in range(files):
    g=G(random.Random(f'{seed}/{f}')); N=10
    t=HEAD+''.join(g.fn(j) for j in range(N))+'fn main() {\n    for g in ["", "s", "0123456789" * 26, "abc " * 500, "long b" * 1500] {\n        for n in range(5) {\n'
    for j in range(N): t+=f'            let m{j} = M([], 1)\n            try {{ print("f{j}", f{j}(g, n, m{j})[-60:]) }} catch e {{ print("f{j} error", e) }}\n            print(m{j}.n, m{j}.log)\n'
    t+='        }\n    }\n}\n'
    open(f'{out}/h{seed}-{f}.zepto','w').write(t)
