#!/usr/bin/env python3
"""Random modules of the IR, every operation of it in every shape of operands, built for ARM64 and x86-64 by `zc link` and run:
output, exit status and error text must be the same. The programs of tests/native/rand.py contain only what the front end
writes; this has shifts and divisions by registers, fused multiply-adds, many live values, calls of up to 24 arguments,
tries whose bodies change values and fail.
usage: [SYSTEM=darwin|linux] [JOBS=6] irrand.py ZC WORKDIR N [SEED]      on a Mac (linux: programs run in the container)
Exit status 1 on any difference; the module stays in WORKDIR."""
import os, random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(os.path.dirname(os.path.dirname(here))); top = os.path.dirname(os.path.dirname(root))
INTS = [0, 1, 2, 3, 5, 7, 8, 63, 64, 100, 127, 128, 129, 255, 256, 4095, 4096, 65535, 65536, 2**31 - 1, 2**31, 2**31 + 1, 2**32 - 1, 2**32, 2**53, 2**62, 2**63 - 1,
        -1, -2, -3, -7, -127, -128, -129, -4096, -65536, -65537, -2**31, -2**31 - 1, -2**32, -2**62, -2**63 + 1, -2**63]
FLOATS = [0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 1.5, 2.5, -2.5, 1e-300, 1e300, 3.7, -3.7, 4503599627370496.5, 9007199254740993.0, 9.2e18, -9.2e18, 9223372036854775807.0, -9223372036854775808.0,
          -9223372036854777856.0, 1e19, -1e19, 5e-324, float('inf'), float('-inf'), float('nan'), 0.1, 123456.789]
import struct
def fbits(x): return struct.unpack('<q', struct.pack('<d', x))[0]
CONDS = ['eq', 'ne', 'lt', 'le', 'gt', 'ge', 'ult', 'uge']

class Fn:
    def __init__(self, r, name, later):
        self.r, self.name, self.later = r, name, later
        self.np = r.choice([0, 1, 2, 3, 4, 6, 7, 9, 12, 24])
        self.cls = [r.choice('iif') for _ in range(self.np)]
        self.params = list(range(self.np))
        self.ret = r.choice('iiif')
        self.blocks, self.cur, self.depth, self.tries, self.budget = [], None, 0, 0, r.randint(20, 120)
        self.words = 16
        self.once = []  # registers written once, in this block or one before it on every way here
        self.line = 1
    def reg(self, c): self.cls.append(c); return len(self.cls) - 1
    def block(self): self.blocks.append([]); return len(self.blocks) - 1
    def enter(self, b): self.cur = b
    def ins(self, op, dst=-1, a=-1, b=-1, c=-1, imm=0, cond='eq', size=0, sym='-', t=-1, e=-1, args=()):
        self.line += 1
        self.blocks[self.cur].append([op, dst, a, b, c, imm, cond, size, 0, self.line, 0, sym, t, e, *args])
    def i(self): return self.r.choice(self.once) if self.once and self.r.random() < .3 else self.r.choice(self.iv)  # to read
    def d(self): return self.r.choice(self.iv)  # to write
    def f(self): return self.r.choice(self.fv)
    def imm(self): return self.r.choice(INTS) if self.r.random() < .7 else self.r.randint(-300, 300)

    def make(self):
        r = self.r
        self.enter(self.block())
        ni, nf = r.choice([2, 4, 8, 14, 25]), r.choice([1, 3, 8, 16])
        self.iv = [p for p in self.params if self.cls[p] == 'i']; self.fv = [p for p in self.params if self.cls[p] == 'f']
        for _ in range(ni): d = self.reg('i'); self.ins('const', d, imm=self.imm()); self.iv.append(d)
        for _ in range(nf): d = self.reg('f'); self.ins('fconst', d, imm=fbits(r.choice(FLOATS))); self.fv.append(d)
        self.base = self.reg('i'); self.ins('frame', self.base, imm=0)
        for k in range(16): self.ins('store', a=self.base, imm=8 * k, c=self.i(), size=8)
        self.body()
        # the result: every value mixed into one
        h = self.reg('i'); self.ins('const', h, imm=17)
        t = self.reg('i')
        for k in range(16): self.ins('load', t, self.base, imm=8 * k, size=8); self.ins('mul', h, h, imm=31); self.ins('xor', h, h, t)
        for v in self.iv: self.ins('mul', h, h, imm=1000003); self.ins('add', h, h, v)
        for v in self.fv: self.bits(t, v); self.ins('mul', h, h, imm=1000003); self.ins('xor', h, h, t)
        if self.ret == 'f': d = self.reg('f'); self.ins('and', h, h, imm=0xffffffff); self.ins('itof', d, h); self.ins('ret', a=d)
        else: self.ins('ret', a=h)
        return self

    def bits(self, d, v):  # the bits of a float, 0 for NaN: its sign is not the same on the two processors
        s = self.reg('i')
        self.ins('fbits', d, v); self.ins('fset', s, v, v, cond='eq'); self.ins('mul', d, d, s)

    def body(self):
        before = set(self.once)
        if self.once and self.r.random() < .6: d = self.d(); self.ins('xor', d, d, self.once.pop() if self.r.random() < .5 else self.once[-1])
        for _ in range(self.r.randint(1, 8)):
            if self.budget >= 0: self.step()
        self.once = [v for v in self.once if v in before]  # the others are not written on every way from here

    def step(self):
        r = self.r; self.budget -= 1; x = r.random()
        if x < (.4 if self.once else .08) and self.depth < 3 and self.budget > 0: return self.branch()
        if x < .13 and self.depth < 3: return self.loop()
        if x < .17 and self.tries < 2: return self.trying()
        if x < .30 and self.later: return self.call()
        if x < .42: return self.memory()
        if x < .60: return self.floats()
        self.int_op()

    def cond_jump(self, t, e):
        r = self.r
        if r.random() < .3: self.ins('fbr', a=self.f(), b=self.f(), cond=r.choice(CONDS[:6]), t=t, e=e)
        elif r.random() < .5: self.ins('br', a=self.i(), b=self.i(), cond=r.choice(CONDS), t=t, e=e)
        else: self.ins('br', a=self.i(), imm=self.imm(), cond=r.choice(CONDS), t=t, e=e)

    def branch(self):
        r = self.r; self.depth += 1
        at = self.cur; b1 = self.block(); self.enter(b1); self.body(); e1 = self.cur
        other = r.random() < .6
        if other: b2 = self.block(); self.enter(b2); self.body(); e2 = self.cur
        join = self.block()
        t, e = b1, (b2 if other else join)
        if r.random() < .5: t, e = e, t
        self.enter(at); self.cond_jump(t, e)
        self.enter(e1); self.ins('jmp', t=join)
        if other: self.enter(e2); self.ins('jmp', t=join)
        self.enter(join); self.depth -= 1

    def loop(self):
        self.depth += 1
        n = self.reg('i'); self.ins('const', n, imm=self.r.randint(1, 5))
        head = self.block(); self.ins('jmp', t=head); self.enter(head); self.body()
        t = self.reg('i'); self.ins('sub', t, n, imm=1); self.ins('mov', n, t)
        last = self.cur; out = self.block(); self.enter(last); self.ins('br', a=n, imm=0, cond='gt', t=head, e=out)
        self.enter(out); self.depth -= 1

    def trying(self):
        r = self.r; self.tries += 1; self.depth += 1
        w = self.words; self.words += 22
        fr = self.reg('i'); self.ins('frame', fr, imm=w)
        m = self.reg('i'); self.ins('call', m, sym='rt_try_enter', args=[fr])
        at = self.cur; body = self.block(); self.enter(body); self.body()
        if r.random() < .8:
            k = r.random(); d = self.d()
            if k < .2: self.ins('addv', d, d, imm=2**63 - 1); self.ins('addv', d, d, imm=2**63 - 1); self.ins('addv', d, d, imm=2**63 - 1)
            elif k < .4: self.ins('mulv', d, self.i(), self.i())
            elif k < .5: self.ins('subv', d, self.i(), self.i())
            elif k < .6: self.ins('negv', d, self.i())
            elif k < .8: self.ins('bound', a=self.i(), b=self.i())
            else: self.ins('bound', a=self.i(), imm=r.choice([0, 1, 8, 5000]))
            self.body()
        self.ins('call', sym='rt_try_leave', args=[fr]); end = self.cur
        catch = self.block(); self.enter(catch)
        if r.random() < .5: self.body()
        end2 = self.cur; join = self.block()
        self.enter(at)
        if r.random() < .5: self.ins('br', a=m, imm=0, cond='ne', t=catch, e=body)
        else: self.ins('br', a=m, imm=0, cond='eq', t=body, e=catch)
        self.enter(end); self.ins('jmp', t=join); self.enter(end2); self.ins('jmp', t=join)
        self.enter(join); self.tries -= 1; self.depth -= 1

    def call(self):
        r = self.r; g = r.choice(self.later)
        if self.depth > 1 and r.random() < .7: return self.int_op()
        args = [self.i() if g.cls[p] == 'i' else self.f() for p in g.params]
        d = self.d() if g.ret == 'i' else self.f()
        if r.random() < .15: d = -1
        if r.random() < .3: p = self.reg('i'); self.ins('addr', p, sym=g.name); self.ins('callr', d, p, args=args)
        else: self.ins('call', d, sym=g.name, args=args)

    def memory(self):
        r = self.r; k = r.random(); float = r.random() < .4; v = self.f() if float else self.d()
        if float and r.random() < .5: b = self.reg('i'); self.bits(b, v); clean = self.reg('f'); self.ins('bitsf', clean, b)
        else: clean = -1
        if k < .2:
            off = 8 * r.randint(0, 40)
            if clean >= 0: return self.ins('storeg', a=clean, imm=off, sym='bss')
            if float: return self.ins('loadg', v, imm=off, sym='bss')
            return self.ins('loadg', v, imm=off, sym='bss') if r.random() < .5 else self.ins('storeg', a=v, imm=off, sym='bss')
        if k < .3:
            p = self.reg('i'); self.ins('addr', p, sym='d.0', imm=r.choice([0, 16, 24]));  # not 8: an address, another one in every run
            return self.ins('load', self.d(), p, imm=r.randint(0, 7), size=1)
        byte = r.random() < .3; size = 1 if byte else 8
        if byte: v = self.d()
        if r.random() < .5:
            x = self.reg('i'); self.ins('and', x, self.i(), imm=127 if byte else 15); at = dict(b=x)
        else: at = dict(imm=r.randint(0, 127) if byte else 8 * r.randint(0, 15))
        if clean >= 0 and not byte: v = clean  # memory is read as ints too, which would show the sign of a NaN
        if clean < 0 and r.random() < .5 or float and clean < 0: self.ins('load', v, self.base, size=size, **at)
        else: self.ins('store', a=self.base, c=v, size=size, **at)

    def floats(self):
        r = self.r; k = r.random(); d = self.f()
        if k < .35: self.ins(r.choice(['fadd', 'fsub', 'fmul', 'fdiv']), d, self.f(), self.f())
        elif k < .45: self.ins(r.choice(['fmin', 'fmax']), d, self.f(), self.f())
        elif k < .60: self.ins(r.choice(['fneg', 'fabs', 'fsqrt', 'ffloor', 'fceil']), d, self.f())
        elif k < .66: self.ins(r.choice(['fmadd', 'fmsub', 'fnmsub', 'fnmadd']), d, self.f(), self.f(), self.f())
        elif k < .72: self.ins('itof', d, self.i())
        elif k < .78: self.ins('ftoi', self.d(), self.f())
        elif k < .84: self.bits(self.d(), self.f())
        elif k < .88: x = self.reg('i'); self.ins('and', x, self.i(), imm=~(0x7ff << 52)); self.ins('bitsf', d, x)
        elif k < .94: self.ins('fset', self.d(), self.f(), self.f(), cond=r.choice(CONDS[:6]))
        elif k < .97: self.ins('mov', d, self.f())
        else: self.ins('fconst', d, imm=fbits(r.choice(FLOATS)))

    def idiom(self):  # what tidy.zepto looks for: variables changed through copies, and `//` and `%` by a constant
        r = self.r; x = self.i()
        if r.random() < .5:
            if r.random() < .6: y = x; x = self.reg('i'); self.ins('mov', x, y); self.once.append(x)
            c = 1 << r.randint(0, 62) if r.random() < .8 else r.randint(1, 1000)
            q, m, e, s, t = (self.reg('i') for _ in range(5)); d = self.d()
            self.ins('sdiv', q, x, imm=c); self.ins('mul', m, q, imm=c); self.ins('sub', e, x, m); self.ins('sar', s, e, imm=63)
            if r.random() < .5: self.ins('add', d, q, s)
            else: self.ins('and', t, s, imm=c); self.ins('add', d, e, t)
            if r.random() < .1: self.ins('xor', d, d, r.choice([q, m, e, s]))
            if r.random() < .3: self.once.append(e)
            return
        t, u, w = self.reg('i'), self.reg('i'), self.reg('i'); y = self.i(); x = self.d()
        self.ins('mov', t, x)
        if r.random() < .5: self.once.append(t)
        if r.random() < .3: self.ins('mov', x, y)
        if r.random() < .3: self.int_op()
        self.ins(r.choice(['add', 'sub', 'mul', 'xor', 'min']), u, *r.choice([(t, y), (y, t), (t, t)]))
        if r.random() < .3: self.int_op()
        self.ins('mov', x, u)
        if r.random() < .3: self.ins('mov', w, u); self.ins('mov', self.d(), w)

    def int_op(self):
        r = self.r; k = r.random(); d, a = self.d(), self.i()
        if r.random() < .15: return self.idiom()
        if r.random() < .2: a = d
        if k < .45:
            op = r.choice(['add', 'sub', 'mul', 'and', 'or', 'xor', 'add', 'sub'])
            if r.random() < .5: self.ins(op, d, a, self.i())
            else: self.ins(op, d, a, imm=self.imm())
        elif k < .55:
            op = r.choice(['shl', 'shr', 'sar'])
            if r.random() < .5: self.ins(op, d, a, self.i())
            else: self.ins(op, d, a, imm=r.randint(0, 63))
        elif k < .68:
            if r.random() < .3: self.ins('sdiv', d, a, self.i())
            else: self.ins('sdiv', d, a, imm=r.choice(INTS[1:]) if r.random() < .5 else r.randint(1, 1000))
        elif k < .74: self.ins(r.choice(['min', 'max']), d, a, self.i())
        elif k < .80: self.ins(r.choice(['neg', 'not']), d, a)
        elif k < .88:
            if r.random() < .5: self.ins('set', d, a, self.i(), cond=r.choice(CONDS))
            else: self.ins('set', d, a, imm=self.imm(), cond=r.choice(CONDS))
        elif k < .93: self.ins('mov', d, a)
        elif k < .95: self.ins('const', d, imm=self.imm())
        else:  # checked, with operands that never overflow
            x, y = self.reg('i'), self.reg('i')
            self.ins('sar', x, a, imm=r.choice([2, 33])); self.ins('sar', y, self.i(), imm=33)
            op = r.choice(['addv', 'subv', 'mulv', 'negv'])
            if op == 'mulv': self.ins('sar', x, x, imm=33)
            self.ins(op, d, x, -1 if op == 'negv' else y)

    def text(self):
        out = [f'func {self.name}', 'regs ' + (''.join(self.cls) or '-'), 'params ' + ' '.join(map(str, self.params)), f'frame {self.words}',
               f'noregs {int(any(i[11] == "rt_try_enter" for b in self.blocks for i in b))}', 'where ' + self.name[2:]]
        for k, b in enumerate(self.blocks): out += [f'block {k}'] + [' '.join(map(str, i)) for i in b]
        return '\n'.join(out + ['end'])

def module(seed, target):
    r = random.Random(seed); fns = []
    for k in range(r.randint(2, 7)): fns.append(Fn(r, f'f_{chr(97 + k)}', list(fns)).make())
    m = Fn(r, 'f_main', []); m.cls, m.params, m.np = [], [], 0
    m.enter(m.block()); nl = m.reg('i'); m.ins('addr', nl, sym='d.0')
    for g in fns:
        for _ in range(3):
            args = []
            for p in g.params:
                a = m.reg(g.cls[p]); args.append(a)
                if g.cls[p] == 'i': m.ins('const', a, imm=r.choice(INTS) if r.random() < .7 else r.randint(-2**63, 2**63 - 1))
                else: m.ins('fconst', a, imm=fbits(r.choice(FLOATS)))
            d = m.reg(g.ret); m.ins('call', d, sym=g.name, args=args)
            m.ins('call', sym='rt_out_int' if g.ret == 'i' else 'rt_out_float', args=[d]); m.ins('call', sym='rt_out_str', args=[nl])
    m.ins('ret')
    data = (1).to_bytes(8, 'little') + bytes(8) + b'\n' + bytes(range(7, 30))
    return '\n'.join(['zepto-ir 1', 'target ' + target, 'main f_main', 'init f_init', 'bss 512', f'opt {seed & 1}', 'file x.zepto', f'data {len(data)}', 'x ' + data.hex(),
                      'sym d.0 0', 'rel 8 d.0 16', 'func f_init', 'regs -', 'params', 'frame 0', 'noregs 0', 'where init', 'block 0', 'ret -1 -1 -1 -1 0 eq 0 0 0 0 - -1 -1', 'end']
                     + [f.text() for f in fns] + [m.text()]) + '\n'

if __name__ == '__main__':
    zc, work, n = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3])
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    system = os.environ.get('SYSTEM', 'darwin'); os.makedirs(work, exist_ok=True)
    def build(k):
        for arch in ('arm64', 'amd64'):
            p = f'{work}/{k}.{arch}'
            open(p + '.ir', 'w').write(module(k, f'{system}/{arch}'))
            b = subprocess.run([zc, 'link', p + '.ir', '-o', p], cwd=root, capture_output=True, text=True)
            if b.returncode: return f'{k} {arch}: {b.stderr[-300:]}'
    again = []
    def run(k):
        res = []
        for arch in ('arm64', 'amd64'):
            try: p = subprocess.run([f'{work}/{k}.{arch}'], capture_output=True, timeout=60)
            except subprocess.TimeoutExpired: return f'{k}: {arch} runs over 60 s'
            if system == 'linux' and arch == 'amd64' and (p.returncode, p.stdout, p.stderr) == (-11, b'', b''):  # the emulator falls over now and then
                again.append(k); p = subprocess.run([f'{work}/{k}.{arch}'], capture_output=True, timeout=60)
            res.append((p.stdout, p.returncode, p.stderr))
        if res[0] != res[1]: return f'{k}: arm64 {str(res[0])[-400:]}\n    x86-64 {str(res[1])[-400:]}'
        for arch in ('arm64', 'amd64'):
            os.remove(f'{work}/{k}.{arch}'); os.remove(f'{work}/{k}.{arch}.ir')
        return res[0][1]
    ks = list(range(seed * 100000, seed * 100000 + n))
    with ThreadPoolExecutor(int(os.environ.get('JOBS', '6'))) as ex:
        if '--run' in sys.argv: out = list(ex.map(run, ks))
        else:
            bad = [b for b in ex.map(build, ks) if b]
            if bad: print('NOT BUILT', len(bad), *bad[:5], sep='\n'); sys.exit(1)
            if system == 'linux': sys.exit(subprocess.run([top + '/wt/bin/heavy', 'env', 'JOBS=4', 'SYSTEM=linux', 'python3', os.path.abspath(__file__), zc, work, str(n), str(seed), '--run'], cwd=root).returncode)
            out = list(ex.map(run, ks))
    bad = [o for o in out if isinstance(o, str)]
    print(f'{system}: {n} modules from {seed}: {len(bad)} differ; exit status 0: {out.count(0)}, 1: {out.count(1)}')
    for b in bad[:6]: print(b)
    if again: print('repeated once because the emulator fell over (signal 11, no output):', *sorted(again))
    if len(again) > max(3, n * .03): bad.append('crashes'); print('the emulator fails in 0.5% of the runs: this is too often for it')
    print('IRRAND OK' if not bad else 'IRRAND FAILED'); sys.exit(bool(bad))
