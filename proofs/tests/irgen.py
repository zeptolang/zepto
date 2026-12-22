"""Random modules of the IR: every operation in every shape of operands, many live values, calls of up to 24 arguments, tries whose bodies
change values and fail. Taken from selfx86/tests/irrand.py (which compares the two processors), but all results are printed as whole numbers.
`module(seed)` is one of them; `table()` calls every operation with every pair of awkward values. `wild(seed)` cannot be run: it is
full of what the optimizer looks for (headers of lists, bounds, maps, loops with and without calls, failing blocks, closures) in every order.
`numbers()` has every number at which a generator could choose another instruction.
usage: irgen.py [--wild] DIR SEED N | irgen.py DIR --numbers"""
import random, struct, sys
INTS = [0, 1, 2, 3, 5, 7, 8, 63, 64, 100, 127, 128, 129, 255, 256, 4095, 4096, 65535, 65536, 2**31 - 1, 2**31, 2**31 + 1, 2**32 - 1, 2**32, 2**53, 2**62, 2**63 - 1,
        -1, -2, -3, -7, -127, -128, -129, -4096, -65536, -65537, -2**31, -2**31 - 1, -2**32, -2**62, -2**63 + 1, -2**63]
FLOATS = [0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 1.5, 2.5, -2.5, 1e-300, 1e300, 3.7, -3.7, 4503599627370496.5, 9007199254740993.0, 9.2e18, -9.2e18, 9223372036854775807.0, -9223372036854775808.0,
          -9223372036854777856.0, 1e19, -1e19, 5e-324, float('inf'), float('-inf'), float('nan'), 0.1, 123456.789]
def fbits(x): return struct.unpack('<q', struct.pack('<d', x))[0]
CONDS = ['eq', 'ne', 'lt', 'le', 'gt', 'ge', 'ult', 'uge']

class Fn:
    deep = 3  # how many loops and branches in each other
    def __init__(self, r, name, later):
        self.r, self.name, self.later = r, name, later
        self.np = r.choice([0, 1, 2, 3, 4, 6, 7, 9, 12, 24])
        self.cls = [r.choice('iif') for _ in range(self.np)]
        self.params = list(range(self.np))
        self.ret = r.choice('iiif')
        self.blocks, self.cur, self.depth, self.tries, self.budget = [], None, 0, 0, r.randint(20, 120)
        self.base = -1  # the register with the address of its words of memory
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
        if x < (.4 if self.once else .08) and self.depth < self.deep and self.budget > 0: return self.branch()
        if x < .13 and self.depth < self.deep: return self.loop()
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

    def counter(self): n = self.reg('i'); self.ins('const', n, imm=self.r.randint(1, 5)); return n

    def loop(self):
        self.depth += 1
        n = self.counter()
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
            off = r.randint(0, 4) if r.random() < .25 else -1  # one thing is not as it should be, so this is no `//` and no `%`
            c2 = r.choice([c + 1, max(c >> 1, 1)])
            self.ins('sdiv', q, x, imm=c); self.ins('mul', m, q, imm=c2 if off == 0 else c); self.ins('sub', e, self.i() if off == 1 else x, m)
            self.ins('sar', s, e, imm=r.choice([1, 2, 31, 62]) if off == 2 else 63)
            if r.random() < .5: self.ins('add', d, q, e if off == 3 else s)
            else: self.ins('and', t, s, imm=c2 if off == 3 else c); self.ins('add', d, q if off == 4 else e, t)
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
            if op != 'negv' and r.random() < .3: self.ins(op, y, x, y); self.ins('mov', d, y)  # into one of its operands
            else: self.ins(op, d, x, -1 if op == 'negv' else y)

    def text(self):
        noregs = any(i[11] == 'rt_try_enter' for b in self.blocks for i in b)
        if noregs:  # words of the frame are read and written by a number there, never by an index: `framesOk`
            for b in self.blocks:
                for i in b:
                    if i[0] == 'frame' and i[1] == self.base: i[0], i[11] = 'addr', 'bss'
        out = [f'func {self.name}', 'regs ' + (''.join(self.cls) or '-'), 'params ' + ' '.join(map(str, self.params)), f'frame {self.words}',
               f'noregs {int(noregs)}', 'where ' + self.name[2:]]
        for k, b in enumerate(self.blocks): out += [f'block {k}'] + [' '.join(map(str, i)) for i in b]
        return '\n'.join(out + ['end'])

class Wild(Fn):
    def make(self):
        self.quiet = 0  # inside a loop that calls nothing: only then may headers move out of it
        self.pairs, self.lists = [], []
        self.deep = self.r.choice([3, 3, 6]); self.budget *= self.r.choice([1, 1, 3])
        super().make()
        if self.r.random() < .25:  # the blocks in another order than they run
            order = list(range(1, len(self.blocks))); self.r.shuffle(order); order = [0] + order
            place = {b: k for k, b in enumerate(order)}; place[-1] = -1
            self.blocks = [self.blocks[b] for b in order]
            for k, b in enumerate(self.blocks):
                for i in b: i[12], i[13] = place[i[12]], place[i[13]]
                # A block that begins with a call gets a load before it: `allocate` does not see that such a call destroys a value that is defined further
                # down in the text (COVERAGE.md, "Bugs found"). When that is repaired, this can go.
                if b[0][0] in ('call', 'callr'): self.cur = k; self.ins('loadg', self.reg('i'), sym='bss'); b.insert(0, b.pop())
        return self

    def ins(self, *a, **kw):  # few lines in two files: an error names both
        super().ins(*a, **kw)
        self.blocks[self.cur][-1][9:11] = [self.r.randint(1, 9), self.r.randint(0, 1)]

    def imm(self):  # those that fit into 12 bits, into twice 12, and nearly
        return super().imm() if self.r.random() < .8 else self.r.choice([1, -1]) * (self.r.choice([4095, 4096, 4097, 0xffffff, 0x1000000]) if self.r.random() < .5 else self.r.randint(4097, 2**24 - 1))

    def body(self):
        if not self.lists:
            self.lists = [self.reg('i') for _ in range(3)]
            for l in self.lists: self.new_list(l)
            self.option = self.reg('i'); self.new_list(self.option)
        before = list(self.pairs)
        super().body()
        self.pairs = [p for p in self.pairs if p in before]  # as with `once`

    def text(self):
        """Nothing is read for nothing: `optimize` drops a header, or the default of a map, whose register is never read, and the checker refuses
        a function if the program keeps something over a call only for that (`let n = len(xs)` behind a call, and n is never used)."""
        ins = [i for b in self.blocks for i in b]
        while True:
            read, size = {x for i in ins for x in (*i[2:5], *i[14:])}, len(ins)
            for i in ins:
                if i[1] >= 0 and i[1] not in read:
                    if i[0] == 'load': i[8] = 0  # now it stays
                    if i[11] == 'map_getOr': i[11] = 'map_at'; i.pop()
            ins = [i for i in ins if not (i[0] == 'mov' and i[1] not in read)]
            if len(ins) == size: return super().text()

    def base_(self): return self.r.choice(self.lists)  # a register that holds a list

    def new_list(self, l):  # an address from memory: a list never stands at a constant
        self.ins('load', l, self.base, imm=8 * self.r.randint(0, 15), size=8)

    def header(self, d=None):
        a = self.base_()
        if d is None: d = a if self.r.random() < .06 else self.d()
        self.ins('load', d, a, imm=self.r.choice([8, 8, 8, 0, 16]), size=8); self.blocks[self.cur][-1][8] = 1
        return d

    def step(self):
        r = self.r; x = r.random()
        if x < .16: self.budget -= 1; self.header(); return
        if x < .24:
            self.budget -= 1; n = self.header(self.reg('i') if r.random() < .5 else None); a = self.i()
            if self.pairs and r.random() < .5: a, n = r.choice(self.pairs)
            self.pairs = self.pairs[-3:] + [(a, n)]
            return self.ins('bound', a=a, b=n)
        if x < .27: self.budget -= 1; return self.ins('mov', self.base_(), self.base_()) if r.random() < .6 else self.new_list(self.base_())
        if x < .285: self.budget -= 1; return self.failing()
        if x < .30: self.budget -= 1; return self.maybe()
        if x < .31: self.budget -= 1; return self.closure()
        if x < .32: self.budget -= 1; return self.far()
        if x < .36 and not self.quiet: self.budget -= 1; return self.map_()
        super().step()

    def call(self):
        if self.quiet or not self.later: return self.int_op()
        super().call()
        self.pairs = []  # as in `map_`

    def cond_jump(self, t, e):  # a comparison and a branch on its result, which may become one
        r = self.r
        if r.random() < .5: return super().cond_jump(t, e)
        x = self.reg('i')
        if r.random() < .6: self.ins('fset', x, self.f(), self.f(), cond=r.choice(CONDS[:6]))
        else: self.ins('set', x, self.i(), self.i(), cond=r.choice(CONDS))
        if r.random() < .1: self.int_op()
        self.ins('br', a=x, imm=0, cond=r.choice(['eq', 'ne', 'ne', 'gt']), t=t, e=e)

    def counter(self): return self.d()  # it need not end

    def closure(self):  # a call that is not named, between two readings of the same header; also in a loop that calls nothing else
        l = self.base_(); p = self.reg('i'); self.ins('addr', p, sym='f_main')
        for k in range(2):
            self.ins('load', self.d(), l, imm=8, size=8); self.blocks[self.cur][-1][8] = 1
            if k == 0: self.ins('callr', self.d(), p)
        self.pairs = []

    def far(self):  # offsets at the end of what an instruction holds
        size = self.r.choice([1, 8]); off = size * self.r.choice([4094, 4095, 4096, 4097, 8191])
        if self.r.random() < .5: self.ins('load', self.d(), self.base_(), imm=off, size=size)
        else: self.ins('store', a=self.base_(), c=self.i(), imm=off, size=size)

    def maybe(self):  # a list that may be none: its headers are read behind the question
        at = self.cur; b = self.block(); self.enter(b); x, l = self.reg('i'), self.option
        self.ins('mov', x, l); self.blocks[b][-1][8] = 1
        self.ins('load', self.d(), x, imm=8, size=8); self.blocks[b][-1][8] = 1
        join = self.block(); self.ins('jmp', t=join); self.enter(at); self.ins('br', a=l, imm=0, cond='ne', t=b, e=join); self.enter(join)

    def trying(self):
        if self.quiet: return self.int_op()
        super().trying()

    def failing(self):  # a block that ends in a call that does not return, perhaps behind one that does
        at = self.cur; b = self.block(); self.enter(b); once, pairs = list(self.once), list(self.pairs)
        for _ in range(self.r.randint(0, 2)): self.int_op() if self.r.random() < .5 else self.header()
        if self.r.random() < .3: self.ins('call', sym='rt_out_int', args=[self.i()]); self.header()
        self.ins('call', sym='rt_fail', args=[self.i()]); self.ins('dead'); self.once, self.pairs = once, pairs
        join = self.block(); self.enter(at); self.cond_jump(b, join); self.enter(join)

    def loop(self):
        r = self.r; quiet = r.random() < .7
        if quiet: self.quiet += 1
        if r.random() < .15:  # a second way to the head
            pre = self.block(); self.ins('br', a=self.i(), imm=self.imm(), cond='lt', t=pre, e=pre + 1); self.enter(pre)
        if r.random() < .5: super().loop()
        else:  # the question at the head
            self.depth += 1; head = self.block(); self.ins('jmp', t=head); self.enter(head)
            if r.random() < .7: self.header()
            body = self.block(); self.enter(body); self.body(); last = self.cur; out = self.block()
            self.enter(head); self.cond_jump(body, out); self.enter(last); self.ins('jmp', t=head); self.enter(out); self.depth -= 1
        if quiet: self.quiet -= 1

    def map_(self):  # m[k] = m.get(k, d) op x, nearly
        r = self.r; m, k = self.base_(), self.i()
        self.pairs = []  # the checker does not remember a check over a fused update; the front end reads the length anew there
        v = self.f() if r.random() < .3 else -1
        def bits(): k = self.reg('i') if r.random() < .5 else self.d(); self.ins('fbits', k, v); return k
        if v >= 0: k = bits()
        def copy(x):
            if r.random() < .3: y = self.reg('i') if r.random() < .5 else self.d(); self.ins('mov', y, x); return y
            return x
        d = self.reg('i') if r.random() < .6 else self.d()
        if r.random() < .6: self.ins('call', d, sym='map_getOr', args=[m, k, self.i()])
        else: self.ins('call', d, sym='map_at', args=[m, k])
        m2, k2 = copy(m), copy(k)
        if v >= 0 and r.random() < .3: self.ins('fadd', v, v, self.f())
        for _ in range(r.choice([0, 1, 1, 2, 4, 18])):
            x = r.random()
            if x < .6: self.int_op()
            elif x < .8: self.floats()
            elif x < .9: self.header()
            elif x < .93: self.memory()
            elif x < .97: self.call()
            else: self.ins('storeg', a=self.i(), imm=8 * r.randint(0, 40), sym='bss')
        if v >= 0 and r.random() < .6: k2 = bits()
        if r.random() < .08: m2 = self.base_()
        if r.random() < .08: k2 = self.i()
        self.ins('call', sym='map_set', args=[m2, k2, d if r.random() < .5 else self.i()])
        if r.random() < .2:  # little or nothing behind it in the block
            if r.random() < .5: self.ins('const', self.d(), imm=self.imm())
            j = self.block(); self.ins('jmp', t=j); self.enter(j)

def wild(seed, target='darwin/arm64'):
    r = random.Random(seed); fns = []
    for k in range(r.randint(2, 5)): fns.append(Wild(r, f'f_{chr(97 + k)}', list(fns)).make())
    m = Fn(r, 'f_main', []); m.cls, m.params, m.np = [], [], 0; m.enter(m.block()); m.ins('ret')
    return text(fns + [m], 1, target)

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
            if g.ret == 'f': x = m.reg('i'); m.bits(x, d); d = x
            m.ins('call', sym='rt_out_int', args=[d]); m.ins('call', sym='rt_out_str', args=[nl])
    m.ins('ret')
    return text(fns + [m], seed & 1, target)

def text(fns, opt, target):
    data = (1).to_bytes(8, 'little') + bytes(8) + b'\n' + bytes(range(7, 30))
    return '\n'.join(['zepto-ir 1', 'target ' + target, 'main f_main', 'init f_init', 'bss 512', f'opt {opt}', 'file x.zepto', f'data {len(data)}', 'x ' + data.hex(),
                      'sym d.0 0', 'rel 8 d.0 16', 'func f_init', 'regs -', 'params', 'frame 0', 'noregs 0', 'where init', 'block 0', 'ret -1 -1 -1 -1 0 eq 0 0 0 0 - -1 -1', 'end']
                     + [f.text() for f in fns]) + '\n'

def table(part=0, parts=1, target='darwin/arm64'):
    """Every operation as a function of its own, called with all pairs of INTS or FLOATS; those with a number in the instruction once for
    every number in INTS. An overflow or a bad index is caught and gives 77 777. Every parts-th of these functions, from `part`."""
    fns = []
    def fn(cls, ret, body):
        g = Fn(random.Random(0), f'f_t{len(fns)}', []); g.cls, g.params, g.np, g.ret, g.words = list(cls), list(range(len(cls))), len(cls), ret, 0
        g.enter(g.block()); body(g); fns.append(g)
    def op(name, a, b, d, checked=False, **kw):  # b: 'r' a register, or a number
        def body(g):
            r = g.reg(d); args = dict(a=0, **(dict(b=1) if b == 'r' else dict(imm=b) if b is not None else {}), **kw)
            if checked:
                g.words = 22; f = g.reg('i'); g.ins('frame', f, imm=0); m = g.reg('i'); g.ins('const', r, imm=0); g.ins('call', m, sym='rt_try_enter', args=[f])
                body_, bad = g.block(), g.block(); g.ins('br', a=m, imm=0, cond='ne', t=bad, e=body_)
                g.enter(body_); g.ins(name, **args) if name == 'bound' else g.ins(name, r, **args); g.ins('call', sym='rt_try_leave', args=[f]); g.ins('ret', a=r)
                g.enter(bad); g.ins('const', r, imm=77777); g.ins('ret', a=r)
            else:
                g.ins(name, r, **args)
                if d == 'f': x = g.reg('i'); g.bits(x, r); r = x
                g.ins('ret', a=r)
        fn(a + a if b == 'r' else a, 'i', body)
    for b in ['r'] + INTS:
        for o in ['add', 'sub', 'mul', 'and', 'or', 'xor', 'sdiv']: op(o, 'i', b, 'i')
        for o in ['addv', 'subv', 'mulv']: op(o, 'i', b, 'i', True)
        op('bound', 'i', b, 'i', True)
        for c in CONDS:
            op('set', 'i', b, 'i', cond=c)
            def jump(g, b=b, c=c):
                t, e = g.block(), g.block(); g.enter(0); g.ins('br', a=0, cond=c, t=t, e=e, **(dict(b=1) if b == 'r' else dict(imm=b)))
                r = g.reg('i'); g.enter(t); g.ins('const', r, imm=1); g.ins('ret', a=r); g.enter(e); g.ins('const', r, imm=2); g.ins('ret', a=r)
            fn('ii' if b == 'r' else 'i', 'i', jump)
    for b in ['r'] + list(range(64)):
        for o in ['shl', 'shr', 'sar']: op(o, 'i', b, 'i')
    for o in ['min', 'max']: op(o, 'i', 'r', 'i')
    for o in ['neg', 'not', 'mov']: op(o, 'i', None, 'i')
    op('negv', 'i', None, 'i', True); op('itof', 'i', None, 'f'); op('ftoi', 'f', None, 'i')
    for o in ['fadd', 'fsub', 'fmul', 'fdiv', 'fmin', 'fmax']: op(o, 'f', 'r', 'f')
    for o in ['fneg', 'fabs', 'fsqrt', 'ffloor', 'fceil', 'mov']: op(o, 'f', None, 'f')
    for c in CONDS[:6]:
        op('fset', 'f', 'r', 'i', cond=c)
        def fjump(g, c=c):
            t, e = g.block(), g.block(); g.enter(0); g.ins('fbr', a=0, b=1, cond=c, t=t, e=e)
            r = g.reg('i'); g.enter(t); g.ins('const', r, imm=1); g.ins('ret', a=r); g.enter(e); g.ins('const', r, imm=2); g.ins('ret', a=r)
        fn('ff', 'i', fjump)
    for o in ['fmadd', 'fmsub', 'fnmsub', 'fnmadd']:
        def fused(g, o=o): r = g.reg('f'); g.ins(o, r, 0, 1, 2); x = g.reg('i'); g.bits(x, r); g.ins('ret', a=x)
        fn('fff', 'i', fused)
    for ended in (0, 1, 2, None):  # three tries, one in the other: leaving one ends those inside it as well; says which one catches
        def nested(g, ended=ended):
            g.words = 66; fs = []
            for k in range(3):
                f, m = g.reg('i'), g.reg('i'); g.ins('frame', f, imm=22 * k); g.ins('call', m, sym='rt_try_enter', args=[f]); fs.append(f)
                on, bad = g.block(), g.block(); g.ins('br', a=m, imm=0, cond='ne', t=bad, e=on)
                r = g.reg('i'); g.enter(bad); g.ins('const', r, imm=100 + k)
                if k: g.ins('call', sym='rt_try_leave', args=[fs[0]])
                g.ins('ret', a=r); g.enter(on)
            if ended is not None: g.ins('call', sym='rt_try_leave', args=[fs[ended]])
            if ended != 0:
                g.ins('bound', a=0, imm=5); g.ins('call', sym='rt_try_leave', args=[fs[0]])
            r = g.reg('i'); g.ins('const', r, imm=7); g.ins('ret', a=r)
        fn('i', 'i', nested)
    def many(g):  # more values at a time than one instruction reaches in the frame (32 KB)
        vs = []
        for k in range(4300):
            v = g.reg('i'); g.ins('mul', v, 0, imm=2 * k + 1)
            if k % 3 == 0: x = v; v = g.reg('f'); g.ins('itof', v, x)
            vs.append(v)
        h, t = g.reg('i'), g.reg('i'); g.ins('const', h, imm=17)
        for v in vs:
            if g.cls[v] == 'f': g.ins('fbits', t, v)
            g.ins('mul', h, h, imm=1000003); g.ins('xor', h, h, t if g.cls[v] == 'f' else v)
        g.ins('ret', a=h)
    for size, c in ((8, 'i'), (1, 'i'), (8, 'f')):  # memory: a place given by a register or by a number, called through a pointer
        def memory(g, size=size, c=c):
            g.words = 16; base, k, h, p = (g.reg('i') for _ in range(4)); g.ins('frame', base, imm=0); g.ins('and', k, 0, imm=7); g.ins('const', h, imm=0)
            for o in range(16): g.ins('store', a=base, imm=8 * o, c=h, size=8)
            v = g.reg(c); g.ins('mov', v, 1); g.ins('store', a=base, b=k, c=v, size=size); g.ins('store', a=base, imm=64 + 3 * size, c=v, size=size)
            for at in (dict(b=k), dict(imm=64 + 3 * size), dict(imm=0)):
                x = g.reg(c); g.ins('load', x, base, size=size, **at)
                if c == 'f': y = g.reg('i'); g.bits(y, x); x = y
                g.ins('mul', h, h, imm=31); g.ins('add', h, h, x)
            g.ins('ret', a=h)
        fn('i' + c, 'i', memory); to = fns[-1].name
        def through(g, to=to): p, x = g.reg('i'), g.reg('i'); g.ins('addr', p, sym=to); g.ins('callr', x, p, args=[0, 1]); g.ins('ret', a=x)
        fn('i' + c, 'i', through); fns[-1].needs = fns[-2]
    def bases(g):  # addresses in all registers that calls keep, with no, a short and a long displacement
        g.words = 48; h, x, z = g.reg('i'), g.reg('i'), g.reg('i'); ps = [g.reg('i') for _ in range(10)]
        g.ins('mov', h, 0); g.ins('and', z, 0, imm=0)
        for k, p in enumerate(ps): g.ins('frame', x, imm=k); g.ins('add', p, x, z)
        g.ins('call', x, sym=fns[0].name, args=[0, 0])
        for off in (0, 8, 128, 296):
            for k, p in enumerate(ps): g.ins('mul', h, h, imm=31); g.ins('add', h, h, imm=k); g.ins('store', a=p, imm=off, c=h, size=8)
            for p in ps: g.ins('load', x, p, imm=off, size=8); g.ins('xor', h, h, x)
        g.ins('ret', a=h)
    fn('i', 'i', bases); fns[-1].needs = fns[0]
    def wide(g):  # more arguments on the stack than a short displacement reaches
        h = g.reg('i'); g.ins('const', h, imm=1)
        for v in g.params: g.ins('mul', h, h, imm=31); g.ins('add', h, h, v)
        g.ins('ret', a=h)
    fn('i' * 40, 'i', wide); to = fns[-1].name
    def widely(g, to=to):
        vs = [0, 1] + [g.reg('i') for _ in range(38)]
        for k, v in enumerate(vs[2:]): g.ins('mul', v, k, imm=2 * k + 3)
        x = g.reg('i'); g.ins('call', x, sym=to, args=vs); g.ins('ret', a=x)
    fn('ii', 'i', widely); fns[-1].needs = fns.pop(-2)
    fn('i', 'i', many)
    big = fns.pop(); fns = fns[part::parts] + [big] * (part == 0)
    fns += [g.needs for g in fns if hasattr(g, 'needs') and g.needs not in fns]
    # the callers: 25 calls each
    calls = []
    for g in fns:
        if g.np > 3: continue  # called by another
        if len(g.cls) > 4300: calls.append((g, (-12345678901,))); continue
        vals = [INTS if c == 'i' else FLOATS for c in g.cls[:g.np]]
        if g.np == 1: calls += [(g, (x,)) for x in vals[0]]
        elif g.np == 2: calls += [(g, (x, y)) for x in vals[0] for y in vals[1]]
        else: calls += [(g, (x, y, z)) for x in vals[0][::2] for y in vals[1][1::2] for z in vals[2][::3]]
    callers = []
    for k in range(0, len(calls), 25):
        m = Fn(random.Random(0), f'f_c{k}', []); m.cls, m.params, m.np, m.words = [], [], 0, 0
        m.enter(m.block()); nl = m.reg('i'); m.ins('addr', nl, sym='d.0')
        for g, args in calls[k:k + 25]:
            rs = []
            for c, v in zip(g.cls, args): rs.append(m.reg(c)); m.ins('const' if c == 'i' else 'fconst', rs[-1], imm=v if c == 'i' else fbits(v))
            d = m.reg('i'); m.ins('call', d, sym=g.name, args=rs); m.ins('call', sym='rt_out_int', args=[d]); m.ins('call', sym='rt_out_str', args=[nl])
        m.ins('ret'); callers.append(m)
    main = Fn(random.Random(0), 'f_main', []); main.cls, main.params, main.np, main.words = [], [], 0, 0
    main.enter(main.block())
    for m in callers: main.ins('call', sym=m.name)
    main.ins('ret')
    return text(fns + callers + [main], 1, target), calls


def numbers(target='darwin/arm64'):
    """All numbers in an instruction at which a generator could choose another form, for check.py: an instruction with the number, whose
    result is stored. ARM64 holds 12 bits (or 12 bits times 4096) and constants in pieces of 16; x86-64 holds 8 and 32 bits. Gives (name, module).
    The divisors matter for x86-64, which multiplies instead."""
    r = random.Random(5)
    near = [s * 2**k + d for k in range(63) for s in (1, -1) for d in (-2, -1, 0, 1, 2)] + [2**63 - 1, 2**63 - 2, -2**63, -2**63 + 1]
    halves = [sum(h << 16 * k for k, h in enumerate(q)) for q in ((a, b, c, d) for a in H for b in H for c in H for d in H)]
    more = near + [h - 2**64 if h >= 2**63 else h for h in halves] + [r.randint(-2**63, 2**63 - 1) for _ in range(300)]
    small = list(range(-4100, 4101)); bytes_ = list(range(-260, 261))
    todo = [(o, small + more) for o in ('add', 'sub', 'addv', 'subv')] + [(('set', c), small + more) for c in ('lt', 'ult')] \
        + [(('set', c), bytes_ + more) for c in ('eq', 'ne', 'le', 'gt', 'ge', 'uge')] + [(('br', c), bytes_ + more) for c in CONDS] + [('bound', small + more)] \
        + [(o, bytes_ + more) for o in ('mul', 'mulv', 'and', 'or', 'xor')] + [('sdiv', small + more)] + [(o, range(64)) for o in ('shl', 'shr', 'sar')] \
        + [('const', list(range(-66000, 66001)) + more), ('fconst', more)] \
        + [((o, 1), range(-300, 4400)) for o in ('load', 'store')] + [((o, 8), list(range(-300, 300)) + [8 * k for k in range(-40, 4400)] + [2**k for k in range(16, 24)]) for o in ('load', 'store', 'fload', 'fstore')]
    fns = []
    for what, vs in todo:
        op, x = what if isinstance(what, tuple) else (what, None); vs = list(dict.fromkeys(vs)); n = 25 if op == 'br' else 50
        for k in range(0, len(vs), n):
            g = Fn(r, f'f_n{len(fns)}', []); g.cls, g.params, g.np, g.words = list('iif'), [0, 1, 2], 3, 0
            g.enter(g.block())
            for j, v in enumerate(vs[k:k + n]):
                d = g.reg('f' if op in ('fconst', 'fload') else 'i')
                if op == 'br': t, e = g.block(), g.block(); g.ins('br', a=0, imm=v, cond=x, t=t, e=e); g.enter(t); g.ins('const', d, imm=1); g.ins('store', a=1, c=d, size=8); g.ins('jmp', t=e); g.enter(e); continue
                if op == 'bound': g.ins('bound', a=0, imm=v); continue
                if op in ('store', 'fstore'): g.ins('store', a=1, c=2 if op == 'fstore' else 0, imm=v, size=x); continue
                if op in ('load', 'fload'): g.ins('load', d, 1, imm=v, size=x)
                elif op in ('const', 'fconst'): g.ins(op, d, imm=v)
                else: g.ins(op, d, 0, imm=v, cond=x or 'eq')
                g.ins('store', a=1, c=d, imm=8 * j, size=8)
            g.ins('ret', a=0); fns.append(g)
    for k in range(0, len(fns), 200):
        m = Fn(r, 'f_main', []); m.cls, m.params, m.np, m.words = [], [], 0, 0; m.enter(m.block()); m.ins('ret')
        yield f'numbers{k // 200}', text(fns[k:k + 200] + [m], 1, target)

H = (0, 1, 0x8000, 0xffff, 0x1234)


if __name__ == '__main__':
    if '--numbers' in sys.argv:
        for name, m in numbers(): open(f'{sys.argv[1]}/{name}.ir', 'w').write(m)
        sys.exit()
    make = wild if '--wild' in sys.argv else module
    work, seed, n = [a for a in sys.argv[1:] if a != '--wild']
    for k in range(int(seed) * 100000, int(seed) * 100000 + int(n)): open(f'{work}/{k}.ir', 'w').write(make(k, 'darwin/arm64'))
