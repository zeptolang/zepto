"""Runs every interleaving of a small model of a lock-free step, under the memory rules of C11 and not only one after another.

A thread is a list of steps; `x` below is a dict of its own variables, F a function of it.
  ('store', LOC, F)     release store           ('load', VAR, LOC)    acquire load      ('rload', VAR, LOC)   relaxed load
  ('fence',)            sequentially consistent fence
  ('swap', VAR, LOC, F) x[VAR] = the last value, and stores F(x) at once behind it (an atomic addition or exchange; only for places that
                        nothing else stores to)
  ('cas', VAR, LOC, F, G)  compare and exchange: if the last value is F(x), stores G(x) behind it. Otherwise it is only a load, which may
                        give any older value too, as long as that is not F(x). x[VAR] = the value found
  ('write', LOC, F)     plain memory            ('read', VAR, LOC)    plain memory: a data race is an error
  ('do', F)             changes x               ('sys', F)            F(x, world): a system call; the world is one for all
  ('send', CH)          a byte                  ('recv', CH)          waits for bytes and takes them; x['eof'] if the other side has died.
                                                Who receives a byte knows what its sender knew: the system locks its buffer
  ('take', CH)          like recv, but goes on if there is nothing     ('poll', CH)  waits until recv would go on, and takes nothing
  ('if', F, LABEL)      ('go', LABEL)   ('claim', F, TEXT)   ('at', LABEL)   ('end',)
LOC may be a string or a function of x (a slot of a ring).

The rules (views, as in the operational semantics of release/acquire with SC fences): a place in memory is the list of all values it ever
got. A thread knows for each place how far it has seen; a load may give any value from there on; it learns what the storing thread knew.
A store comes behind what its thread knows of the place, and may be ordered before stores that it does not know. A fence exchanges
knowledge with all earlier fences. A plain read or write must know the latest value, and a plain write also all earlier plain reads.
What this leaves out: loads that see values of stores that come later in their own thread's future (load buffering); no step here uses
relaxed stores.

To save time: steps that nobody else can see (go, if, do, at, claim) run together with the step before them, and so do plain reads and
writes (if two of them could collide, the views show it in either order); values that no thread can see any more are forgotten.

An error is: a claim that does not hold, a data race, or a state in which nobody can go on and somebody is not at its end (a lost wake-up).
"""
import sys

class Bad(Exception): pass

class Model:
    def __init__(self, name, threads, mem, world=(), mortal=(), final=None, waits=()):
        """mem: {place: first value}; plain places too. mortal: threads that may be killed at any step. waits: threads that may wait forever at the end. final(world, vars) after the end; the world has the last values of the places then, too."""
        self.name, self.mortal, self.final, self.waits = name, mortal, final, waits
        self.names = list(threads); self.code = []; self.labels = []
        for t in threads.values():
            self.labels.append({s[1]: i for i, s in enumerate(t) if s[0] == 'at'}); self.code.append(t)
        self.places = list(mem) + [('seen', p, t) for p in mem for t in range(len(self.names))]  # the second kind records plain reads
        self.no = {p: i for i, p in enumerate(self.places)}
        zero = (0,) * len(self.places)
        self.start = (tuple(((mem.get(p) if not isinstance(p, tuple) or p in mem else 0, zero),) for p in self.places),
                      tuple((0, (), zero) for _ in self.names), zero, tuple(world), ())

    def run(self, limit=3_000_000):
        first = self.start
        for t in range(len(self.names)): first = self.quiet(first, t)
        seen = {first: None}; todo = [first]; ends = 0
        while todo:
            s = todo.pop()
            try: nexts = list(self.steps(s))
            except Bad as e: return self.report(seen, s, str(e))
            if not nexts:
                stuck = [self.names[t] for t, (pc, _, _) in enumerate(s[1]) if pc >= 0 and self.code[t][pc][0] != 'end' and self.names[t] not in self.waits]
                if stuck: return self.report(seen, s, 'nobody can go on, waiting: ' + ', '.join(stuck))
                ends += 1
                if self.final:
                    try: self.final({p: l[-1][0] for p, l in zip(self.places, s[0]) if isinstance(p, str)} | dict(s[3]), [dict(v) for _, v, _ in s[1]])
                    except AssertionError as e: return self.report(seen, s, 'at the end: ' + str(e))
            for who, n in nexts:
                n = self.forget(n)
                if n not in seen:
                    seen[n] = (s, who); todo.append(n)
                    if len(seen) > limit: return f'{self.name}: NOT ALL EXPLORED, {limit} states without an error'
        self.states = len(seen)
        return f'{self.name}: ok, {len(seen)} states, {ends} ends'

    def report(self, seen, s, what):
        path = []
        while seen[s]: s, who = seen[s]; path.append(who)
        self.failed = True
        return f'{self.name}: {what}\n    ' + '\n    '.join(path[::-1][-60:])

    SILENT = {'at', 'go', 'if', 'do', 'claim', 'read', 'write'}

    def quiet(self, s, t):
        """Runs the steps of t that nobody else can see."""
        for _ in range(1000):
            pc = s[1][t][0]
            if pc < 0 or self.code[t][pc][0] not in self.SILENT: return s
            (_, s), = self.step(s, t)
        raise Bad(f'{self.names[t]} turns in a circle')

    def forget(self, s):
        mem, threads, fence, world, chans = s
        live = [v for (pc, _, v), code in zip(threads, self.code) if pc >= 0 and code[pc][0] != 'end']  # who has ended reads nothing more
        low = list(map(min, *live, fence)) if live else list(fence)
        if not any(low): return s
        cut = lambda w: tuple(max(a - b, 0) for a, b in zip(w, low))
        return (tuple(tuple((v, cut(w)) for v, w in l[k:]) for l, k in zip(mem, low)), tuple((a, b, cut(c)) for a, b, c in threads), cut(fence), world, tuple((a, cut(v)) for a, v in chans))

    def steps(self, s):
        for t, (pc, _, _) in enumerate(s[1]):
            if pc < 0: continue
            for who, n in self.step(s, t): yield who, self.quiet(n, t)
            if self.names[t] in self.mortal and self.code[t][pc][0] != 'end':
                yield self.names[t] + ' is killed', (s[0], s[1][:t] + ((-1,) + s[1][t][1:],) + s[1][t + 1:], s[2], s[3], s[4])

    def step(self, s, t):
        mem, threads, fence, world, chans = s; pc, vs, view = threads[t]; op = self.code[t][pc]; x = dict(vs); k = op[0]
        def out(pc=pc + 1, x=x, view=view, mem=mem, fence=fence, world=world, chans=chans, note=''):
            th = threads[:t] + ((pc, tuple(sorted(x.items())), view),) + threads[t + 1:]
            return f"{self.names[t]}: {' '.join(str(a) for a in op if not callable(a))} {note}", (mem, th, fence, world, chans)
        place = lambda p: self.no[p(x) if callable(p) else p]
        if k in ('at',): yield out()
        elif k == 'go': yield out(self.labels[t][op[1]])
        elif k == 'if': yield out(self.labels[t][op[2]] if op[1](x) else pc + 1)
        elif k == 'do': op[1](x); yield out()
        elif k == 'claim':
            if not op[1](x): raise Bad(f'{self.names[t]}: does not hold: {op[2]}  {x}')
            yield out()
        elif k == 'sys': w = dict(world); op[1](x, w); yield out(world=tuple(sorted(w.items())))
        elif k == 'fence':
            both = tuple(map(max, view, fence)); yield out(view=both, fence=both)
        elif k == 'load':
            p = place(op[2])
            for i in range(view[p], len(mem[p])):
                v, known = mem[p][i]; nv = list(map(max, view, known)); nv[p] = max(nv[p], i)
                yield out(x={**x, op[1]: v}, view=tuple(nv), note=f'= {v}')
        elif k == 'rload':
            p = place(op[2])
            for i in range(view[p], len(mem[p])): yield out(x={**x, op[1]: mem[p][i][0]}, view=view[:p] + (i,) + view[p + 1:], note=f'= {mem[p][i][0]}')
        elif k == 'store':
            p = place(op[1]); v = op[2](x)
            for i in range(view[p] + 1, len(mem[p]) + 1): yield self.put(s, t, p, i, v, x, f'= {v}' + ('' if i == len(mem[p]) else ' (ordered before others)'), op)
        elif k in ('swap', 'cas'):
            p = place(op[2])
            if k == 'cas':
                for i in range(view[p], len(mem[p])):
                    v, known = mem[p][i]
                    if v != op[3](x): nv = list(map(max, view, known)); nv[p] = max(nv[p], i); yield out(x={**x, op[1]: v}, view=tuple(nv), note=f'finds {v}')
                if mem[p][-1][0] != op[3](x): return
            v, known = mem[p][-1]; y = {**x, op[1]: v}; nv = tuple(map(max, view, known)); nv = nv[:p] + (len(mem[p]) - 1,) + nv[p + 1:]
            s2 = (mem, threads[:t] + ((pc, vs, nv),) + threads[t + 1:], fence, world, chans)
            new = op[-1](y); yield self.put(s2, t, p, len(mem[p]), new, y, f'= {v} -> {new}', op)
        elif k == 'read':
            p = place(op[2])
            if view[p] != len(mem[p]) - 1: raise Bad(f'data race: {self.names[t]} reads {self.places[p]} and does not know the last write')
            q = self.no[('seen', self.places[p], t)]
            i = len(mem[q]) - 1  # an earlier read of this thread that nobody else has heard of: this one takes its place
            if i > 0 and view[q] == i and not any(w[q] == i for w in (fence, *(v for u, (_, _, v) in enumerate(threads) if u != t), *(v for _, v in chans), *(w for l in mem for _, w in l if l is not mem[q]))):
                yield out(x={**x, op[1]: mem[p][-1][0]}, mem=mem[:q] + (mem[q][:i] + ((1, view),),) + mem[q + 1:], note=f'= {mem[p][-1][0]}')
            else: yield self.put(s, t, q, len(mem[q]), 1, {**x, op[1]: mem[p][-1][0]}, f'= {mem[p][-1][0]}', op)
        elif k == 'write':
            p = place(op[1]); v = op[2](x)
            if view[p] != len(mem[p]) - 1: raise Bad(f'data race: {self.names[t]} writes {self.places[p]} and does not know the last write')
            for u in range(len(self.names)):
                q = self.no[('seen', self.places[p], u)]
                if view[q] != len(mem[q]) - 1: raise Bad(f'data race: {self.names[t]} writes {self.places[p]}, which {self.names[u]} may still read')
            yield self.put(s, t, p, len(mem[p]), v, x, f'= {v}', op)
        elif k == 'send':
            c = dict(chans); c[op[1]] = tuple(map(max, c.get(op[1], view), view)); yield out(chans=tuple(sorted(c.items())))
        elif k in ('recv', 'take', 'poll'):
            c = dict(chans); other = self.names.index(op[1].split('>')[0]); over = threads[other][0] < 0 or self.code[other][threads[other][0]][0] == 'end'
            if k == 'poll':
                if op[1] in c or over: yield out()
            elif op[1] in c: v = c.pop(op[1]); yield out(x={**x, 'eof': False}, view=tuple(map(max, view, v)), chans=tuple(sorted(c.items())))
            elif over: yield out(x={**x, 'eof': True}, view=tuple(map(max, view, threads[other][2])))  # who has ended has stored everything before
            elif k == 'take': yield out(x={**x, 'eof': False}, note='nothing')
        elif k != 'end': raise SystemExit(f'what is {op}?')

    def put(self, s, t, p, i, v, x, note, op):
        """Thread t stores v into place p as value number i; who knows later values has to count one more."""
        mem, threads, fence, world, chans = s; pc, vs, view = threads[t]
        last = i == len(mem[p])
        move = (lambda w: w) if last else (lambda w: w[:p] + (w[p] + (w[p] >= i),) + w[p + 1:])
        mine = list(move(view)); mine[p] = i; mine = tuple(mine)
        if not last: mem = tuple(tuple((a, move(w)) for a, w in l) for l in mem)
        l = mem[p][:i] + ((v, mine),) + mem[p][i:]
        mem = mem[:p] + (l,) + mem[p + 1:]
        th = tuple((c, y, move(w)) for c, y, w in threads)
        th = th[:t] + ((pc + 1, tuple(sorted(x.items())), mine),) + th[t + 1:]
        return f"{self.names[t]}: {' '.join(str(a) for a in op if not callable(a))} {note}", (mem, th, move(fence), world, tuple((a, move(v)) for a, v in chans))

def main(models, must_fail):
    """All models must be right, and each of the deliberately wrong ones must be caught."""
    bad = 0
    for m in models:
        r = m.run(); print(r, flush=True); bad += getattr(m, 'failed', False) or 'NOT ALL' in r
    for m in must_fail:
        r = m.run(); found = getattr(m, 'failed', False); bad += not found
        print(('caught, as it must be: ' if found else 'NOT CAUGHT: ') + r.split('\n')[0], flush=True)
    print('STEPS OK' if not bad else 'STEPS FAILED'); sys.exit(bad > 0)
