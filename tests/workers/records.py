"""The lock-free steps of native/rt/versions.c as models, step by step as the code has them; explore.py runs all their interleavings.
   python3 tests/workers/records.py
versions.py has the rules with numbers of versions. Here a version is a record that is found through its address, and records and blocks are
used again as soon as the code would do so. A record: no{r}, part{r} (the block with its content), next{r}. 0 is no address. What is given back is
overwritten at once with JUNK: in the code any other block may be there then."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from explore import Model, main

JUNK = -1
n = [0]
def label(): n[0] += 1; return f'l{n[0]}'

def commits(plan, records, blocks, holders, fence=True, late=False, moves=(), junk=0, backwards=False, begun=False):
    """commit_begin with give_back, then commit_publish, for the versions from 2 on. plan: whether each one changes the block; if not it shares
    it with the one before. moves: the versions after which the committer itself moves `stored` (they have no line in the journal).
    junk: the number that stands in a record that has been given back. backwards: the words of a holder are read in the other order.
    begun: versions 1 and 2 are there already, and the reader has gone from one to the other (reader(begun=True))."""
    R, B = range(1, records + 1), range(1, blocks + 1)
    # rec, blk: which version made it and which one dropped it; None: never used, 0: given back
    have = ((1, 2), (2, 0)) if begun else ((1, 0),)
    s = [('do', lambda x: x.update(r=len(have), b=len(have), s_=0, rec=have + (None,) * (records - len(have)), blk=have + (None,) * (blocks - len(have))))]
    def free(x):
        """What versions that nobody holds and that are on the disk have left."""
        held = [(x[f'f{h}'], max(x[f'l{h}'], x[f'c{h}'])) if x[f'F{h}'] and x[f'L{h}'] else (x[f'c{h}'],) * 2 for h in range(holders) if x[f'C{h}']]
        keep = lambda g: g and (not g[1] or g[1] > x['s'] or any(f < g[1] and g[0] <= l for f, l in held))
        x['rec'] = tuple(g if keep(g) or g is None else 0 for g in x['rec']); x['blk'] = tuple(g if keep(g) or g is None else 0 for g in x['blk'])
    def first(l): return (l.index(None) if None in l else l.index(0)) + 1  # new ones first: what has been given back keeps its JUNK for a while
    stored = [('load', 'S', 'stored'), ('rload', 's', lambda x: f"no{x['S']}"), ('claim', lambda x: x['s'] >= x['s_'], '`stored` never moves back'), ('do', lambda x: x.update(s_=x['s']))]
    for i, changes in enumerate(plan):
        if begun and i == 0: continue
        v = i + 2; again = label()
        s += [('at', again), *([('fence',)] if late and fence else []), *stored, *([('fence',)] if fence and not late else [])]
        for h in range(holders):
            skip = label()
            reads = [('load', f'C{h}', f'coming{h}')] + [('load', f'L{h}', f'last{h}'), ('load', f'F{h}', f'first{h}')] * (h == 0)
            s += [('do', lambda x, h=h: x.update({f'F{h}': 0, f'L{h}': 0})), *(reads[::-1] if backwards else reads), ('if', lambda x, h=h: not x[f'C{h}'], skip), ('rload', f'c{h}', lambda x, h=h: f"no{x[f'C{h}']}"),
                  ('if', lambda x, h=h: not x[f'F{h}'] or not x[f'L{h}'], skip), ('rload', f'f{h}', lambda x, h=h: f"no{x[f'F{h}']}"), ('rload', f'l{h}', lambda x, h=h: f"no{x[f'L{h}']}"), ('at', skip)]
        s += [('do', lambda x: x.update(had=x['rec'])), ('do', free)]
        for r in R:
            skip = label()
            s += [('if', lambda x, r=r: not x['had'][r - 1] or x['rec'][r - 1] != 0, skip), ('store', f'next{r}', lambda x: JUNK), ('store', f'no{r}', lambda x: junk), ('at', skip)]
        s += [('do', lambda x: x.update(had=0)), ('if', lambda x, c=changes: all(x['rec']) or (c and all(x['blk'])), again)]  # (the code would take more memory)
        def take(x, v=v, c=changes):
            x['old'] = x['r']; r = first(x['rec']); rec = list(x['rec']); rec[x['r'] - 1] = (rec[x['r'] - 1][0], v); rec[r - 1] = (v, 0); x['rec'] = tuple(rec); x['r'] = r
            if c: b = first(x['blk']); blk = list(x['blk']); blk[x['b'] - 1] = (blk[x['b'] - 1][0], v); blk[b - 1] = (v, 0); x['blk'] = tuple(blk); x['b'] = b
            for h in range(holders): x[f'C{h}'] = x[f'c{h}'] = x[f'F{h}'] = x[f'L{h}'] = x[f'f{h}'] = x[f'l{h}'] = 0  # not needed any more: fewer states
        s += [('do', take), *([('write', lambda x: f"block{x['b']}", lambda x, v=v: v)] if changes else []),
              ('store', lambda x: f"no{x['r']}", lambda x, v=v: v), ('write', lambda x: f"part{x['r']}", lambda x: x['b']), ('store', lambda x: f"next{x['r']}", lambda x: 0),
              ('store', 'cur', lambda x: x['r']), ('store', lambda x: f"next{x['old']}", lambda x: x['r'])]
        if v in moves: s += synced(None, 1, 'c') + stored
    return s + stored + [('end',)]

def announce(h, place, var, fence=True, again=True):
    top, good = label(), label()
    return [('load', var, place), ('at', top), ('store', f'coming{h}', lambda x: x[var]), *([('fence',)] if fence else []),
            *([('load', 'w', place), ('if', lambda x: x['w'] == x[var], good), ('do', lambda x: x.update({var: x['w']})), ('go', top)] if again else []), ('at', good), ('do', lambda x: x.update(w=0))]

def hold(h, place, var, both=True, early=False, **how):
    """version_hold (both words) and version_forward (only `last`). early: the first form of the code, which wrote into them what it had not looked at again."""
    words = [('store', f'last{h}', lambda x: x[var]), *([('store', f'first{h}', lambda x: x[var])] if both else [])]
    s = announce(h, place, var, **how)
    if early: k = next(i for i, o in enumerate(s) if o[0] == 'store'); return s[:k] + words + s[k:]
    return s + words

def look(var, plan):
    """Reads the version: its number, and the block that belongs to it."""
    made = lambda no: max([1] + [i + 2 for i, c in enumerate(plan) if c and i + 2 <= no])
    return [('rload', 'n', lambda x: f"no{x[var]}"), ('claim', lambda x: x['n'] > 0 and x['n'] < 99, 'the version that is held is still there'), ('read', 'p', lambda x: f"part{x[var]}"), ('read', 'c', lambda x: f"block{x['p']}"),
            ('claim', lambda x: x['c'] == made(x['n']), 'the version that is held is as it was made'), ('do', lambda x: x.update(p=0, c=0))]

def leave(h): return [('store', f'{w}{h}', lambda x: 0) for w in ('first', 'last', 'coming')]

def reader(plan, rounds=1, newest=False, forward=1, begun=False, **how):
    s = []
    for _ in range(rounds):
        if begun: s += [('do', lambda x: x.update(v=1, u0=2, old=2))]
        else: s += hold(0, 'cur' if newest else 'stored', 'v', **how) + look('v', plan) + [('do', lambda x: x.update(old=x['n']))]
        for k in range(int(begun), forward + int(begun)):  # it looks at the new one, and then once more at all that it has been on: loops may still stand there
            u, before = f'u{k}', ['v'] + [f'u{j}' for j in range(k)]
            s += hold(0, 'cur', u, both=False, **how) + look(u, plan) + [('claim', lambda x: x['n'] >= x['old'], 'it never moves back'), ('do', lambda x: x.update(old=x['n']))]
            for b in before: s += look(b, plan)
        s += leave(0) + [('do', lambda x: [x.pop(k, 0) for k in ('v', 'u0', 'u1', 'n', 'old')])]
    return s + [('end',)]

def synced(h, times, x_='', compare=True):
    """versions_synced: moves `stored` to the next version, so many times at most. h: None if it holds nothing."""
    v, m, c = 'v' + x_, 'm' + x_, 'e' + x_; s = []; out = label()
    for _ in range(times):
        s += ([('load', v, 'stored')] if h is None else announce(h, 'stored', v)) + [('load', m, lambda x: f'next{x[v]}'), ('claim', lambda x: x[m] != JUNK, 'the version whose next one is read is still there'), ('if', lambda x: not x[m], out)]
        s += [('cas', c, 'stored', lambda x: x[v], lambda x: x[m])] if compare else [('store', 'stored', lambda x: x[m])]
    return s + [('at', out), *([] if h is None else [('store', f'coming{h}', lambda x: 0)]), ('do', lambda x: x.update({v: 0, m: 0, c: 0}))]

def memory(records, blocks, holders, begun):
    have = 1 + begun; m = dict(cur=have, stored=have); is_ = lambda i: i if i <= have else 0
    for r in range(1, records + 1): m |= {f'no{r}': is_(r), f'part{r}': is_(r), f'next{r}': 2 if begun and r == 1 else 0}
    for b in range(1, blocks + 1): m[f'block{b}'] = is_(b)
    m |= {f'coming{h}': 0 for h in range(holders)} | dict(first0=0, last0=0)
    if begun: m |= dict(first0=1, last0=2, coming0=2)
    return m

def model(name, plan, r=None, records=3, blocks=3, syncs=0, sync={}, **k):
    """The slots of holders: the reader has 0, who syncs 1 and only the word `coming`. Who commits needs none, he has the lock."""
    threads = {'commit': commits(plan, records, blocks, 1 + bool(syncs), **k)}
    if r: threads['reader'] = r
    if syncs: threads['sync'] = synced(**{'h': 1, 'times': syncs, **sync}) + [('end',)]
    return Model(name, threads, memory(records, blocks, 1 + bool(syncs), k.get('begun', False)))

if __name__ == '__main__':
    two, three, five, six, shared = (1, 1), (1, 1, 1), (1,) * 5, (1,) * 6, (1, 0, 1)
    ALL = (2, 3, 4)
    todo = ([model('a reader that moves forward, 4 versions in 3 records', three, reader(three), moves=ALL),
          model('the same, and another number stands in what is given back', three, reader(three), moves=ALL, junk=99),
          model('a reader moves forward for the second time, 6 versions in 5 records', five, reader(five, begun=True), records=5, blocks=5, moves=(3, 4, 5, 6), begun=True),
          model('and for the third time, 7 versions in 6 records', six, reader(six, begun=True, forward=2), records=6, blocks=6, moves=(3, 4, 5, 6, 7), begun=True),
          model('the third version shares the block of the second', shared, reader(shared), records=3, blocks=2, moves=ALL),
          model('a reader that comes twice, 2 records', three, reader(three, 2, forward=0), records=2, blocks=2, moves=ALL),
          model('the same, and another number stands in what is given back', three, reader(three, 2, forward=0), records=2, blocks=2, moves=ALL, junk=99),
          model('a reader of the newest version, `stored` stays behind', three, reader(three, newest=True), moves=(3,)),
          model('who syncs and who commits both move `stored`', three, syncs=2, moves=(2, 3)),
          model('a reader, one who syncs, one who commits, 3 versions in 2 records', two, reader(two, forward=0), records=2, blocks=2, syncs=1)],
         [model('the reader has no fence', three, reader(three, fence=False), moves=ALL),
          model('the reader does not look again', three, reader(three, again=False), moves=ALL),
          model('a version that nobody has looked at again takes the place of the last one (first form of the code)', five, reader(five, begun=True, early=True), records=5, blocks=5, moves=(3, 4, 5, 6), begun=True),
          model('the words of a holder are read in the other order', six, reader(six, begun=True, forward=2), records=6, blocks=6, moves=(3, 4, 5, 6, 7), begun=True, backwards=True),
          model('the commit has no fence', three, reader(three), moves=ALL, fence=False),
          model('`stored` is read after the fence', two, reader(two, forward=0), records=2, blocks=2, syncs=1, late=True),
          model('who syncs does not hold the version whose next one he reads', three, records=2, blocks=2, syncs=2, sync=dict(h=None), moves=(2, 3)),
          model('`stored` is moved without looking whether somebody else has done so', three, syncs=2, sync=dict(compare=False), moves=(2, 3))])
    if len(sys.argv) > 1: k = int(sys.argv[1]); todo = ([(todo[0] + todo[1])[k]], [])
    main(*todo)
