"""The lock-free steps between the keeper and the workers (wt/multicore/design-2.md, rules 1, 11, 12, 16) as models, before the code exists;
explore.py runs all their interleavings.   python3 tests/workers/versions.py
A version is a number from 1 and a block that holds its content (here: the same number). There are fewer blocks than versions, so blocks are
used again as early as the rules allow. `cur` holds number and block in one word."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from explore import Model, main

BLOCKS = 2
block = lambda v: f'block{v % BLOCKS}'
n = [0]
def label(): n[0] += 1; return f'l{n[0]}'

# --- announcing a version, freeing old ones ---

def keeper(versions, readers, fence=True, pins=False, pins_first=False):
    """Publishes the versions 2 .. versions. The block of a version is used again when nobody announces it or an older one."""
    s = []
    for v in range(2, versions + 1):
        wait, go = label(), label()
        old = v - BLOCKS
        s += [('at', wait), *([('fence',)] if fence else [])]
        looks = [('load', f'a{r}', f'A{r}') for r in range(readers)]
        pin = [('load', 'pin', 'pin')] if pins else []
        s += (pin + looks if pins_first else looks + pin) if old > 0 else []
        s += [('if', lambda x, old=old: old > 0 and (any(0 < x[f'a{r}'] <= old for r in range(readers)) or (pins and x['pin'] == old)), wait)]
        s += [('write', block(v), lambda x, v=v: v), ('store', 'cur', lambda x, v=v: v)]
    return s + [('end',)]

def announce(r, fence=True, again=True):
    top = label()
    return [('at', top), ('load', 'v', 'cur'), ('store', f'A{r}', lambda x: x['v']), *([('fence',)] if fence else []),
            *([('load', 'w', 'cur'), ('if', lambda x: x['w'] != x['v'], top)] if again else [])]

look = [('read', 'c', lambda x: block(x['v'])), ('claim', lambda x: x['c'] == x['v'], 'the block still holds the announced version')]
def leave(r): return [('store', f'A{r}', lambda x: 0)]

def reader(r, rounds=1, **how): return (announce(r, **how) + look + leave(r)) * 1 + (announce(r, **how) + look + leave(r) if rounds > 1 else []) + [('end',)]

def early_epoch():
    """The first prototype: the number of the version stands in the block, and is read before anything is announced."""
    top = label()
    return [('at', top), ('load', 'v', 'cur'), ('read', 'e', lambda x: block(x['v'])), ('store', 'A0', lambda x: x['e']), ('fence',), ('load', 'w', 'cur'), ('if', lambda x: x['w'] != x['v'], top), *look, *leave(0), ('end',)]

def waiting(pin_first=True):
    """A route that keeps a row while it waits: it names the row, then gives the version back, and looks at the row again later."""
    pin = [('store', 'pin', lambda x: x['v'])]
    return [*announce(0), *look, *(pin + leave(0) if pin_first else leave(0) + pin), *look, ('store', 'pin', lambda x: 0), ('end',)]

VERSIONS = dict(cur=1, A0=0, A1=0, pin=0, block0=0, block1=1)
def versions(name, k, **r): return Model(name, {'keeper': k, **r}, VERSIONS)

# --- the clock ---

def closer(clocks, readers, fence=True):
    """The keeper: one packet after another, each with the clock that its run has read. Accepted only if no later clock is announced."""
    s = [('do', lambda x: x.update(v=1, floor=0))]
    for p in clocks:
        no = label()
        s += [('store', 'closing', lambda x: x['v'] + 1), *([('fence',)] if fence else []), *[('load', f'a{r}', f'ann{r}') for r in range(readers)],
              ('do', lambda x, p=p: x.update(floor=max([x['floor']] + [x[f'a{r}'] for r in range(readers)]), p=p)), ('if', lambda x: x['p'] < x['floor'], no),
              ('store', lambda x: f"mark{x['v']}", lambda x: x['p']), ('do', lambda x: x.update(v=x['v'] + 1, floor=x['p'])),
              ('sys', lambda x, w: w.update(accepted=w['accepted'] + ((x['v'], x['p']),))), ('store', 'cur', lambda x: x['v']), ('at', no), ('store', 'closing', lambda x: 0)]
    return s + [('end',)]

def teller(r, times, fence=True, wait=True, take_back=False):
    """A run that changes nothing and gives out the clock. mark of a version: the clock of the next one; clocks of later ones are not earlier."""
    s = [('do', lambda x: x.update(ann=0))]
    for t in times:
        closed, use, no = label(), label(), label()
        s += [('load', 'v', 'cur'), ('do', lambda x, t=t: x.update(t=t, ann=max(x['ann'], t))), ('store', f'ann{r}', lambda x: x['ann']), *([('fence',)] if fence else []),
              ('at', closed), ('load', 'c', 'closing'), *([('if', lambda x: x['c'] != 0, closed)] if wait else []), ('load', 'w', 'cur'),
              ('if', lambda x: x['w'] == x['v'] and x['c'] == 0, use), ('load', 'm', lambda x: f"mark{x['v']}"), ('if', lambda x: x['t'] > x['m'], no),
              ('at', use), ('sys', lambda x, w: w.update(told=tuple(sorted(w['told'] + ((x['v'], x['t']),))))), ('at', no)]
        if take_back: s += [('do', lambda x: x.update(ann=0)), ('store', f'ann{r}', lambda x: 0)]
    return s + [('end',)]

def in_order(w, _):
    for v, t in w['told']:
        for u, p in w['accepted']: assert not (u > v and p < t), f'version {v} was told the time {t}, and the later version {u} has the time {p}'
    assert [p for _, p in w['accepted']] == sorted(p for _, p in w['accepted']), 'the changes themselves are not in the order of their clocks'

CLOCK = dict(cur=1, closing=0, ann0=0, ann1=0, mark1=9, mark2=9, mark3=9, mark4=9)  # 9: no later version yet
def clock(name, k, **r): return Model(name, {'keeper': k, **r}, CLOCK, (('accepted', ()), ('told', ())), final=in_order)

if __name__ == '__main__':
    main([versions('versions: one reader, two rounds, 4 versions in 2 blocks', keeper(4, 1), reader=reader(0, 2)),
          versions('versions: two readers, 3 versions in 2 blocks', keeper(3, 2), one=reader(0), two=reader(1)),
          versions('versions: a waiting route keeps a row', keeper(4, 1, pins=True), route=waiting()),
          clock('clock: changes at 0, 0 and 1, one run tells 1 twice', closer([0, 0, 1], 1), run=teller(0, [1, 1])),
          clock('clock: changes at 0 and 1, two runs', closer([0, 1], 2), one=teller(0, [1]), two=teller(1, [2])),
          clock('clock: changes at 1, 0 and 2, one run tells 1 and 2', closer([1, 0, 2], 1), run=teller(0, [1, 2]))],
         [versions('versions: the reader has no fence', keeper(4, 1), reader=reader(0, 2, fence=False)),
          versions('versions: the keeper has no fence', keeper(4, 1, fence=False), reader=reader(0, 2)),
          versions('versions: no second look', keeper(4, 1), reader=reader(0, 1, again=False)),
          versions('versions: the number of the version is read in the block (first prototype)', keeper(4, 1), reader=early_epoch()),
          versions('versions: the version is given back before the row is named', keeper(4, 1, pins=True), route=waiting(pin_first=False)),
          versions('versions: the keeper looks at the kept rows first', keeper(4, 1, pins=True, pins_first=True), route=waiting()),
          clock('clock: no wait while a version is closing (K1)', closer([0, 0, 1], 1), run=teller(0, [1, 1], wait=False)),
          clock('clock: an announcement is taken back (K2)', closer([0, 0, 1], 1), run=teller(0, [1, 1], take_back=True)),
          clock('clock: the run has no fence', closer([0, 0, 1], 1), run=teller(0, [1, 1], fence=False)),
          clock('clock: the keeper has no fence', closer([0, 0, 1], 1, fence=False), run=teller(0, [1, 1]))])
