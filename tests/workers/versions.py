"""The lock-free steps between who commits (here: the keeper) and who runs (wt/multicore/design-2.md, third edition: rules 1, 4, 11, 12, 14, 15) as models, before the code exists;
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

# --- moving forward: a run goes on in the newest version if nothing that it has seen has changed ---

CHANGES = {4}  # the versions that change the thing the run has looked at; all versions change something in the same block

def committer(versions, blocks=3, stamp_late=False, only_first=False, disk=True, late=False):
    """Takes any free block. The run announces the version it began on (`first`) and the one it is on now (`last`). The block of version b, replaced
    by b + 1, is free if it is not held (b + 1 <= first or b > last: so also blocks that are newer than what a slow run looks at) and `stored`
    has reached b + 1: a run may begin there at any time. `stored` is read before the fence and the announcements after it. The other way round
    (late) this thread may know a `stored` that a beginning run does not see yet, and not know that the run has announced the one before."""
    s = [('do', lambda x: x.update(has=(1,) + (0,) * (blocks - 1)))]  # which version each block holds; 0: none yet
    def free(x, i, v):
        b = x['has'][i]
        return b != v - 1 and (b == 0 or x['d'] >= b + 1 or not disk) and (b == 0 or not x['f'] or b + 1 <= x['f'] or b > (x['f'] if only_first else x['l']))
    for v in range(2, versions + 1):
        wait = label()
        s += [('at', wait), *([('fence',)] if late else []), ('load', 'd', 'stored'), ('do', lambda x: x.update(d=x['d'][0])), *([] if late else [('fence',)]), ('load', 'f', 'first'), ('load', 'l', 'last'), ('do', lambda x, v=v: x.update(i=next((i for i in range(blocks) if free(x, i, v)), -1), f=0, l=0, d=0)),
              ('if', lambda x: x['i'] < 0, wait), ('write', lambda x: f"block{x['i']}", lambda x, v=v: v), ('do', lambda x, v=v: x.update(has=tuple(v if k == x['i'] else b for k, b in enumerate(x['has']))))]
        stamp = [('store', 'stamp', lambda x, v=v: v)] if v in CHANGES else []
        now = [('store', 'cur', lambda x, v=v: (v, x['i']))]
        s += now + stamp if stamp_late else stamp + now
    return s + [('end',)]

def journal(times):
    """An fsync ends so many times; each covers what was published when it began."""
    return [('load', 'c', 'cur'), ('store', 'stored', lambda x: x['c'])] * times + [('end',)]

def moving(again=True):
    """Begins on `stored`, looks at the block, moves to the newest version, looks at the new block and once more at the old one (a loop that is not over)."""
    top, on, no = label(), label(), label()
    look = lambda name: [('read', 'c', lambda x: f"block{x[name][1]}"), ('claim', lambda x: x['c'] == x[name][0], f'the block of the {name} version still holds it')]
    return [('at', top), ('load', 'old', 'stored'), ('store', 'last', lambda x: x['old'][0]), ('store', 'first', lambda x: x['old'][0]), ('fence',), ('load', 'w', 'stored'), ('if', lambda x: x['w'] != x['old'], top), *look('old'),
            ('at', on), ('load', 'new', 'cur'), ('store', 'last', lambda x: x['new'][0]), ('fence',), *([('load', 'w', 'cur'), ('if', lambda x: x['w'] != x['new'], on)] if again else []),
            ('load', 't', 'stamp'), ('if', lambda x: x['t'] > x['old'][0], no), ('claim', lambda x: not any(x['old'][0] < v <= x['new'][0] for v in CHANGES), 'what the run has seen holds in the version it moves to'),
            *look('new'), *look('old'), ('at', no), ('store', 'first', lambda x: 0), ('end',)]

MOVE = dict(cur=(1, 0), stored=(1, 0), first=0, last=0, stamp=0, block0=1, block1=0, block2=0)
def forward(name, k, r, fsyncs): return Model(name, {'keeper': k, 'run': r, 'journal': journal(fsyncs)}, MOVE)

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

# --- stepping back: a version that never reached the disk ---

def losing(plan, lost_last=False, only_last=False):
    """plan: for each version from 2 whether its fsync works. A lost one is named first; then the next version has the content of the last stored one."""
    s = []; v = 1; k = 0
    for good in plan:
        v += 1; s += [('store', 'cur', lambda x, v=v: v)]
        if not good:
            name = [('write', 'lost0' if only_last else f'lost{k}', lambda x, v=v: v), ('store', 'nlost', lambda x, k=k: 1 if only_last else k + 1)]; k += 1; v += 1
            s += [('store', 'cur', lambda x, v=v: v), *([('store', 'stored', lambda x, v=v: v)] + name if lost_last else name + [('store', 'stored', lambda x, v=v: v)])]
        else: s += [('store', 'stored', lambda x, v=v: v)]
    return s + [('end',)]

def answer(q, good):
    """A worker whose change is in version q: it waits for the disk, then says 200 or 500."""
    s = [('at', 'w'), ('load', 's', 'stored'), ('if', lambda x: x['s'] < q, 'w'), ('load', 'n', 'nlost'), ('do', lambda x: x.update(bad=False))]
    for i in range(2): s += [('if', lambda x, i=i: x['n'] <= i, 'say'), ('read', 'l', f'lost{i}'), ('do', lambda x: x.update(bad=x['bad'] or x['l'] == q))]
    return s + [('at', 'say'), ('claim', lambda x: x['bad'] != good, 'the answer says whether the change is on the disk'), ('end',)]

LOST = dict(cur=1, stored=1, nlost=0, lost0=0, lost1=0)
def back(name, k, **r): return Model(name, {'keeper': k, **r}, LOST)

# --- ids by tickets ---

def adder(w, tries=3, fails=False):
    """A worker that adds a row: takes (series, id), hands both over, and does it again if they are refused. fails: it never hands them over."""
    s = [('do', lambda x: x.update(k=0)), ('at', 'again'), ('swap', 't', 'ticket', lambda x: (x['t'][0], x['t'][1] + 1))]
    if fails: return s + [('end',)]
    return s + [('do', lambda x: x.update(k=x['k'] + 1)), ('claim', lambda x: x['k'] <= tries, 'a packet is accepted in the end'), ('write', f'packet{w}', lambda x: (x['t'][0], x['t'][1] + 1)),
                ('store', f'ready{w}', lambda x: x['k']), ('at', 'wait'), ('load', 'r', f'reply{w}'), ('if', lambda x: x['r'][0] < x['k'], 'wait'), ('if', lambda x: not x['r'][1], 'again'), ('end',)]

def giver(workers, goal, patient=False, check=True):
    """The keeper accepts only the id behind the last one. If that one does not come (`late`), or it hangs, it begins a new series."""
    s = [('do', lambda x: x.update(series=0, last=0, **{f'd{w}': 0 for w in range(workers)})), ('at', 'top'), ('do', lambda x: x.update(open=0))]
    for w in range(workers):
        no, ok, gap = f'no{w}', f'ok{w}', f'gap{w}'
        s += [('load', 'k', f'ready{w}'), ('if', lambda x, w=w: x['k'] == x[f'd{w}'], no), ('read', 'p', f'packet{w}'),
              ('if', lambda x: x['p'][0] == x['series'] and (x['p'][1] == x['last'] + 1 or not check), ok), ('if', lambda x: x['p'][0] == x['series'], gap),
              ('do', lambda x, w=w: x.update({f'd{w}': x['k']})), ('store', f'reply{w}', lambda x: (x['k'], False)), ('go', no),
              ('at', ok), ('do', lambda x, w=w: x.update({f'd{w}': x['k'], 'last': x['last'] + 1})), ('sys', lambda x, wo: wo.update(ids=wo['ids'] + (x['p'][1],))), ('store', f'reply{w}', lambda x: (x['k'], True)), ('go', no),
              ('at', gap), ('do', lambda x: x.update(open=1)), ('at', no), ('do', lambda x: x.update(k=0, p=0))]  # what it no longer needs would only make more states
    s += [('if', lambda x: x['last'] == goal, 'over')]
    if not patient: s += [('load', 'l', 'late'), ('do', lambda x: x.update(open=x['open'] and x['l'], l=0)), ('if', lambda x: not x['open'] or x['series'] == 1, 'top'), ('do', lambda x: x.update(series=1)), ('swap', 'o', 'ticket', lambda x: (1, x['last'])), ('do', lambda x: x.update(o=0))]
    return s + [('go', 'top'), ('at', 'over'), ('end',)]

def no_gap(w, _): assert list(w['ids']) == list(range(1, len(w['ids']) + 1)), f"ids {w['ids']}"
def tickets(name, k, **r):
    clock = {'clock': [('store', 'late', lambda x: 1), ('end',)]}
    return Model(name, {'keeper': k, **clock, **r}, dict(ticket=(0, 0), late=0, **{f'{a}{w}': v for w in range(2) for a, v in (('packet', 0), ('ready', 0), ('reply', (0, False)))}), (('ids', ()),), final=no_gap)

if __name__ == '__main__':
    main([versions('versions: one reader, two rounds, 4 versions in 2 blocks', keeper(4, 1), reader=reader(0, 2)),
          versions('versions: two readers, 3 versions in 2 blocks', keeper(3, 2), one=reader(0), two=reader(1)),
          versions('versions: a waiting route keeps a row', keeper(4, 1, pins=True), route=waiting()),
          forward('moving forward: 4 versions in 3 blocks', committer(4), moving(), 1),
          clock('clock: changes at 0, 0 and 1, one run tells 1 twice', closer([0, 0, 1], 1), run=teller(0, [1, 1])),
          clock('clock: changes at 0 and 1, two runs', closer([0, 1], 2), one=teller(0, [1]), two=teller(1, [2])),
          clock('clock: changes at 1, 0 and 2, one run tells 1 and 2', closer([1, 0, 2], 1), run=teller(0, [1, 2])),
          back('stepping back: lost, stored, lost; who waits for version 2', losing([0, 1, 0]), a=answer(2, False), b=answer(4, True)),
          back('stepping back: lost, stored, lost; who waits for version 5', losing([0, 1, 0]), a=answer(5, False), b=answer(4, True)),
          tickets('ids: two workers add a row each', giver(2, 2), a=adder(0), b=adder(1)),
          tickets('ids: a route takes an id and fails', giver(1, 1), a=adder(0), b=adder(1, fails=True))],
         [versions('versions: the reader has no fence', keeper(4, 1), reader=reader(0, 2, fence=False)),
          versions('versions: the keeper has no fence', keeper(4, 1, fence=False), reader=reader(0, 2)),
          versions('versions: no second look', keeper(4, 1), reader=reader(0, 1, again=False)),
          versions('versions: the number of the version is read in the block (first prototype)', keeper(4, 1), reader=early_epoch()),
          versions('versions: the version is given back before the row is named', keeper(4, 1, pins=True), route=waiting(pin_first=False)),
          versions('versions: the keeper looks at the kept rows first', keeper(4, 1, pins=True, pins_first=True), route=waiting()),
          forward('moving forward: the stamp is written after the version', committer(4, stamp_late=True), moving(), 1),
          forward('moving forward: no second look', committer(4), moving(again=False), 1),
          forward('moving forward: only the first version is announced', committer(4, only_first=True), moving(), 1),
          forward('moving forward: `stored` is read after the fence', committer(4, late=True), moving(), 1),
          forward('moving forward: a block is free as soon as it is replaced, before `stored` has reached that', committer(4, disk=False), moving(), 1),
          clock('clock: no wait while a version is closing (K1)', closer([0, 0, 1], 1), run=teller(0, [1, 1], wait=False)),
          clock('clock: an announcement is taken back (K2)', closer([0, 0, 1], 1), run=teller(0, [1, 1], take_back=True)),
          clock('clock: the run has no fence', closer([0, 0, 1], 1), run=teller(0, [1, 1], fence=False)),
          clock('clock: the keeper has no fence', closer([0, 0, 1], 1, fence=False), run=teller(0, [1, 1])),
          back('stepping back: the lost version is named after `stored` has moved', losing([0], lost_last=True), a=answer(2, False)),
          back('stepping back: only the last lost version is remembered (F2)', losing([0, 1, 0], only_last=True), a=answer(2, False)),
          tickets('ids: accepted in the order in which they come', giver(2, 2, check=False), a=adder(0), b=adder(1))])
