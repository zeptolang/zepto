"""The clock with one process that changes data (M) and several that only read (step 4 of the design), in all interleavings.

A look at the clock gives a range: now() a second, now_ms() a millisecond. Here a millisecond is one tick and a second two. Whoever was
on version v stands before the change that made v + 1. So nobody on v may tell a range that begins at or after the end of one that this
change, or anything behind it, has told.

`mine`: 0, ABOUT (M is about to look), or the last moment of the shortest range that the running section of M has told. `mark V`: how late
the range of somebody on version V may begin: the smaller one of that moment and of the clock when V + 1 was published; NONE as long as
there is no V + 1. A reader that looks more than once may only tell ranges that have a moment in common: its run stands at that moment. (With the end of the range in place of its last moment it was wrong: the end belongs to the next range.)
"""
from explore import Model, main
from itertools import count

ABOUT, NONE = -1, 99  # time begins at 1, because 0 says that M has told nothing
number = count()
def label(): return f'l{next(number)}'
def look(x, w, wide):
    s = w['now'] // wide * wide
    x.update(s=s, e=s + wide)

def changer(plan, fence=True, each=True, publish_clock=True, publish_told=True, mark_late=False, reset_early=False, last=1):
    """M: one section after another. plan: (ranges that it looks at, does it change something)."""
    s = [('do', lambda x: x.update(v=1))]
    for looks, changes in plan:
        s += [('do', lambda x: x.update(least=NONE, most=-1))]
        for i, wide in enumerate(looks):
            if each or i == 0: s += [('store', 'mine', lambda x: ABOUT), *([('fence',)] if fence else [])]
            s += [('sys', lambda x, w, wide=wide: look(x, w, wide)), ('do', lambda x: x.update(least=min(x['least'], x['e']), most=max(x['most'], x['s']))), ('store', 'mine', lambda x: x['least'] - last)]
        s += [('sys', lambda x, w, c=changes: (x.update(p=w['now']), w.update(m=w['m'] + ((x['v'], c, x['most'], x['least']),))))]
        zero = [('store', 'mine', lambda x: 0)] if looks else []
        mark = [('store', lambda x: f"mark{x['v']}", lambda x: min(x['least'] - last if publish_told else NONE, x['p'] if publish_clock else NONE))]
        cur = [('store', 'cur', lambda x: x['v'] + 1)]
        if changes: s += (zero if reset_early else []) + (cur + mark if mark_late else mark + cur) + [('do', lambda x: x.update(v=x['v'] + 1))]
        if not (changes and reset_early): s += zero
    return s + [('end',)]

def teller(*wides, fence=True, announce=True, mine_first=True, common=True):
    """A reading run: takes a version, announces it, looks at the clock, and may tell it or gives the request to M."""
    no = label()
    words = [('load', 'm', 'mine'), ('load', 'k', lambda x: f"mark{x['v']}")]
    s = [('load', 'v', 'cur'), ('do', lambda x: x.update(least=NONE, most=-1))]
    for i, wide in enumerate(wides):
        s += [*([('fence',)] if announce or i else []), ('sys', lambda x, w, wide=wide: look(x, w, wide)), *([('fence',)] if fence else []), *(words if mine_first else words[::-1]),
              ('do', lambda x: x.update(least=min(x['least'], x['e']), most=max(x['most'], x['s']))),
              ('if', lambda x: x['m'] == ABOUT or 0 < x['m'] < x['s'] or x['k'] < x['s'] or (common and x['least'] <= x['most']), no)]
    return s + [('sys', lambda x, w: w.update(r=tuple(sorted(w['r'] + ((x['v'], x['most'], x['least']),))))), ('at', no), ('end',)]

def ticks(n): return [('sys', lambda x, w: w.update(now=w['now'] + 1))] * n + [('end',)]

def one_order(w, _):
    """Is there one order of all runs that fits the versions, the order of M and the ranges?"""
    m = [('M', v, c, s, e) for v, c, s, e in w['m']]; r = [('R', v, None, s, e) for v, s, e in w['r']]
    runs = m + r; after = {i: set() for i in range(len(runs))}
    for i, a in enumerate(runs):
        for j, b in enumerate(runs):
            if i == j: continue
            if a[0] == b[0] == 'M' and i < j: after[i].add(j)
            if a[0] == 'R' and b[0] == 'M' and b[2] and b[1] >= a[1]: after[i].add(j)   # it has not seen this change
            if a[0] == 'M' and a[2] and b[0] == 'R' and a[1] < b[1]: after[i].add(j)    # it has
            if a[4] <= b[3]: after[i].add(j)                                          # its range ends before the other one begins
    left = set(after)
    while True:
        gone = {i for i in left if not after[i] & left}
        if not gone: break
        left -= gone
    assert not left, 'no order fits: ' + ', '.join(str(runs[i]) for i in sorted(left))

def clock(name, m, n, reads):
    mem = dict(cur=1, mine=0,  # `stored` is not here: a load may give an older value anyway
               **{f'mark{v}': NONE for v in range(1, 5)})
    return Model(name, {'M': m, 'clock': ticks(n), **{f'reader {i}': r for i, r in enumerate(reads)}}, mem, (('now', 1), ('m', ()), ('r', ())), final=one_order)

S, MS = 2, 1
CHANGE = ([MS], True)
if __name__ == '__main__':
    main([clock('one change with a clock, two readers', changer([CHANGE]), 2, [teller(MS), teller(MS)]),
          clock('two changes, one reader', changer([CHANGE, CHANGE]), 3, [teller(MS)]),
          clock('a change without a clock, two readers', changer([([], True)]), 2, [teller(MS), teller(MS)]),
          clock('a change without a clock, then M reads, one reader', changer([([], True), ([MS], False)]), 2, [teller(MS)]),
          clock('a change that looks at a second and then at a millisecond', changer([([S, MS], True)]), 3, [teller(MS)]),
          clock('a change that looks at a second, readers of both', changer([([S], True)]), 3, [teller(MS), teller(S)]),
          clock('M reads the clock, then changes without it', changer([([MS], False), ([], True)]), 2, [teller(MS), teller(S)]),
          clock('M reads the clock, beside a reader that looks twice', changer([([MS], False)]), 3, [teller(MS, MS)]),
          clock('a change with a clock, beside a reader that looks twice', changer([CHANGE]), 3, [teller(S, MS)]),
          clock('two readers that look twice', [('end',)], 3, [teller(MS, MS), teller(MS, S)])],
         [clock('a reader tells two ranges without a common moment, beside M', changer([([MS], False)]), 3, [teller(MS, MS, common=False)]),
          clock('a reader tells two ranges without a common moment, beside a reader', [('end',)], 3, [teller(MS, MS, common=False), teller(MS)]),
          clock('the end of a range in place of its last moment', changer([CHANGE], last=0), 2, [teller(MS)]),
          clock('the reader has no fence', changer([CHANGE]), 2, [teller(MS, fence=False)]),
          clock('M has no fence', changer([CHANGE], fence=False), 2, [teller(MS)]),
          clock('no fence between the version and the clock of a reader', changer([([], True)]), 2, [teller(MS), teller(MS, announce=False)]),
          clock('M says only once that it is about to look', changer([([S, MS], True)], each=False), 3, [teller(MS)]),
          clock('a version does not know when it was published', changer([([], True)], publish_clock=False), 2, [teller(MS), teller(MS)]),
          clock('a version does not know what the change has told', changer([CHANGE], publish_told=False), 2, [teller(MS)]),
          clock('the mark comes after the version', changer([([], True)], mark_late=True), 2, [teller(MS), teller(MS)]),
          clock('M is done before the version is there', changer([CHANGE], reset_early=True), 2, [teller(MS)]),
          clock('the reader looks at the mark first', changer([CHANGE]), 2, [teller(MS, mine_first=False)])])
