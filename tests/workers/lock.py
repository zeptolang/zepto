"""The lock at the end of a changing run (wt/multicore/design-2.md, rules 6 and 16) as a model; explore.py runs all interleavings.
  python3 tests/workers/lock.py [--all]     --all: also three workers of which one is killed (long)
The lock is one word: who holds it, or 0. Who finds it taken says that he sleeps, tries once more, and sleeps at his bell. Who opens it wakes
one sleeper. A worker may be killed at any step: with the lock, just before he wakes somebody, or just after he was woken. The supervisor learns
of a death from the system, opens the lock if the dead one had it, takes him off the list of sleepers, rings for everybody, and only then starts
a new worker in his place.
Under the lock: read the newest version, write the next one into a free block, publish it with one store. Left out: spinning before the sleep
(it is the first try, repeated), and more than one commit for each worker."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from explore import Model, main

n = [0]
def label(): n[0] += 1; return 'k' + str(n[0])

def wake(who, one, fence=True):
    """Rings for those of `who` that sleep; one: only for the first."""
    done = label(); s = [('fence',)] if fence else []
    for u in who:
        k = label(); s += [('load', 'z', f'asleep{u}'), ('if', lambda x: not x['z'], k), ('store', f'asleep{u}', lambda x: 0), ('send', f'sup>{u}'), *([('go', done)] if one else []), ('at', k)]
    return s + [('at', done), ('do', lambda x: x.update(z=0))]

def worker(me, number, others, again=True, fence=True, started=False, first_ring=False):
    top, sleep, mine = label(), label(), label()
    grab = ('cas', 'l', 'lock', lambda x: 0, lambda x: number)
    ring = wake(others, True, fence)
    return [*([('recv', f'sup>{me}')] if started else []),
            ('at', top), grab, ('if', lambda x: not x['l'], mine), ('store', f'asleep{me}', lambda x: 1), ('fence',),
            *([grab, ('if', lambda x: x['l'], sleep), ('store', f'asleep{me}', lambda x: 0), ('go', mine)] if again else []),
            ('at', sleep), ('do', lambda x: x.update(l=0)), ('recv', f'sup>{me}'), ('go', top),
            ('at', mine), ('load', 'c', 'cur'), ('read', 'b', lambda x: f"block{x['c'] % 2}"), ('claim', lambda x: x['b'] == x['c'], 'the newest version is whole'),
            ('write', lambda x: f"block{(x['c'] + 1) % 2}", lambda x: x['c'] + 1), ('do', lambda x: x.update(b=0)), ('store', 'cur', lambda x: x['c'] + 1),
            *(ring if first_ring else []), ('swap', 'l', 'lock', lambda x: 0), ('claim', lambda x: x['l'] == number, 'the lock is still mine'), *([] if first_ring else ring), ('do', lambda x: x.update(done=x['c'] + 1, c=0, l=0)), ('end',)]

def supervisor(dead, number, who, new=None, ring='all', start_first=False, clear=True):
    """ring: 'all', 'asleep' (only who says that he sleeps), 'held' (only if the dead one had the lock), 'never'. clear: the dead one no longer
    counts as asleep."""
    free = label(); start = [('send', f'sup>{new}')] if new else []
    bells = wake(who, False) if ring == 'asleep' else [('fence',), *(('send', f'sup>{u}') for u in who)]
    return [('recv', f'{dead}>sup'), *(start if start_first else []), ('cas', 'l', 'lock', lambda x: number, lambda x: 0),
            *([('if', lambda x, k=free: x['l'] != number, free)] if ring == 'held' else []), *([('store', f'asleep{dead}', lambda x: 0)] if clear else []), *(bells if ring != 'never' else []), ('at', free), *([] if start_first else start), ('recv', 'sup>sup'), ('end',)]

def ends(world, xs):
    got = [x['done'] for x in xs if 'done' in x]
    assert len(got) == len(set(got)), f'two commits are the same version: {got}'

def lock(name, threads, mortal=()):
    names = [t for t in threads if t != 'sup']
    return Model(name, threads, dict(lock=0, cur=0, block0=0, block1=0, **{f'asleep{t}': 0 for t in names}), (), mortal, ends, waits=('sup',))

def three(**a): return {'a': worker('a', 1, 'bc', **a), 'b': worker('b', 2, 'ac', **a), 'c': worker('c', 3, 'ab', **a), 'sup': [('recv', 'sup>sup'), ('end',)]}
def dying(sup={}, **a): return {'a': worker('a', 1, 'bc', **a), 'b': worker('b', 2, 'ac', **a), 'c': worker('c', 3, 'ab', **a), 'sup': supervisor('a', 1, 'bc', **sup)}
def pair(**sup): return {'a': worker('a', 1, 'b'), 'b': worker('b', 2, 'a'), 'sup': supervisor('a', 1, 'b', **sup)}
def replaced(**sup):  # d takes the number of a
    return {'a': worker('a', 1, 'bd'), 'b': worker('b', 2, 'ad'), 'd': worker('d', 1, 'ab', started=True), 'sup': supervisor('a', 1, 'b', new='d', **sup)}

if __name__ == '__main__':
    main([lock('lock: three workers', three()),
          lock('lock: one of two is killed at any step', pair(), ('a',)),
          lock('lock: the killed one is replaced by a new one with its number', replaced(), ('a',)),
          *([lock('lock: one of three is killed at any step', dying(), ('a',))] if '--all' in sys.argv else [])],
         [lock('lock: no second try before the sleep', three(again=False)),
          lock('lock: no fence between opening and looking for sleepers', three(fence=False)),
          lock('lock: wakes before it opens', three(first_ring=True)),
          lock('lock: the supervisor opens and wakes nobody', pair(ring='never'), ('a',)),
          lock('lock: the supervisor rings only for those on the list of sleepers', pair(ring='asleep'), ('a',)),
          lock('lock: the dead one stays on the list of sleepers', dying(dict(clear=False)), ('a',)),
          lock('lock: the supervisor wakes only if the dead one had the lock', pair(ring='held'), ('a',)),
          lock('lock: the new worker starts before the lock is opened', replaced(start_first=True), ('a',))])
