"""The common limit for the memory (workers.c: count_all; gc.c: within), in all interleavings: several processes take and give back at the same time.

Each has a word that says what it holds. Who is about to take more first says so in its word, then adds up all words, and takes it if that is
within the limit. If not, it takes its word back. Who gives something back does that first, and says it then. What all of them hold together must
never be more than the limit, not even for a moment.

`own`: the server itself may go further than a route (gc.c: fits), so a process can have a limit of its own; then the highest one holds for all.
`wish`: main says more than it is about to take, while it waits for others that were faster (workers.c: ask_others).
Not in here: the text of an error and what takes a change back are let in without a question (gc.c: saying).
"""
from explore import Model, main
from itertools import count

number = count()

def takes(me, n, *sizes, said_first=True, fence=True, gives=(), told_too_early=False, own=None, wish=0):
    """Takes blocks of these sizes, one after the other; `gives`: what it gives back at the end (it had them from the start)."""
    s = [('do', lambda x: x.update(has=sum(gives)))]; limit = own or LIMIT
    if wish: s += [('store', f'held{me}', lambda x: x['has'] + wish), ('fence',)] # it stays until the next line replaces it
    for size in sizes:
        no, end = f'no{next(number)}', f'end{next(number)}'
        if said_first: s += [('store', f'held{me}', lambda x, z=size: x['has'] + z)]
        if fence: s += [('fence',)]
        s += [('rload', f'o{i}', f'held{i}') for i in range(n) if i != me]
        s += [('if', lambda x, z=size: x['has'] + z + sum(x[f'o{i}'] for i in range(n) if i != me) > limit, no),
              ('sys', lambda x, w, z=size: (w.update(all=w['all'] + z), w.update(most=max(w['most'], w['all']), got=w['got'] + 1), x.update(has=x['has'] + z))),
              *([] if said_first else [('store', f'held{me}', lambda x: x['has'])]), ('go', end), ('at', no), ('store', f'held{me}', lambda x: x['has']), ('at', end)]
    for size in gives:
        back = [('sys', lambda x, w, z=size: (w.update(all=w['all'] - z), x.update(has=x['has'] - z))), ('store', f'held{me}', lambda x: x['has'])]
        if told_too_early: back = [('store', f'held{me}', lambda x, z=size: x['has'] - z), back[0]]
        s += back
    return s + [('end',)]

LIMIT = 3
def limit(name, *plans, least=0, own={}, wish={}, **how):
    n = len(plans); had = [sum(p[1]) for p in plans]
    def final(w, _):
        top = max([LIMIT, *own.values()]); assert w['most'] <= top, f"together they held {w['most']}, and the limit is {top}"
        assert w['got'] >= least, 'nobody got anything, and there was room'
        assert sum(w[f'held{i}'] for i in range(n)) == w['all'], 'a word is not what its process holds'
    return Model(name, {f'process {i}': takes(i, n, *p[0], gives=p[1], own=own.get(i), wish=wish.get(i, 0), **how) for i, p in enumerate(plans)}, {f'held{i}': h for i, h in enumerate(had)},
                 (('all', sum(had)), ('most', sum(had)), ('got', 0)), final=final)

if __name__ == '__main__':
    main([limit('two that take, room for one', ((2,), ()), ((2,), ())),
          limit('two that take, room for both', ((1,), ()), ((2,), ()), least=2),
          limit('three that take, room for one', ((2,), ()), ((2,), ()), ((2,), ())),
          limit('three that take, room for two of them', ((1,), ()), ((1,), ()), ((2,), ())),
          limit('two that take twice', ((1, 1), ()), ((1, 1), ())),
          limit('one that takes beside one that gives back', ((2,), ()), ((), (2,))),
          limit('two that take beside one that gives back twice', ((1,), ()), ((1,), ()), ((), (1, 1))),
          limit('the server may go further than two routes', ((2,), ()), ((2,), ()), ((1,), ()), own={0: 4}),
          limit('main says its wish beside two that take', ((2,), ()), ((1,), ()), ((2,), ()), wish={0: 3})],
         [limit('says it only when it has taken it', ((2,), ()), ((2,), ()), said_first=False),
          limit('no fence between its own word and the others', ((2,), ()), ((2,), ()), fence=False),
          limit('says that it has given back before it does', ((2,), ()), ((), (2,)), told_too_early=True)])
