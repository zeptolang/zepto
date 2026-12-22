"""The lock-free steps of native/rt/jproc.c as models; explore.py runs all their interleavings.   python3 tests/workers/steps.py
The names are those of jproc.c. A place in the file is one line here, and the ring has 2 places. Not in the models: more lines than given
below, lines longer than one place, ring positions that overflow (the file would have 2^63 bytes)."""
import copy, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from explore import Model, main

RING = 2
slot = lambda name: (lambda x: f'ring{x[name] % RING}')

def ring_bell(asleep, ch, n):
    return [('fence',), ('rload', 'a', asleep), ('if', lambda x: not x['a'], 'rung' + n), ('store', asleep, lambda x: 0), ('send', ch), ('at', 'rung' + n)]

def process(fail_at=None, recheck=True, apart=False):
    """process() of jproc.c. A counter is (file, place). fail_at: the fsync that covers this place of file 1 fails. apart: as it was first, the
    number of the file in a word of its own."""
    def write(x, w): w['file'] = tuple(sorted({**dict(w['file']), (x['file'], x['i']): x['v']}.items()))
    def fsync(x, w):
        x['error'] = 1 if fail_at is not None and x['file'] == 1 and x['put'] > fail_at else 0
        if not x['error']: w['disk'] = tuple(sorted({**dict(w['disk']), **{k: v for k, v in w['file'] if k[0] == x['file']}}.items()))
    look = [('load', 'w', 'put')] + ([('load', 'opened', 'opened'), ('do', lambda x: x.update(w=(x['opened'], x['w'][1])))] if apart else [])
    return [('do', lambda x: x.update(done=0, error=0, file=0)),
            ('at', 'loop'), *look, ('if', lambda x: x['w'][0] == x['file'], 'same'),
            ('do', lambda x: x.update(file=x['w'][0], error=0)), ('read', 'done', 'start'), ('store', 'done', lambda x: (x['file'], x['done'])), ('go', 'tell'),
            ('at', 'same'), ('do', lambda x: x.update(put=x['w'][1])), ('if', lambda x: x['put'] <= x['done'] or x['error'], 'rest'),
            ('load', 'direct', 'direct'), ('do', lambda x: x.update(i=max(x['done'], x['direct']))),
            ('at', 'copy'), ('if', lambda x: x['i'] >= x['put'], 'sync'),
            ('read', 'v', slot('i')), ('sys', write), ('do', lambda x: x.update(i=x['i'] + 1)), ('go', 'copy'),
            ('at', 'sync'), ('sys', fsync), ('if', lambda x: x['error'], 'bad'),
            ('do', lambda x: x.update(done=x['put'])), ('store', 'done', lambda x: (x['file'], x['done'])), ('go', 'tell'),
            ('at', 'bad'), ('store', 'error', lambda x: (x['file'], 1)),
            ('at', 'tell'), *ring_bell('server_asleep', 'process>server', 'p'), ('go', 'loop'),
            ('at', 'rest'), ('store', 'process_asleep', lambda x: 1), ('fence',),
            *([*look, ('if', lambda x: x['w'][0] != x['file'] or (x['w'][1] > x['done'] and not x['error']), 'up')] if recheck else []),
            ('recv', 'server>process'), ('if', lambda x: x['eof'], 'over'),
            ('at', 'up'), ('store', 'process_asleep', lambda x: 0), ('go', 'loop'),
            ('at', 'over'), ('end',)]

n = [0]
def label(): n[0] += 1; return str(n[0])

def publish(): return [('store', 'put', lambda x: (x['opened'], x['at'])), *ring_bell('process_asleep', 'server>process', label())]

def failed_or_done(to):
    """failed() || on_disk() >= x[to]: jumps to `have`. x['e'], x['d']: the error and the place, of this file."""
    def seen(x): x['e'] = x['ew'][0] == x['opened'] and x['ew'][1]; x['d'] = x['dw'][1] if x['dw'][0] == x['opened'] else x['base']
    return lambda have: [('load', 'ew', 'error'), ('load', 'dw', 'done'), ('do', seen), ('if', lambda x: x['e'] or x['d'] >= x[to], have)]

def wait_for(to):
    a, have, dead = label(), label(), label(); look = failed_or_done(to)
    return [('at', a), *look(have), ('store', 'server_asleep', lambda x: 1), ('fence',), *look(have + 'z'), ('recv', 'process>server'),
            ('if', lambda x: x['eof'], dead), ('at', have + 'z'), ('store', 'server_asleep', lambda x: 0), ('go', a),
            ('at', dead), ('go', 'dead'), ('at', have)]

def put_line(v, ring=RING):
    """jproc_put: waits for room in the ring first."""
    k = label()
    return [('do', lambda x: x.update(room=x['at'] + 1 - ring)), ('if', lambda x: x['room'] <= x['base'], k), *publish(), *wait_for('room'),
            ('at', k), ('write', slot('at'), lambda x: v), ('do', lambda x: x.update(at=x['at'] + 1, in_ring=x['at'] + 1))]

def put_direct(v, waits=True):
    """jproc_put where no room can be reserved: the server writes the line itself, once the process is done with all lines in the ring."""
    def write(x, w): w['file'] = tuple(sorted({**dict(w['file']), (x['opened'], x['at']): v}.items())); x.update(at=x['at'] + 1); x['direct'] = x['at']
    k = label(); look = [('load', 'dw', 'done'), ('if', lambda x: (x['dw'][1] if x['dw'][0] == x['opened'] else x['base']) >= x['in_ring'], k), *publish(), *wait_for('in_ring'), ('if', lambda x: x['e'], 'lost')]
    return [*(look if waits else []), ('at', k), ('sys', write), ('store', 'direct', lambda x: x['at'])]

def disk_is(file, lines):
    def look(x, w): x['disk_ok'] = all((w['disk'] and dict(w['disk']).get((file, i))) == v for i, v in enumerate(lines[:x['d']]))
    return [('sys', look), ('claim', lambda x: x['disk_ok'], 'what the process says is on the disk is there')]

def opening(no, start, apart=False):
    return [('do', lambda x: x.update(at=start, base=start, opened=no)), ('write', 'start', lambda x: start), ('store', 'direct', lambda x: start), ('do', lambda x: x.update(in_ring=start, direct=start)),
            *([('store', 'opened', lambda x: no)] if apart else []), *publish()]

def settled():
    """jproc_settle: everything is on the disk, and the process has taken the file."""
    a, b, k = label(), label(), label()
    look = lambda to: [('load', 'dw', 'done'), ('if', lambda x: x['dw'][0] == x['opened'], to)]
    return [*wait_for('at'), ('if', lambda x: x['e'], b), ('at', a), *look(b), ('store', 'server_asleep', lambda x: 1), ('fence',), *look(k), ('recv', 'process>server'), ('if', lambda x: x['eof'], 'dead'),
            ('at', k), ('store', 'server_asleep', lambda x: 0), ('go', a), ('at', b)]

def take_over(lines):
    """The process has died: the server writes ring[done .. at) itself. recv has given it all that the process had stored."""
    def rest(x, w):
        f = dict(w['file']); f.update({(x['opened'], i): lines[i] for i in range(max(x['r2d'], x['direct']), x['at'])}); x['whole'] = [f.get((x['opened'], i)) for i in range(x['at'])] == lines[:x['at']]
    return [('at', 'dead'), ('load', 'dw', 'done'), ('do', lambda x: x.update(r2d=x['dw'][1] if x['dw'][0] == x['opened'] else x['base'])),
            ('do', lambda x: x.update(i=max(x['r2d'], x['direct']))), ('at', 'tk'), ('if', lambda x: x['i'] >= x['at'], 'tkd'), ('read', 'v', slot('i')),
            ('do', lambda x: x.update({f'got{x["i"]}': x['v'], 'i': x['i'] + 1})), ('go', 'tk'), ('at', 'tkd'),
            ('claim', lambda x: all(x[f'got{i}'] == lines[i] for i in range(max(x['r2d'], x['direct']), x['at'])), 'the ring still holds every line that is not confirmed'),
            ('sys', rest), ('claim', lambda x: x['whole'], 'after the server has written the rest, the file is whole'), ('end',)]

MEM = dict(put=(0, 0), opened=0, start=0, direct=0, done=(0, 0), error=(0, 0), server_asleep=0, process_asleep=0, **{f'ring{i}': 0 for i in range(RING)})
WORLD = (('disk', ()), ('file', ()))

def server(lines, turns, ring=RING, direct=(), waits=True):
    s = [*opening(1, 0)]
    i = 0
    for k in turns:  # so many lines, then the end of a turn. direct: the lines that the server writes itself
        for _ in range(k): s += put_direct(lines[i], waits) if i in direct else put_line(lines[i], ring); i += 1
        s += publish()
    return [*s, *wait_for('at'), ('if', lambda x: x['e'], 'lost'), *disk_is(1, lines), ('claim', lambda x: x['d'] == x['at'], 'all lines are confirmed'), ('end',), ('at', 'lost'), ('end',), *take_over(lines)]

def rewritten(settle=True, apart=False):
    """Two lines, the file written anew (it holds both and is shorter: one place), one more line."""
    return [*opening(1, 0, apart), *put_line('a'), *put_line('b'), *publish(), *(settled() if settle else []), ('sys', lambda x, w: w.update(disk=tuple(sorted({**dict(w['disk']), (2, 0): 'new'}.items())))),
            *opening(2, 1, apart), *put_line('c'), *publish(), *wait_for('at'), *disk_is(2, ['new', 'c']), ('claim', lambda x: x['d'] == 2, 'all lines are confirmed'), ('end',), ('at', 'dead'), ('end',)]

def twice():
    """The file is written anew before a line was put into it."""
    return [*opening(1, 0), *settled(), ('sys', lambda x, w: w.update(disk=(((2, 0), 'new'),))), *opening(2, 1), *put_line('c'), *publish(), *wait_for('at'), *disk_is(2, ['new', 'c']), ('end',), ('at', 'dead'), ('end',)]

def after_loss():
    """The fsync of the first line fails; the server opens the file again behind what is there and goes on."""
    return [*opening(1, 0), *put_line('a'), *publish(), *wait_for('at'), ('claim', lambda x: x['e'] == 1, 'the failure is told'),
            ('sys', lambda x, w: w.update(disk=(((2, 0), 'x'),))), *opening(2, 1), *put_line('b'), *publish(), *wait_for('at'), ('claim', lambda x: not x['e'], 'the failure is over'), *disk_is(2, ['x', 'b']), ('end',), ('at', 'dead'), ('end',)]

def loop(sleeps=False):
    """The loop of the server (web.c) sleeps in epoll or kevent and is told that a byte is there. In the same batch a route that has to wait for
    the disk comes first and may take the byte: jproc_news must not sleep then."""
    return [*opening(1, 0), *put_line('a'), *publish(), ('store', 'server_asleep', lambda x: 1), ('fence',), ('load', 'dw', 'done'), ('if', lambda x: x['dw'] == (1, 1), 'awake'), ('poll', 'process>server'),
            *put_line('b'), *publish(), *wait_for('at'), ('recv' if sleeps else 'take', 'process>server'), ('if', lambda x: x['eof'], 'dead'), ('end',),
            ('at', 'awake'), ('end',), *take_over(['a', 'b'])]

L = ['a', 'b', 'c', 'd']
def model(name, srv, proc, mortal=()): return Model(name, {'server': srv, 'process': proc}, MEM, WORLD, mortal)

if __name__ == '__main__':
    main([model('hand-over and bell, 2 turns', server(L[:2], [1, 1]), process()),
          model('the ring is full: 3 lines in 2 places', server(L[:3], [2, 1]), process()),
          model('the file is written anew', rewritten(), process()),
          model('the file is written anew at once', twice(), process()),
          model('an fsync fails, the server goes on', after_loss(), process(fail_at=0)),
          model('the process is killed at any step', server(L[:3], [2, 1]), process(), mortal=('process',)),
          model('the bell in the loop of the server', loop(), process(), mortal=('process',)),
          model('the server writes lines 2 and 3 itself', server(L, [1, 2, 1], direct=(1, 2)), process(), mortal=('process',))],
         [model('without the second look before sleeping', server(L[:2], [1, 1]), process(recheck=False)),
          model('place and number of the file in two words', rewritten(apart=True), process(apart=True)),
          model('the file is written anew while lines are on their way', rewritten(settle=False), process()),
          model('the loop sleeps at the bell that it was told of', loop(sleeps=True), process()),
          model('the server writes a line itself before the one in the ring is in the file', server(L[:2], [2], direct=(1,), waits=False), process()),
          model('a ring that is used again too early', server(L[:3], [3], ring=3), process())])
