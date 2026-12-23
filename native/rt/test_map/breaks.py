# Breaks map.c in one place at a time; test.c must fail, stop or never end each time.   usage: breaks.py DIR (for the programs)
import subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor
d = sys.argv[1]
src = open('../map.c').read()
BREAKS = [  # what is wrong then, the text, its replacement
    ('0.0 and -0.0 are two keys', 'hash_word(bits_float(v) == 0 ? 0 : v)', 'hash_word(v)'),
    ('a nan is compared by its bits', 'if (d->kind != K_TUPLE) return rt_eq(d, a, b);', 'if (d->kind != K_TUPLE) return a == b || rt_eq(d, a, b);'),
    ('tuples that are one object are equal', 'static bool same_value(Desc *d, u64 a, u64 b) { // rt_eq, quicker for tuples', 'static bool same_value(Desc *d, u64 a, u64 b) {\n    if (a == b) return true;'),
    ('the last bytes of a text are not compared', 'return load8(p + n - 8) == load8(q + n - 8);', 'return true;'),
    ('the middle of a text of 4 to 7 bytes', 'return load4(p) == load4(q) && load4(p + n - 4) == load4(q + n - 4);', 'return load4(p) == load4(q);'),
    ('the bytes of a text of 1 to 3', 'if (p[i] != q[i]) return false;', 'if (i == 0 && p[i] != q[i]) return false;'),
    ('the first word of a tuple is not compared', 'while (n > 0 && a[n - 1]', 'while (n > 1 && a[n - 1]'),
    ('a tuple of a str is compared by words', 'if (how_of(d->args[i]) != WORD) return OTHER;', 'if (how_of(d->args[i]) == OTHER) return OTHER;'),
    ('a removed small entry keeps its tag', 'else m->used &= ~(i64)((u64)0xff << 8 * i);', ''),
    ('a removed slot ends a search', 'if (m->isize) m->idx[slot] = 1;', 'if (m->isize) m->idx[slot] = 0;'),
    ('the last entry found outlives its removal', 'm->count--, m->last = NONE;', 'm->count--;'),
    ('no squeezing', 'm->count < m->n / 2) squeeze(m);', 'false) squeeze(m);'),
    ('squeezing too early', 'if (m->n > 16 && m->count', 'if (m->n > 12 && m->count'),
    ('squeezing one later', 'm->count < m->n / 2) squeeze', 'm->count < m->n / 2 - 1) squeeze'),
    ('removed marks stay after squeezing', 'm->cap = cap, m->dead = 0;', 'm->cap = cap;'),
    ('the marks do not grow', 'if (m->dead) dead = rt_alloc((cap + 63) / 64 * 8, ATOMIC);', 'if (m->dead) dead = rt_alloc((m->cap + 63) / 64 * 8, ATOMIC);'),
    ('the marks are lost when the map grows', 'if (m->dead) memcpy(dead, m->dead, (m->n + 63) / 64 * 8);', ''),
    ('the last one removed is marked', 'if (i == m->n - 1) {\n        m->n--;', 'if (i == m->n - 1) {\n        if (m->dead) m->dead[i >> 6] |= (u64)1 << (i & 63);\n        m->n--;'),
    ('update goes over what it adds', 'for (i64 i = live(o, 0); i < n; i = live(o, i + 1)) {', 'for (i64 i = live(o, 0); i < o->n && i < 100000; i = live(o, i + 1)) {'),
    ('a copy shares the index', 'r->idx = rt_alloc(m->isize * 4, ATOMIC);\n            memcpy(r->idx, m->idx, m->isize * 4);', 'r->idx = m->idx;'),
    ('a copy shares the entries', 'r->es = rt_alloc(m->n * 8 << m->pair, m->kkind && (!m->pair || m->vkind));\n        memcpy(r->es, m->es, m->n * 8 << m->pair);', 'r->es = m->es;'),
    ('entries with pointers are not scanned', '(i64)0', None),
    ('one size for a loop that changes it', 'if (m->count != n) failc(', 'if (m->count < n) failc('),
    ('the index is never made larger', '> m->isize) {\n        reindex(m);', '> m->isize * 4) {\n        reindex(m);'),
    ('the number of an entry is one off', '    m->idx[p] = ((u32)(h >> 32) & ~mask) | (u32)(i + 2);', '    m->idx[p] = ((u32)(h >> 32) & ~mask) | (u32)(i + 3);'),
    ('the tag overlaps the number', 'tag = (u32)(h >> 32) & ~mask;', 'tag = (u32)(h >> 32) & ~(mask >> 1);'),
    ('a new entry has no slot after reindexing', 'reindex(m);\n        if (m->isize) put_slot(m, h, i);\n        else m->used |= (i64)(small_tag(h) << 8 * i);', 'reindex(m);'),
    ('reindexing back to small calls put_slot', 'if (m->isize) put_slot(m, h, i);\n        else m->used |= (i64)(small_tag(h) << 8 * i);', 'put_slot(m, h, i);'),
    ('bool keys list has 8-byte elements', 'if (m->kd->kind == K_BOOL) {', 'if (false) {'),
    ('clear leaves last entry set', 'm->es = 0, m->idx = 0, m->dead = 0, m->last = NONE;', 'm->es = 0, m->idx = 0, m->dead = 0;'),
    ('a reused index keeps old slots', 'memset(idx = m->idx, 0, size * 4);', 'idx = m->idx;'),
    ('a hash without random numbers', 'seed[0] = s[0] ^ 0x9e3779b97f4a7c15ull, seed[1] = s[1] ^ 0xbf58476d1ce4e5b9ull;', 'seed[0] = 0x9e3779b97f4a7c15ull, seed[1] = 0xbf58476d1ce4e5b9ull;'),
    ('a key that a loop of get and set did not find', 'm->last = (u32)i;\n    return i < 0 ? d', 'm->last = 0;\n    return i < 0 ? d'),
    ('set trusts the entry found last', 'if (m->pair && same_key(m, m->last, k, m->how)) {', 'if (m->pair) {'),
    ('one product for an int', 'return mum(mum(x ^ seed[0], seed[1]), seed[1]);', 'return mum(x ^ seed[0], seed[1]);'),
    ('a set makes pairs', 'if (s->cap == 0) s->pair = 0;', 'if (s->cap == 0) s->pair = 1;'),
    ('a map without values', 'if (m->cap == 0) m->pair = 1;', ''),
    ('nans in one place', 'hash_word(++nans)', 'hash_word(1)'),
    ('difference is intersection', 'return pick(s, o, false); }\nMap *set_symmetric', 'return pick(s, o, true); }\nMap *set_symmetric'),
    ('issubset looks the wrong way', 'return set_issubset(o, s); }', 'return set_issubset(s, o); }'),
    ('spread changes the map before it has the memory', '    u32 *idx = size ? rt_alloc(size * 4, ATOMIC) : 0;\n    memcpy(bits, dead, (n + 63) / 64 * 8);\n    for (i64 i = 0, from = 0; i < n; i++)\n        if (!(dead[i >> 6] >> (i & 63) & 1)) memcpy(&es[i << m->pair], entry(m, from++), 8 << m->pair);\n    m->es = es, m->dead = bits, m->n = m->cap = n, m->last = NONE;\n    m->idx = idx, m->isize = size;\n    fill_index(m);\n}\n\n',
     '    memcpy(bits, dead, (n + 63) / 64 * 8);\n    for (i64 i = 0, from = 0; i < n; i++)\n        if (!(dead[i >> 6] >> (i & 63) & 1)) memcpy(&es[i << m->pair], entry(m, from++), 8 << m->pair);\n    m->es = es, m->dead = bits, m->n = m->cap = n, m->last = NONE, m->isize = 0;\n    reindex(m);\n}\n\n'),
]
src_scan = 'i64 cap = m->cap ? m->cap * 2 : 4;\n    u64 *es = rt_alloc(cap * 8 << m->pair, m->kkind && (!m->pair || m->vkind))'
def run(a):
    i, (name, old, new) = a
    if new is None: old, new = src_scan, src_scan.replace('m->kkind && (!m->pair || m->vkind)', 'ATOMIC')
    if src.count(old) != 1: return f'?? {name}: the text is there {src.count(old)} times'
    m, p = f'{d}/m{i}.c', f'{d}/m{i}'
    open(m, 'w').write(src.replace(old, new))
    r = []
    for flags, ops in (('', '60000'), ('', '6000 1 weak'), ('-DPLAIN_ALLOC -fsanitize=address,undefined -fno-sanitize-recover=all', '20000')):
        c = subprocess.run(['sh', 'build.sh', p, 'test.c', m] + flags.split(), capture_output=True, text=True)
        if c.returncode: return f'?? {name}: {c.stderr[:300]}'
        try: q = subprocess.run([p] + ops.split(), capture_output=True, text=True, timeout=60, env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
        except subprocess.TimeoutExpired: r.append('never ends'); continue
        out = (q.stdout + q.stderr).strip().split('\n')
        r.append('-' if q.returncode == 0 else next((l for l in out if 'WRONG' in l or 'ERROR: Addr' in l or 'runtime error' in l), f'exit {q.returncode}')[:110])
    subprocess.run(['sh', 'build.sh', p, 'test.c', m], capture_output=True)
    if len({subprocess.run([p, '0'], capture_output=True, text=True).stdout for _ in range(2)}) == 1: r.append('the same hash in two processes')
    return ('noticed ' if any(x != '-' for x in r) else 'MISSED  ') + name + ': ' + ' | '.join(r)
with ThreadPoolExecutor(5) as ex: res = list(ex.map(run, enumerate(BREAKS)))
print('\n'.join(res))
ok = all(r.startswith('noticed') for r in res)
print(f'{sum(r.startswith("noticed") for r in res)} of {len(res)} noticed:', 'BREAKS OK' if ok else 'BREAKS FAILED')
sys.exit(not ok)
