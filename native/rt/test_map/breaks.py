# Breaks map.c in one place at a time; test.c must fail, stop or never end each time.   usage: breaks.py DIR [part of a name]
# DIR is for the programs. The forms of the test run one after another until one of them notices.
import subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor
d = sys.argv[1]
src = open('../map.c').read()
COPY = '''    if (m->how == STR) { // literals and the texts of str_new and of JSON have their bytes behind the head: nothing to do
        Str *s = (Str *)k;
        if (s->p != (u8 *)(s + 1) || in_frame(s)) k = (u64)own_text(s);
    }
'''
BREAKS = [  # what is wrong then, the text, its replacement, and perhaps another text and its replacement
    ('0.0 and -0.0 are two keys', 'hash_word(bits_float(v) == 0 ? 0 : v)', 'hash_word(v)'),
    ('nans in one place', 'hash_word(++nans)', 'hash_word(1)'),
    ('a nan is compared by its bits', 'if (d->kind != K_TUPLE) return rt_eq(d, a, b);', 'if (d->kind != K_TUPLE) return a == b || rt_eq(d, a, b);'),
    ('tuples that are one object are equal', 'static bool same_value(Desc *d, u64 a, u64 b) { // rt_eq, quicker for tuples', 'static bool same_value(Desc *d, u64 a, u64 b) {\n    if (a == b) return true;'),
    ('a hash without random numbers', 'seed[0] = s[0] ^ 0x9e3779b97f4a7c15ull, seed[1] = s[1] ^ 0xbf58476d1ce4e5b9ull;', 'seed[0] = 0x9e3779b97f4a7c15ull, seed[1] = 0xbf58476d1ce4e5b9ull;'),
    ('one product for an int', 'return mum(mum(x ^ s0, s1), s1);', 'return mum(x ^ s0, s1);'),
    ('the length is not in the code of a short text', '(64 - 8 * n) | (u64)n | 0x80;', '(64 - 8 * n) | 0x80;'),
    ('the bytes behind a text are in its code', 'return w << (64 - 8 * n) |', 'return (n > 3 ? w << 8 : w << (64 - 8 * n)) |'),
    ('a short text at the end of a page, 4 to 7 bytes', 'w = load4(p) | load4(p + n - 4) << 8 * (n - 4);', 'w = load4(p);'),
    ('a short text at the end of a page, 2 and 3 bytes', '(u64)p[n >> 1] << 8 * (n >> 1) |', ''),
    ('a long text can have the code of a short one', 'INLINE u64 long_code(u64 h) { return h | LONG_CODE; }', 'INLINE u64 long_code(u64 h) { return h >> 60 ? h | LONG_CODE : 0x80; }'),
    ('the end of a text is not in its hash', 'mum(load8(p) ^ s1, load8(p + n - 8) ^ s0)', 'mum(load8(p) ^ s1, s0)'),
    ('texts with the same hash are the same', 'if (how == STR) return same_long((Str *)es[i << pair], (Str *)k);', 'if (how == STR) return true;'),
    ('the last bytes of a text are not compared', '| (load8(p + n - 8) ^ load8(q + n - 8))) == 0;', ') == 0;'),
    ('the first bytes of a text are not compared', '((load8(p) ^ load8(q)) | ', '('),
    ('the middle of a long text is not compared', 'if (load8(p + i) != load8(q + i)) return false;', ''),
    ('the length of a text is not compared', '    if (n != b->len) return false;\n    const u8', '    const u8'),
    ('the first field of a tuple is not compared', '    for (i64 i = 0; i < n; i++)\n        if (a[i] != b[i]', '    for (i64 i = 1; i < n; i++)\n        if (a[i] != b[i]'),
    ('the last field of a tuple is not compared', '    for (i64 i = 0; i < n; i++)\n        if (a[i] != b[i]', '    for (i64 i = 0; i < n - 1; i++)\n        if (a[i] != b[i]'),
    ('one text in a tuple is as good as another', '&& same_str((Str *)a[i], (Str *)b[i])', ''),
    ('texts in a tuple are compared by address', ' && !(how >> i & 1 && same_str((Str *)a[i], (Str *)b[i]))', ''),
    ('a tuple is hashed by the address of its texts', 'return how >> i & 1 ? code_str((Str *)p[i]) : p[i];', '(void)how; return p[i];'),
    ('the last of an odd number of fields is not hashed', 'if (i < n) h = mum(part(p, i, how) ^ h, s1);', ';'),
    ('the first of two fields is not hashed', 'h = mum(part(p, i, how) ^ s1, part(p, i + 1, how) ^ h);', 'h = mum(s1, part(p, i + 1, how) ^ h);'),
    ('two fields can be exchanged', 'h = mum(part(p, i, how) ^ s1, part(p, i + 1, how) ^ h);', 'h = mum(part(p, i, how) ^ part(p, i + 1, how) ^ s1, h);'),
    ('a tuple of a str is compared by words', 'how |= (k == K_STR) << i;', ';'),
    ('a tuple of a float is compared by words', 'if (i == 7 || (k != K_STR && !is_word(k))) return OTHER;', 'if (i == 7 || (k != K_STR && k != K_FLOAT && !is_word(k))) return OTHER;'),
    ('8 fields have a bit each', 'if (i == 7 || (k', 'if (i == 8 || (k'),
    ('the tag of a new small entry is missing', '    else m->tags |= tag_of(c) << 8 * i;\n', ''),
    ('a removed small entry keeps its tag', 'm->tags &= ~(0xffull << (8 * i & 63));', ';'),
    ('only the first small entry with a tag is tried', 'hit; hit &= hit - 1) { // (or', 'hit; hit = 0) { // (or'),
    ('the code of a short text is not compared', 'if (how == SHORT) return CODE(es, i) == c;', 'if (how == SHORT) return true;'),
    ('a search ends after 8 slots', 'if (LIKELY(grp_has_empty(grp))) return 0;', 'return 0;'),
    ('only the first of 8 slots with a tag is tried', 'hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));', 'break;'),
    ('a removed slot becomes empty', 'm->idx[slot] = 1;', 'm->idx[slot] = 0;'),
    ('the wrong slot is freed', 'if (slot) *slot = g + j;', 'if (slot) *slot = g;'),
    ('a removed entry keeps its slot', 'm->idx[slot] = 1;', ';'),
    ('slots in use are not counted', '*used += idx[p] == 0;', ''),
    ('the tag overlaps the number', 'idx[p] = (slot_tag(h) & ~mask) | (u32)i;', 'idx[p] = (slot_tag(h) & ~(mask >> 1)) | (u32)i;'),
    ('the index is never made larger', '+ 1) * 2 > m->isize', '+ 1) * 2 > m->isize * 4'),
    ('a small map gets a ninth entry', 'n >= SMALL :', 'n > SMALL :'),
    ('a reused index keeps old slots', 'if (size && size == m->isize) memset(idx, 0, size * 4);', 'if (size && size == m->isize) ;'),
    ('the hash is not made when the first index is', 'append(m, k, v, c, m->how == WORD ? hash_word(c) : code_hash(c));', 'append(m, k, v, c, 0);'),
    ('the tags are not made again', 'EACH(m, i) m->tags |= tag_of(', 'if (false) EACH(m, i) m->tags |= tag_of('),
    ('a slot in use is taken again', 'if (UNLIKELY(idx[p] >> 31))', 'if (false)'),
    ('no squeezing', 'if (m->n > 16 && m->count - 1 < m->n / 2) {', 'if (false) {'),
    ('squeezing too early', 'if (m->n > 16 && m->count', 'if (m->n > 12 && m->count'),
    ('squeezing one later', 'm->count - 1 < m->n / 2', 'm->count < m->n / 2'),
    ('squeezing keeps the entry', '    m->dead[gone >> 6] |= (u64)1 << (gone & 63);\n', ''),
    ('squeezing moves no codes', '        if (coded(m)) CODE(es, n) = CODE(from, i);\n', ''),
    ('squeezing changes the map before it has the memory', '    u32 *idx = index_for(m, size);\n    int pair = m->pair;\n    m->dead[gone >> 6] |= (u64)1 << (gone & 63);\n',
     '    int pair = m->pair;\n    m->dead[gone >> 6] |= (u64)1 << (gone & 63);\n    u32 *idx = index_for(m, size);\n'),
    ('a removal changes the map before it has the memory', '        if (UNLIKELY(!m->dead)) need_dead(m);\n', '',
     '    m->count--, m->n -= last;\n', '    m->count--, m->n -= last;\n    if (!last && !m->dead) need_dead(m);\n', '        m->dead[i >> 6] |= (u64)1 << (i & 63);\n    }\n', '        if (m->dead) m->dead[i >> 6] |= (u64)1 << (i & 63);\n    }\n'),
    ('an emptied map is packed with its index', '    if (r->n == 0) { // no index', '    if (false) { // no index', '    if (m->count == 0) return sizeof(Map);\n', ''),
    ('removed marks stay after squeezing', 'm->cap = (u32)cap, m->dead = 0;\n    use_index', 'm->cap = (u32)cap;\n    use_index'),
    ('the marks do not grow', 'if (m->dead) dead = rt_alloc((cap + 63) / 64 * 8, ATOMIC);', 'if (m->dead) dead = rt_alloc((m->cap + 63) / 64 * 8, ATOMIC);'),
    ('the marks are lost when the map grows', 'if (m->dead) memcpy(dead, m->dead, ((i64)m->n + 63) / 64 * 8);', ''),
    ('the last one removed is marked', '    m->count--, m->n -= last;\n', '    if (last && m->dead) m->dead[i >> 6] |= (u64)1 << (i & 63);\n    m->count--, m->n -= last;\n'),
    ('growing loses the codes', '    if (coded(m)) memcpy(to - n, from - n, n * 8);\n', ''),
    ('update goes over what it adds', 'for (i64 i = live(o, 0); i < n; i = live(o, i + 1)) {', 'for (i64 i = live(o, 0); i < o->n && i < 100000; i = live(o, i + 1)) {'),
    ('a copy shares the index', 'r->idx = rt_alloc((u64)m->isize * 4, ATOMIC);\n            memcpy(r->idx, m->idx, (u64)m->isize * 4);', 'r->idx = m->idx;'),
    ('a copy shares the entries', '        copy_entries(m, r->es, m->es, n);\n', '        r->es = m->es;\n'),
    ('a copy without the removed entries has no codes', 'if (coded(m)) CODE(r->es, r->n) = CODE(m->es, i);', ''),
    ('entries with pointers are not scanned', 'rt_alloc(room_bytes(m, cap), m->kkind && (!m->pair || m->vkind));', 'rt_alloc(room_bytes(m, cap), ATOMIC);'),
    ('one size for a loop that changes it', 'if (UNLIKELY(m->count != n)) changed();', 'if (UNLIKELY(m->count < n)) changed();'),
    ('a loop goes over removed entries', 'if (UNLIKELY(m->dead)) return map_next_live(m, i);', ''),
    ('keys() has removed entries', 'if (m->dead) EACH(m, i) *to++ = e[i << pair];', 'if (false) ;'),
    ('bool keys list has 8-byte elements', 'if (m->kd->kind == K_BOOL) {', 'if (false) {'),
    ('a key stays in the frame of the caller', '(s + 1) || in_frame(s)) k =', '(s + 1)) k ='),
    ('keys of small maps stay in the frame', 'if (m->how == STR) { // literals', 'if (m->how == STR && m->isize) { // literals'),
    ('a piece keeps the whole text', 's->p != (u8 *)(s + 1) || in_frame(s)', 'in_frame(s)'),
    ('a text with its own bytes is copied', 'if (s->p != (u8 *)(s + 1) || in_frame(s)) k =', 'k ='),
    ('a long piece is copied', 's->len <= PLACE_TEXT ? str_new(s->p, s->len) : text_own(s)', 'str_new(s->p, s->len)'),
    ('no memory for the copy of a key: its slot or its tag is there already', COPY, '', '    if (coded(m)) CODE(es, i) = c;\n    es[i << m->pair] = k;\n', '    if (coded(m)) CODE(es, i) = c;\n' + COPY + '    es[i << m->pair] = k;\n'),
    ('no memory for the copy of a key: it is counted already', COPY, '', '    m->n++, m->count++;\n}\nNOINLINE void add_growing', '    m->n++, m->count++;\n' + COPY + '    es[i << m->pair] = k;\n}\nNOINLINE void add_growing'),
    ('clear leaves the index', 'm->count = m->n = m->cap = m->isize = 0, m->tags = 0;', 'm->count = m->n = m->cap = 0;'),
    ('clear leaves the tags', 'm->count = m->n = m->cap = m->isize = 0, m->tags = 0;', 'm->count = m->n = m->cap = m->isize = 0;'),
    ('a map without values', '        m->pair = 1;\n', ''),
    ('a set filled as a map', 'if (s->cap) { // a set that was filled by map_set', 'if (false) {'),
    ('a map of an empty set', 'if (m->cap) { // a set', 'if (false) {'),
    ('difference is intersection', 'return pick(s, o, false); }\nMap *set_symmetric', 'return pick(s, o, true); }\nMap *set_symmetric'),
    ('issubset looks the wrong way', 'return set_issubset(o, s); }', 'return set_issubset(s, o); }'),
    ('spread changes the map before it has the memory', 'u32 *idx = size ? rt_alloc(size * 4, ATOMIC) : 0;', '', 'of the packed value\n    use_index(m, idx, size);', 'of the packed value\n    reindex(m);'),
]
FORMS = [('p', '', '60000'), ('p', '', '6000 1 weak'), ('s', '-DPLAIN_ALLOC -fsanitize=address,undefined -fno-sanitize-recover=all', '20000')]

def build(p, m, form, flags):
    return subprocess.run(['sh', 'build.sh', p, 'test.c', m] + flags.split(), capture_output=True, text=True, env=dict(os.environ, OBJS=f'{d}/objs-{form}'))

def run(a):
    i, (name, *texts) = a
    text = src
    for old, new in zip(texts[::2], texts[1::2]):
        if text.count(old) != 1: return f'?? {name}: the text is there {text.count(old)} times'
        text = text.replace(old, new)
    m, built = f'{d}/m{i}.c', set()
    open(m, 'w').write(text)
    for form, flags, ops in FORMS:
        p = f'{d}/m{i}{form}'
        if form not in built:
            c = build(p, m, form, flags)
            if c.returncode: return f'?? {name}: {c.stderr[:300]}'
            built.add(form)
            if form == 'p' and len({subprocess.run([p, '0'], capture_output=True, text=True).stdout for _ in range(2)}) == 1: return f'noticed {name}: the same hash in two processes'
        try: q = subprocess.run([p] + ops.split(), capture_output=True, text=True, timeout=60, env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
        except subprocess.TimeoutExpired: return f'noticed {name}: never ends'
        if q.returncode:
            out = (q.stdout + q.stderr).strip().split('\n')
            return f'noticed {name}: ' + next((l for l in out if 'WRONG' in l or 'ERROR: Addr' in l or 'runtime error' in l), f'exit {q.returncode}')[:110]
    return 'MISSED  ' + name

for form, flags, _ in FORMS[1:]: # the objects, and the map as it is
    c = build(f'{d}/whole', '../map.c', form, flags)
    if c.returncode: sys.exit(c.stderr)
todo = [b for b in BREAKS if len(sys.argv) < 3 or sys.argv[2] in b[0]]
with ThreadPoolExecutor(int(os.environ.get('J', '5'))) as ex: res = list(ex.map(run, enumerate(todo)))
print('\n'.join(res))
ok = all(r.startswith('noticed') for r in res)
print(f'{sum(r.startswith("noticed") for r in res)} of {len(res)} noticed:', 'BREAKS OK' if ok else 'BREAKS FAILED')
sys.exit(not ok)
