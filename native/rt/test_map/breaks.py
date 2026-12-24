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
    ('nans in one place', 'hash_word(nans)', 'hash_word(1)'),
    ('nans are not counted', '    nans++;\n    set_as', '    set_as'),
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
    ('the tag of a new small entry is missing', '        *tags_at(m, i) |= tag_of(c) << 8 * (i & 7);\n', ''),
    ('the tags of 16 entries are looked for in the head', 'return (is_far(m) ? m->far : &m->tags) + (i >> 3);', 'return &m->tags + (i >> 3);'),
    ('only the first of 16 entries with the tag is looked at', 'hit &= ~(TAG_LANE << (i << TAG_SHIFT));', 'break;'),
    ('only the first 8 of 16 entries are searched', 'for (u64 hit = tags_match(m->far, (u8)tag_of(c)); hit;) {', 'for (u64 hit = tags_match(m->far, (u8)tag_of(c)) & ((1ull << (8 << TAG_SHIFT)) - 1); hit;) {'),
    ('a map stays one with its tags behind the entries', '| MAP_LARGE | MAP_ONE | MAP_FAR)) |', '| MAP_LARGE | MAP_ONE)) |'),
    ('the tags behind the entries have no room of their own', ': cap > 8 ? 2 : 0)); }', ': 0)); }'),
    ('the second 8 tags are lost when the map grows', 'set_small(m, es, more, tags0, tags1);', 'set_small(m, es, more, tags0, 0);'),
    ('the second 8 tags are lost in a map with places kept', 'set_small(m, es, n, tags[0], tags[1]);', 'set_small(m, es, n, tags[0], 0);'),
    ('a removed small entry keeps its tag', '*tags_at(m, i) &= ~(0xffull << 8 * (i & 7));', ';'),
    ('only the first small entry with a tag is tried', 'hit; hit &= hit - 1) { // (or', 'hit; hit = 0) { // (or'),
    ('the code of a short text is not compared', 'if (how == SHORT) return CODE(es, i, large) == c;', 'if (how == SHORT) return true;'),
    ('the only entry is found by the length of its text', 'a->len == b->len && short_code(a->p, a->len) == c', 'a->len == b->len'),
    ('the only entry is found after it was removed', '        m->one[0] = m->one[1] = 0, m->count = 0;\n', '        m->count = 0;\n', '    if (!m->count) return 0;\n', '', 'return m->count && same_str(', 'return m->one[0] && same_str('),
    ('the only entry of an empty map is a key of 0', '    if (!m->count) return 0;\n', ''),
    ('the only entry moves without its code', '        if (coded(m)) CODE(to, 0, large) = code_key(m, es[0], m->how);\n', ''),
    ('a removed only entry keeps the map from its values', 'm->one[0] = m->one[1] = 0, m->count = 0;', 'm->one[0] = 0, m->count = 0;'),
    ('a pair is compared by its first word', 'return ((u64 *)a)[0] == ((u64 *)b)[0] && ((u64 *)a)[1] == ((u64 *)b)[1];', 'return ((u64 *)a)[0] == ((u64 *)b)[0];'),
    ('a pair is compared by its second word', 'return ((u64 *)a)[0] == ((u64 *)b)[0] && ((u64 *)a)[1] == ((u64 *)b)[1];', 'return ((u64 *)a)[1] == ((u64 *)b)[1];'),
    ('a pair with a text is one of words', 'return d->n == 2 && how == FIELDS ? PAIR : how;', 'return d->n == 2 ? PAIR : how;'),
    ('any tuple of words is a pair', 'return d->n == 2 && how == FIELDS ? PAIR : how;', 'return how == FIELDS ? PAIR : how;'),
    ('a search ends after 8 slots', 'if (LIKELY(grp_has_empty(grp))) return 0;', 'return 0;'),
    ('only the first of 8 slots with a tag is tried', 'hit -= (low << (1 << GRP_SHIFT)) - low;', '(void)low; break;'),
    ('a removed slot becomes empty', 'm->idx[slot] = 1;', 'm->idx[slot] = 0;'),
    ('the wrong slot is freed', 'if (slot) *slot = g + j;', 'if (slot) *slot = g;'),
    ('a removed entry keeps its slot', 'm->idx[slot] = 1;', ';'),
    ('removed slots are not counted', 'set_room(m, ROOM(m->es)->dead + 1);', 'set_room(m, ROOM(m->es)->dead);'),
    ('any new entry makes a removed slot less', '    return was;\n', '    return true;\n'),
    ('the tag overlaps the number', 'idx[p] = (slot_tag(h) & ~mask) | (u32)i;', 'idx[p] = (slot_tag(h) & ~(mask >> 1)) | (u32)i;'),
    ('the index is never made larger', '    if (end > half) end = half;\n', '', 'end = map_places(m) + half - m->count - dead;', 'end = r->cap;'),
    ('the entries go beyond their room', 'r->end = end < r->cap ? (u32)end : r->cap;', 'r->end = (u32)end;'),
    ('a small map gets a seventeenth entry', '} else if (n < SMALL) {', '} else if (n <= SMALL) {', 'cap * 2 < SMALL ? cap * 2 : SMALL;', 'cap * 2;'),
    ('a reused index keeps old slots', 'if (is_large(m) && idx == m->idx) memset(idx, 0, size * 4);', 'if (is_large(m) && idx == m->idx) ;'),
    ('the hash is not made when the first index is', 'append(m, k, v, c, coded(m) ? code_hash(c) : hash_word(c), true);', 'append(m, k, v, c, 0, true);'),
    ('the tags are not made again', 'for (i64 i = 0; i < m->count; i++) *tags_at(m, i) |=', 'for (i64 i = 0; i < 0; i++) *tags_at(m, i) |='),
    ('a slot in use is taken again', 'if (UNLIKELY(idx[p] >> 31))', 'if (false)'),
    ('no squeezing', 'if (!last && n > 16 && m->count - 1 < n / 2) {', 'if (false) {'),
    ('squeezing too early', 'n > 16 && m->count - 1 < n / 2', 'n > 16 && m->count - 2 < n / 2'),
    ('squeezing one later', 'm->count - 1 < n / 2', 'm->count < n / 2'),
    ('squeezing keeps the entry', '    dead[gone >> 6] |= (u64)1 << (gone & 63), m->count--, m->gone++;', '    m->count--, m->gone++;'),
    ('squeezing moves no codes', '        if (coded(m)) CODE(to, n, large) = CODE(es, i, from);\n', ''),
    ('squeezing changes the map before it has the memory', '    u32 *idx = small ? 0 : new_index(m, size);\n', '', '    dead[gone >> 6] |= (u64)1 << (gone & 63), m->count--, m->gone++;\n', '    dead[gone >> 6] |= (u64)1 << (gone & 63), m->count--, m->gone++;\n    u32 *idx = small ? 0 : new_index(m, size);\n'),
    ('squeezing leaves the old marks', '    if (same) memset(es + (count << pair_of(m)), 0, (n - count) * 8 << pair_of(m)), memset(dead, 0, (n + 63) / 64 * 8);', '    if (same) memset(es + (count << pair_of(m)), 0, (n - count) * 8 << pair_of(m));'),
    ('a large map that is small now is packed with its index', 'return m->count <= SMALL ? 0 : m->gone ?', 'return !is_large(m) ? 0 : m->gone ?'),
    ('the only entry is packed with a block', 'return m->count == 1 ? sizeof(Map) : sizeof(Map) +', 'return sizeof(Map) +', '    if (n == 1) {\n        set_one(r, entry(m, live(m, 0)));\n        return;\n    }\n    i64 bytes', '    i64 bytes'),
    ('removed ones are counted after squeezing', '    m->gone = 0;\n    if (small)', '    if (small)'),
    ('the marks have no room behind the entries', 'ROOM_WORDS + (cap + 63) / 64 :', 'ROOM_WORDS :'),
    ('the marks are lost when the map grows', '        if (m->gone && !idx) memcpy(dead, BITS(m->es), (n + 63) / 64 * 8);\n', ''),
    ('the marks are lost when the map gets an index', '        if (m->gone && idx) for (i64 i = 0; i < n; i++) *dead |= (u64)!(*tags_at(m, i) >> 8 * (i & 7) & 0xff) << i;\n', ''),
    ('the last one removed is marked', 'if (!last) BITS(m->es)[i >> 6] |=', 'BITS(m->es)[i >> 6] |='),
    ('the last one removed is counted', '((u64)!last << 32) - 1', '((u64)1 << 32) - 1'),
    ('growing loses the codes', '        if (coded(m)) memcpy(&CODE(to, n - 1, large), &CODE(es, n - 1, from), n * 8);\n', ''),
    ('update goes over what it adds', 'for (i64 i = live(o, 0); i < n; i = live(o, i + 1)) {', 'for (i64 i = live(o, 0); i < map_places(o) && i < 100000; i = live(o, i + 1)) {'),
    ('a copy shares the index', '    r->idx = rt_alloc(slots_of(m) * 4ull, ATOMIC);\n    memcpy(r->idx, m->idx, slots_of(m) * 4ull);\n', '    r->idx = m->idx;\n'),
    ('a copy shares the entries', '    u64 *es = new_entries(r, n, large);\n    copy_entries(m, es, large, false);\n    if (!large) {\n        r->count = (u32)n;', '    u64 *es = new_entries(r, n, large);\n    if (!large && !is_large(m) && !m->gone && m->rest >> 59 == (u64)n) es = m->es;\n    else copy_entries(m, es, large, false);\n    if (!large) {\n        r->count = (u32)n;'),
    ('a copy of a map with one entry left takes the first place', 'set_one(r, entry(m, live(m, 0)));\n        return r;', 'set_one(r, entry(m, 0));\n        return r;'),
    ('a packed map with one entry left takes the first place', 'set_one(r, entry(m, live(m, 0)));\n        return;', 'set_one(r, entry(m, 0));\n        return;'),
    ('entries with pointers are not scanned', 'map_kkind(m) && (!pair_of(m) || map_vkind(m)));\n    if (coded(m)) b += cap;', 'ATOMIC);\n    if (coded(m)) b += cap;'),
    ('one size for a loop that changes it', 'if (UNLIKELY(m->count != n)) changed();', 'if (UNLIKELY(m->count < n)) changed();'),
    ('a loop goes over removed entries', 'if (UNLIKELY(m->gone)) return map_next_live(m, i);', ''),
    ('keys() has removed entries', 'if (m->gone) EACH(m, i) *to++ = e[i << pair];', 'if (false) ;'),
    ('bool keys list has 8-byte elements', 'if (map_kd(m)->kind == K_BOOL) {', 'if (false) {'),
    ('a key stays in the frame of the caller', '(s + 1) || in_frame(s)) k =', '(s + 1)) k ='),
    ('keys of small maps stay in the frame', 'if (m->how == STR) { // literals', 'if (m->how == STR && is_large(m)) { // literals'),
    ('a piece keeps the whole text', 's->p != (u8 *)(s + 1) || in_frame(s)', 'in_frame(s)'),
    ('a text with its own bytes is copied', 'if (s->p != (u8 *)(s + 1) || in_frame(s)) k =', 'k ='),
    ('a long piece is copied', 's->len <= PLACE_TEXT ? str_new(s->p, s->len) : text_own(s)', 'str_new(s->p, s->len)'),
    ('no memory for the copy of a key: its slot or its tag is there already', COPY, '', '    es[i << pair] = k;\n    if (pair) es[2 * i + 1] = v;\n    m->both++;\n', COPY + '    es[i << pair] = k;\n    if (pair) es[2 * i + 1] = v;\n    m->both++;\n'),
    ('no memory for the copy of a key: it is counted already', COPY, '', '    m->both++;\n}\nNOINLINE void add_growing', '    m->both++;\n' + COPY + '    es[i << pair] = k;\n}\nNOINLINE void add_growing'),
    ('clear leaves the room', 'm->es = 0, m->tags = 0, set_more(m, 0, 0);\n}\n\n// --- going', 'm->es = 0, m->tags = 0;\n}\n\n// --- going'),
    ('clear leaves the tags', 'm->count = m->gone = 0, m->es = 0, m->tags = 0,', 'm->count = m->gone = 0, m->es = 0,'),
    ('clear leaves the entries in the frame', '    if (m->es && in_its_place(m)) leave_entries(m); // (blocks', ' // (blocks'),
    ('entries that move out of the frame stay there', '        copy_entries(from, es, false, true);\n        leave_entries(from);\n', '        copy_entries(from, es, false, true);\n'),
    ('entries stay in the frame when their map moves', '    if (in_its_place(from)) { // entries', '    if (false) { // entries'),
    ('a map that has moved keeps what it had', '    from->both = 0, from->es = 0, from->tags = 0, set_more(from, 0, 0);\n', ''),
    ('a map without values', '        m->more |= MAP_PAIR;\n', ''),
    ('a set filled as a map', 'if (s->rest >> 59) { // a set that was filled by map_set', 'if (false) {'),
    ('a map of an empty set', 'if (m->rest >> 59) { // a set', 'if (false) {'),
    ('difference is intersection', 'return pick(s, o, false); }\nMap *set_symmetric', 'return pick(s, o, true); }\nMap *set_symmetric'),
    ('issubset looks the wrong way', 'return set_issubset(o, s); }', 'return set_issubset(s, o); }'),
    ('spread changes the map before it has the memory', '    u32 *idx = large ? rt_alloc(size * 4, ATOMIC) : 0;\n', '', '    make_large(m, es, idx, size);\n}\n\ni64 eqMap', '    make_large(m, es, rt_alloc(size * 4, ATOMIC), size);\n}\n\ni64 eqMap'),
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
