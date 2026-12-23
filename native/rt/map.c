// Maps and sets: they keep the order of insertion. A set is a map without values.
//
// The entries are an array in that order: key, value, key, value, ... or only keys in a set. If a key is more than a word
// (a text, a tuple, a float), every entry has a code too, a word made of the key: a text of up to 7 bytes itself, with its
// length, and of all others 56 bits of the hash. The codes stand in front of the entries, from there backwards: es[-1] is
// the code of entry 0. So a text of up to 7 bytes is found, and any key is given a new place, without reading the keys.
//
// Up to 8 entries have no index: a word in the head has a tag of 7 bits for each of them, compared all at once.
// More have an index: an open table of 4-byte slots, at most half full. A slot is 0 (empty), 1 (removed), or has the number
// of an entry and above it bits of the hash. The hash of a key names 8 slots, and nearly every entry is in one of them; else
// it is in the next 8 (quadratic steps). A search compares 8 slots at once (NEON, SSE2): so there is no branch in it that the
// processor cannot guess.
//
// Nothing here may show in what a program does: the order is that of the entries, whatever the hash. Searching changes
// nothing in a map.
#include "desc.h"
#include "escape.h"
#include "strings.h"
#include "sys.h"
#if defined(__aarch64__)
#include <arm_neon.h>
#elif defined(__x86_64__)
#include <emmintrin.h>
#else
#error "map.c knows ARM64 and x86-64"
#endif

Str *showInt(i64 v);

typedef struct Map { // table.c, pack.c and parts.c read it as MapHead (store.h)
    i64 count;       // entries that are not removed; compiled programs read it here
    u32 n, cap;      // entries with the removed ones, and the room for them
    u64 *es;         // the entries; their codes in front of them
    u32 *idx;        // the slots, 0 if there are none
    u64 *dead;       // a bit for every removed entry, or 0 while there are none between the others
    Desc *kd;
    u32 isize;       // slots: 0 without an index, else a power of 2
    u8 how;          // how keys are hashed and compared
    u8 pair;         // 1 if entries have values (decided by the first one)
    u8 kkind, vkind; // SCAN or ATOMIC, for the lists that keys() and values() make
    union {
        u32 used;    // slots that are not empty
        u64 tags;    // without an index: a byte for every entry (tag_of), 0 for a removed one or none
    };
} Map;
// The same head is in store.h (MapHead) and in table.c (Map), and tools/harness/rt.zepto reads count and kd by their places (zx_keys).
_Static_assert(__builtin_offsetof(Map, count) == 0 && __builtin_offsetof(Map, n) == 8 && __builtin_offsetof(Map, es) == 16 && __builtin_offsetof(Map, idx) == 24 && __builtin_offsetof(Map, dead) == 32
               && __builtin_offsetof(Map, kd) == 40 && __builtin_offsetof(Map, isize) == 48 && __builtin_offsetof(Map, how) == 52 && __builtin_offsetof(Map, used) == 56 && sizeof(Map) == 64, "store.h, table.c, zx_keys");

// how a map hashes and compares its keys: an int, bool or enum by its word, a str, a tuple of up to 7 such words and texts
// (FIELDS and a bit for every field that is a text), and all others by their description. SHORT is a str of up to 7 bytes.
enum { WORD, STR, OTHER, SHORT, FIELDS = 0x80 };
enum { SMALL = 8 };    // so many entries have no index
enum { GROUP_SZ = 8 }; // slots read at once
#define INLINE static inline __attribute__((always_inline))
#define NOINLINE static __attribute__((noinline))
#define LIKELY(x) __builtin_expect(!!(x), 1)
#define UNLIKELY(x) __builtin_expect(!!(x), 0)

// --- hashing ---
// The hash multiplies 64 by 64 bits and folds the product (as wyhash, and Go where it has no AES), with two random
// numbers made once per process. Keys often come from requests; who does not know the numbers cannot
// choose keys that all land in one place.

static u64 seed[2]; // map_new is inlined into programs too (release/rt_inline.py): what it calls is not static

__attribute__((noinline)) void make_seed(void) {
    u64 s[2] = {0, 0};
    if (rt_os == 0) sys_call(278, 0, (i64)s, 16, 0, 0, 0, 0); // getrandom
    else sys_call(0, 500, (i64)s, 16, 0, 0, 0, 0);            // getentropy
    seed[0] = s[0] ^ 0x9e3779b97f4a7c15ull, seed[1] = s[1] ^ 0xbf58476d1ce4e5b9ull; // without random numbers: still a good hash
    seed[1] |= 1;
}

INLINE u64 mum(u64 a, u64 b) {
    u128 r = (u128)a * b;
    return (u64)r ^ (u64)(r >> 64);
}

INLINE u64 hash_word(u64 x) {
    u64 s0 = seed[0], s1 = seed[1];
    return mum(mum(x ^ s0, s1), s1); // (once is bad for keys in steps of 2^n)
}

INLINE u64 load8(const u8 *p) {
    u64 w;
    __builtin_memcpy(&w, p, 8);
    return w;
}
INLINE u64 load4(const u8 *p) {
    u32 w;
    __builtin_memcpy(&w, p, 4);
    return w;
}

// The code of a text of up to 7 bytes has them at the top and 0x80 + the length in the lowest byte; that of a longer text or
// a tuple has 56 bits of the hash and 0xff there. So no code is 0, which stands for no entry.
#define LONG_CODE 0xffull
INLINE bool is_long(u64 c) { return (u8)c == LONG_CODE; }
INLINE u64 long_code(u64 h) { return h | LONG_CODE; }

// load_over reads 8 bytes, of which only the first one has to be there. Those behind a text are in the same page, so the
// processor can read them; C cannot (its compiler may give anything for them if it knows the text), hence the instruction;
// volatile, or GCC does it before the tests that allow it.
typedef struct { u8 b[8]; } Eight;
INLINE u64 load_over(const u8 *p) {
    u64 w;
#if defined(__aarch64__)
    __asm__ __volatile__("ldr %0, %1" : "=r"(w) : "Q"(*(const Eight *)p));
#elif defined(__x86_64__)
    __asm__ __volatile__("movq %1, %0" : "=r"(w) : "m"(*(const Eight *)p));
#endif
    return w;
}

INLINE u64 short_code(const u8 *p, i64 n) { // of 0 to 7 bytes
    u64 w;
    if (UNLIKELY(n == 0)) return 0x80; // (an empty text may stand at the end of the memory)
    if (UNLIKELY(((u64)p & 4095) > 4096 - 8)) {
        if (n >= 4) w = load4(p) | load4(p + n - 4) << 8 * (n - 4);
        else w = p[0] | (u64)p[n >> 1] << 8 * (n >> 1) | (u64)p[n - 1] << 8 * (n - 1);
    } else w = load_over(p);
    return w << (64 - 8 * n) | (u64)n | 0x80;
}

NOINLINE u64 hash_far(const u8 *p, i64 len) { // of more than 16 bytes
    i64 n = len;
    u64 s1 = seed[1], h = seed[0];
    for (; n > 16; p += 16, n -= 16) h = mum(load8(p) ^ s1, load8(p + 8) ^ h);
    u64 a = load8(p + n - 16), b = load8(p + n - 8); // the last 16 bytes, some of them again
    return mum(mum(a ^ s1, b ^ h) ^ (u64)len, s1);
}
INLINE u64 hash_long(const u8 *p, i64 n) { // of 8 bytes and more
    if (UNLIKELY(n > 16)) return hash_far(p, n);
    u64 s0 = seed[0], s1 = seed[1];
    return mum(mum(load8(p) ^ s1, load8(p + n - 8) ^ s0) ^ (u64)n, s1);
}

INLINE u64 code_str(Str *s) {
    i64 n = s->len;
    return LIKELY(n < 8) ? short_code(s->p, n) : long_code(hash_long(s->p, n));
}
INLINE u64 long_hash(u64 c) { return c >> 32 | c << 32; } // the byte 0xff is where a slot has the number of the entry
INLINE u64 code_hash(u64 c) { return is_long(c) ? long_hash(c) : hash_word(c); }

// rt_hash is the same for values that are equal by rt_eq.
static u64 nans; // a NaN is never found again, so each gets a place of its own instead of all the same

static u64 hash_value(Desc *d, u64 v) {
    switch (d->kind) {
    case K_FLOAT:
        if (bits_float(v) != bits_float(v)) return hash_word(++nans);
        return hash_word(bits_float(v) == 0 ? 0 : v); // 0.0 and -0.0 are one key
    case K_STR: {
        Str *s = (Str *)v;
        return s->len < 8 ? hash_word(short_code(s->p, s->len)) : hash_long(s->p, s->len);
    }
    case K_TUPLE: {
        u64 h = 0;
        for (i64 i = 0; i < d->n; i++) {
            u64 x = ((u64 *)v)[i];
            i64 k = d->args[i]->kind;
            h = mum(h ^ (k == K_INT ? x : k == K_STR ? code_str((Str *)x) : hash_value(d->args[i], x)) ^ seed[0], seed[1]);
        }
        return mum(h, seed[1]);
    }
    case K_ENUM:
        return hash_word(*enum_block(v)); // the number of the variant
    case K_BIG: { // equal numbers have equal limbs (rt.h)
        Big *b = (Big *)v;
        return b->n ? hash_long((const u8 *)b->d, 8 * b->n) ^ (u64)(b->neg != 0) : hash_word(0);
    }
    case K_OPT: { // in a tuple of a table (index.c looks into the others itself)
        i64 k = d->args[0]->kind;
        return v ? hash_value(d->args[0], k == K_INT || k == K_FLOAT || k == K_BOOL || k == K_OPT ? *(u64 *)v : v) : hash_word(0);
    }
    }
    return hash_word(v); // lists, maps, sets and structs have no hash of their own: the compiler lets nobody look for one
}

u64 rt_hash(Desc *d, u64 v) {
    if (!seed[1]) make_seed();
    return hash_value(d, v);
}

// hash_fields is for a tuple of n fields as FIELDS says: two of them at once.
INLINE u64 part(u64 *p, i64 i, int how) { return how >> i & 1 ? code_str((Str *)p[i]) : p[i]; }
INLINE u64 hash_fields(u64 *p, i64 n, int how) {
    u64 h = seed[0], s1 = seed[1];
    i64 i = 0;
    for (; i + 1 < n; i += 2) h = mum(part(p, i, how) ^ s1, part(p, i + 1, how) ^ h);
    if (i < n) h = mum(part(p, i, how) ^ h, s1);
    return mum(h, s1);
}
NOINLINE u64 hash_tuple(u64 *p, i64 n, int how) { return hash_fields(p, n, how); }

INLINE u64 hash_as(u64 c, int how) { return how == WORD || how == SHORT ? hash_word(c) : long_hash(c); }
INLINE u64 code_other(Map *m, u64 k, int how) { // FIELDS or OTHER
    i64 n = m->kd->n;
    return long_code(how == OTHER ? hash_value(m->kd, k) : n == 2 ? hash_fields((u64 *)k, 2, how) : hash_tuple((u64 *)k, n, how));
}
INLINE u64 code_key(Map *m, u64 k, int how) { // a word is its own code
    return how == WORD ? k : how == STR ? code_str((Str *)k) : code_other(m, k, how);
}

// --- comparing ---

INLINE bool same_long(Str *a, Str *b) { // texts of 8 bytes and more
    if (a == b) return true;
    i64 n = a->len;
    if (n != b->len) return false;
    const u8 *p = a->p, *q = b->p;
    for (i64 i = 0; UNLIKELY(i < n - 16); i += 8)
        if (load8(p + i) != load8(q + i)) return false;
    if (n > 16) p += n - 16, q += n - 16, n = 16;
    return ((load8(p) ^ load8(q)) | (load8(p + n - 8) ^ load8(q + n - 8))) == 0;
}
INLINE bool same_str(Str *a, Str *b) {
    if (a == b) return true;
    if (a->len != b->len) return false;
    return a->len < 8 ? short_code(a->p, a->len) == short_code(b->p, b->len) : same_long(a, b);
}

INLINE bool same_fields(u64 *a, u64 *b, i64 n, int how) { // two tuples as FIELDS says
    for (i64 i = 0; i < n; i++)
        if (a[i] != b[i] && !(how >> i & 1 && same_str((Str *)a[i], (Str *)b[i]))) return false;
    return true;
}
NOINLINE bool same_tuple(u64 *a, u64 *b, i64 n, int how) { return same_fields(a, b, n, how); }

static bool same_value(Desc *d, u64 a, u64 b) { // rt_eq, quicker for tuples
    if (d->kind != K_TUPLE) return rt_eq(d, a, b);
    for (i64 i = 0; i < d->n; i++) {
        u64 x = ((u64 *)a)[i], y = ((u64 *)b)[i];
        i64 k = d->args[i]->kind;
        if (!(k == K_INT ? x == y : k == K_STR ? same_str((Str *)x, (Str *)y) : same_value(d->args[i], x, y))) return false;
    }
    return true;
}

// --- entries ---

INLINE u64 *entry(Map *m, i64 i) { return m->es + (i << m->pair); }
INLINE bool coded(Map *m) { return m->how != WORD; }
#define CODE(es, i) (es)[-1 - (i64)(i)] // (signed: below es, not far above it)

// same_as says whether two keys are the same: how is WORD, FIELDS or OTHER.
INLINE bool same_as(Map *m, u64 a, u64 b, int how) {
    if (how == WORD) return a == b;
    i64 n = m->kd->n;
    if (how == OTHER) return same_value(m->kd, a, b); // a NaN equals nothing, as in Go
    return n == 2 ? same_fields((u64 *)a, (u64 *)b, 2, how) : same_tuple((u64 *)a, (u64 *)b, n, how);
}
// live returns the number of the first entry from i on that is not removed, or n or more at the end.
static inline i64 live(Map *m, i64 i) {
    if (!m->dead) return i;
    while (i < m->n) {
        u64 w = ~m->dead[i >> 6] >> (i & 63);
        if (w) return i + __builtin_ctzll(w);
        i = (i | 63) + 1;
    }
    return i;
}
#define EACH(m, i) for (i64 i = live(m, 0); i < (m)->n; i = live(m, i + 1))

INLINE i64 room_bytes(Map *m, i64 cap) { return (cap * 8 << m->pair) + (coded(m) ? cap * 8 : 0); }
static u64 *new_entries(Map *m, i64 cap) {
    u64 *b = rt_alloc(room_bytes(m, cap), m->kkind && (!m->pair || m->vkind));
    return coded(m) ? b + cap : b;
}
static void copy_entries(Map *m, u64 *to, u64 *from, i64 n) {
    memcpy(to, from, n * 8 << m->pair);
    if (coded(m)) memcpy(to - n, from - n, n * 8);
}

INLINE bool is_word(i64 k) { return k == K_INT || k == K_BOOL || k == K_ENUM; } // (an enum key is one object per variant)

__attribute__((noinline)) int how_of_tuple(Desc *d) { // map_new calls it: not static
    int how = FIELDS;
    for (i64 i = 0; i < d->n; i++) {
        i64 k = d->args[i]->kind;
        if (i == 7 || (k != K_STR && !is_word(k))) return OTHER;
        how |= (k == K_STR) << i;
    }
    return how;
}

INLINE int how_of(Desc *d) {
    i64 k = d->kind;
    return k == K_STR ? STR : is_word(k) ? WORD : k == K_TUPLE ? how_of_tuple(d) : OTHER;
}

Map *map_new(Desc *kd, i64 kkind, i64 vkind) {
    if (UNLIKELY(!seed[1])) make_seed();
    Map *m = rt_alloc(sizeof(Map), SCAN);
    m->kd = kd, m->kkind = (u8)kkind, m->vkind = (u8)vkind;
    m->how = (u8)how_of(kd);
    return m;
}

// --- a few entries ---

// tag_of is 7 bits made of a code (of a word: the word itself), and never 0.
INLINE u64 tag_of(u64 c) { return c * seed[1] >> 57 | 0x80; }
#define BYTES 0x0101010101010101ull

// --- 8 slots at once ---

// A slot in use holds the number of an entry (in the bits of mask) and above it bits of the hash, with bit 31 set.
INLINE u32 slot_tag(u64 h) { return (u32)((h | 1ull << 63) >> 32); } // the bits of mask are to be cleared

#if defined(__aarch64__)
#define GRP_SHIFT 3
#define GRP_LANE_MASK 0xffull
typedef struct { uint32x4_t v0, v1; } Grp;
INLINE Grp grp_load(const u32 *p) { Grp g = {vld1q_u32(p), vld1q_u32(p + 4)}; return g; }
INLINE u64 grp_pack(uint32x4_t m0, uint32x4_t m1) {
    uint16x8_t a = vuzp1q_u16(vreinterpretq_u16_u32(m0), vreinterpretq_u16_u32(m1));
    return vget_lane_u64(vreinterpret_u64_u8(vmovn_u16(a)), 0);
}
INLINE u64 grp_match(Grp g, u32 tag, u32 isize) {
    uint32x4_t vt = vdupq_n_u32(tag), vs = vdupq_n_u32(isize);
    return grp_pack(vcltq_u32(veorq_u32(g.v0, vt), vs), vcltq_u32(veorq_u32(g.v1, vt), vs));
}
INLINE bool grp_has_empty(Grp g) { return vminvq_u32(vminq_u32(g.v0, g.v1)) == 0; }
INLINE u64 grp_avail(Grp g) {
    int32x4_t z = vdupq_n_s32(0);
    return grp_pack(vcgeq_s32(vreinterpretq_s32_u32(g.v0), z), vcgeq_s32(vreinterpretq_s32_u32(g.v1), z));
}
#elif defined(__x86_64__)
#define GRP_SHIFT 0
#define GRP_LANE_MASK 1ull
typedef struct { __m128i v0, v1; } Grp;
INLINE Grp grp_load(const u32 *p) {
    Grp g = {_mm_loadu_si128((const __m128i *)p), _mm_loadu_si128((const __m128i *)(p + 4))};
    return g;
}
INLINE u64 grp_match(Grp g, u32 tag, u32 isize) {
    __m128i vt = _mm_set1_epi32((int)tag), vm = _mm_set1_epi32((int)~(isize - 1)), z = _mm_setzero_si128();
    __m128i c0 = _mm_cmpeq_epi32(_mm_and_si128(_mm_xor_si128(g.v0, vt), vm), z);
    __m128i c1 = _mm_cmpeq_epi32(_mm_and_si128(_mm_xor_si128(g.v1, vt), vm), z);
    return (u64)(u32)_mm_movemask_ps(_mm_castsi128_ps(c0)) | ((u64)(u32)_mm_movemask_ps(_mm_castsi128_ps(c1)) << 4);
}
INLINE bool grp_has_empty(Grp g) {
    __m128i z = _mm_setzero_si128();
    return _mm_movemask_epi8(_mm_or_si128(_mm_cmpeq_epi32(g.v0, z), _mm_cmpeq_epi32(g.v1, z))) != 0;
}
INLINE u64 grp_avail(Grp g) {
    return (u64)(u32)(_mm_movemask_ps(_mm_castsi128_ps(g.v0)) ^ 0xf) |
           ((u64)(u32)(_mm_movemask_ps(_mm_castsi128_ps(g.v1)) ^ 0xf) << 4);
}
#endif

// --- finding ---
// All of these return the address of the value of a key (in a set: of the key itself), or 0 if it is not there. They change
// nothing in the map.

INLINE u64 *value(Map *m, i64 i, int pair) { return m->es + (i << pair) + pair; }

// same_entry compares k, whose code is c, with entry i, whose tag or slot has the same bits of the hash. They say nearly as much
// as a code that is one, so the code is only read if it is all there is to compare.
INLINE bool same_entry(Map *m, u64 *es, i64 i, int pair, u64 k, u64 c, int how) {
    if (how == SHORT) return CODE(es, i) == c;
    if (how == STR) return same_long((Str *)es[i << pair], (Str *)k);
    return same_as(m, es[i << pair], k, how);
}

// how is SHORT or STR for a text from here on, never STR for a short one.
INLINE u64 *scan(Map *m, u64 k, u64 c, int how, int pair) { // of a map without an index
    u64 *es = m->es, x = m->tags ^ BYTES * tag_of(c); // a byte of 0 where the tag is the same
    for (u64 hit = (x - BYTES) & ~x & BYTES << 7; hit; hit &= hit - 1) { // (or of 1, above such a one)
        i64 i = __builtin_ctzll(hit) >> 3;
        if (LIKELY(same_entry(m, es, i, pair, k, c, how))) return value(m, i, pair);
    }
    return 0;
}

// Of one with an index. If slot is not 0, *slot becomes the number of the slot of the entry found.
INLINE u64 *search_slot(Map *m, u64 k, u64 c, u64 h, int how, int pair, u64 *slot) {
    u32 *idx = m->idx, isize = m->isize, mask = isize - 1, tag = slot_tag(h) & ~mask;
    u64 *es = m->es, gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 x = idx[g + j] ^ tag;
            if (LIKELY(same_entry(m, es, x, pair, k, c, how))) {
                if (slot) *slot = g + j;
                return value(m, x, pair);
            }
            hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
        }
        if (LIKELY(grp_has_empty(grp))) return 0;
    }
}

INLINE u64 *search(Map *m, u64 k, u64 c, u64 h, int how, int pair) { return search_slot(m, k, c, h, how, pair, 0); }

INLINE u64 *find_slot(Map *m, u64 k, u64 c, int how, int pair, u64 *slot) {
    return m->isize ? search_slot(m, k, c, hash_as(c, how), how, pair, slot) : scan(m, k, c, how, pair);
}
INLINE u64 *find_as(Map *m, u64 k, u64 c, int how, int pair) { return find_slot(m, k, c, how, pair, 0); }

NOINLINE u64 *find_far(Map *m, u64 k) { // a text of more than 16 bytes
    u64 c = long_code(hash_far(((Str *)k)->p, ((Str *)k)->len));
    return find_as(m, k, c, STR, m->pair);
}

INLINE u64 *find_str(Map *m, u64 k, int pair) {
    Str *s = (Str *)k;
    i64 n = s->len;
    if (LIKELY(n < 8)) {
        u64 c = short_code(s->p, n);
        return find_as(m, k, c, SHORT, pair);
    }
    if (UNLIKELY(n > 16)) return find_far(m, k);
    u64 c = long_code(hash_long(s->p, n));
    return find_as(m, k, c, STR, pair);
}

// Those that programs and the functions below call: for a map, for a set, and for the other keys of both.
#define FINDER __attribute__((noinline)) u64 *
FINDER map_find_word(Map *m, u64 k) { return find_as(m, k, k, WORD, 1); }
FINDER map_find_str(Map *m, u64 k) { return find_str(m, k, 1); }
FINDER set_find_word(Map *m, u64 k) { return find_as(m, k, k, WORD, 0); }
FINDER set_find_str(Map *m, u64 k) { return find_str(m, k, 0); }
FINDER map_find_other(Map *m, u64 k) {
    int how = m->how;
    u64 c = code_other(m, k, how);
    return find_as(m, k, c, how, m->pair);
}

u64 *map_find(Map *m, u64 k) { // of a map
    u8 how = m->how;
    return LIKELY(how == WORD) ? map_find_word(m, k) : LIKELY(how == STR) ? map_find_str(m, k) : map_find_other(m, k);
}
INLINE u64 *set_find(Map *m, u64 k) {
    u8 how = m->how;
    return LIKELY(how == WORD) ? set_find_word(m, k) : LIKELY(how == STR) ? set_find_str(m, k) : map_find_other(m, k);
}

i64 map_has(Map *m, u64 k) { return (m->pair ? map_find(m, k) : set_find(m, k)) != 0; }

u64 map_getOr(Map *m, u64 k, u64 d) {
    u64 *v = map_find(m, k);
    return v ? *v : d;
}

static Str *key_text(Desc *d, u64 k, bool top) { // as fmt.Sprint of the Go value, strings quoted at the top
    switch (d->kind) {
    case K_STR:
        return top ? quote((Str *)k) : (Str *)k;
    case K_FLOAT:
        return formatFloat(bits_float(k), 'g', -1);
    case K_BOOL:
        return k ? S("true") : S("false");
    case K_ENUM:
        return S("&{0}");
    case K_TUPLE: {
        Buf b = {0};
        buf_c(&b, "{");
        for (i64 i = 0; i < d->n; i++) {
            if (i > 0) buf_c(&b, " ");
            buf_str(&b, key_text(d->args[i], ((u64 *)k)[i], false));
        }
        buf_c(&b, "}");
        return buf_done(&b);
    }
    }
    return showInt((i64)k);
}

_Noreturn void map_at_fail(Map *m, u64 k) {
    failf("key %s is not in the map", key_text(m->kd, k, true));
}

u64 map_at(Map *m, u64 k) {
    u64 *v = map_find(m, k);
    if (UNLIKELY(!v)) map_at_fail(m, k);
    return *v;
}

// --- adding ---

static i64 index_size(i64 n) { // slots for n entries, so that some can come before the next time
    if (n < SMALL) return 0;
    i64 size = 32;
    while (size < n * 2 + n / 4 + 2) size *= 2;
    return size;
}

INLINE void put_slot(u32 *idx, u32 mask, u64 h, i64 i, u32 *used) { // the first one of the hash if it is free, or the first free one
    u64 p = h & mask, gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    if (UNLIKELY(idx[p] >> 31))
        for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
            u64 av = grp_avail(grp_load(idx + g));
            if (LIKELY(av != 0)) {
                p = g + ((u64)__builtin_ctzll(av) >> GRP_SHIFT);
                break;
            }
        }
    *used += idx[p] == 0;
    idx[p] = (slot_tag(h) & ~mask) | (u32)i;
}

// fill_index puts the entries there are into an empty index, or makes the tags of those without one.
static void fill_index(Map *m) {
    u32 *idx = m->idx, mask = m->isize - 1, used = 0;
    u64 *es = m->es;
    u8 how = m->how, pair = m->pair;
    m->tags = 0;
    if (!m->isize) {
        EACH(m, i) m->tags |= tag_of(how == WORD ? es[i << pair] : CODE(es, i)) << 8 * i;
        return;
    }
    if (how == WORD) EACH(m, i) put_slot(idx, mask, hash_word(es[i << pair]), i, &used);
    else EACH(m, i) put_slot(idx, mask, code_hash(CODE(es, i)), i, &used);
    m->used = used;
}

// index_for gives an index of this size, which may be the one there is. This can fail, and the map stays as it was.
static u32 *index_for(Map *m, i64 size) {
    if (size > (i64)1 << 31) failc("out of memory");
    return size == 0 ? 0 : size == m->isize ? m->idx : rt_alloc(size * 4, ATOMIC);
}
// use_index fills it for the entries there are.
static void use_index(Map *m, u32 *idx, i64 size) {
    if (size && size == m->isize) memset(idx, 0, size * 4);
    else if (m->isize) rt_free(m->idx, (u64)m->isize * 4);
    m->idx = idx, m->isize = (u32)size;
    fill_index(m);
}
static void reindex(Map *m) { // with room for at least one more
    i64 size = index_size(m->n);
    use_index(m, index_for(m, size), size);
}

// A map that does not leave its function: its head and its first four entries lie in the frame (compiler/ir/escape.zepto).
typedef struct MapPlace { Map m; u64 words[12]; } MapPlace;
_Static_assert(sizeof(MapPlace) == 20 * 8, "ESC_WORDS of compiler/ir/escape.zepto");
NOINLINE void map_drop_blocks(Map *m) {
    if (m->isize) rt_free(m->idx, m->isize * 4ull);
    if (m->cap > 4) rt_free(coded(m) ? m->es - m->cap : m->es, room_bytes(m, m->cap));
}
// The first four entries lie in the place, and they move away or go: the collector reads the stack, which must keep nothing of them alive.
// (Entries of a block in the heap right behind their head would be cleared too, if in_frame said yes for it: they are copied or given up already.)
static void room_left(Map *m) {
    u64 *w = ((MapPlace *)m)->words;
    if (m->es != (coded(m) ? w + 4 : w) || !in_frame(m)) return;
    for (i64 i = 0, n = room_bytes(m, 4) / 8; i < n; i += 4) w[i] = w[i + 1] = w[i + 2] = w[i + 3] = 0; // (nor more: map_copy makes such blocks)
}
// Gives back what a map in the frame holds (cap is 0 if there is none), and the stack keeps nothing of it alive.
__attribute__((noinline)) void map_drop_full(Map *m) {
    if (UNLIKELY(m->cap > 4)) map_drop_blocks(m);
    if (m->cap == 4 && !(m->kkind & m->vkind & ATOMIC)) room_left(m);
    m->cap = 0, m->es = 0, m->idx = 0, m->dead = 0;
}
void map_drop(Map *m) { // in line in release programs: most small maps stay empty
    if (m->cap) map_drop_full(m);
}
static const u8 HOW[16] = {[K_INT] = WORD + 1, [K_BOOL] = WORD + 1, [K_ENUM] = WORD + 1, [K_STR] = STR + 1}; // 0: how_of says it
__attribute__((noinline)) Map *map_new_rare( // not static: map_new_at is in line in release programs
    MapPlace *to, Desc *kd, i64 kkind, i64 vkind) {
    if (!seed[1]) make_seed();
    Map *m = &to->m;
    memset(m, 0, sizeof *m);
    m->es = to->words, m->kd = kd, m->how = (u8)how_of(kd), m->kkind = (u8)kkind, m->vkind = (u8)vkind;
    return m;
}
Map *map_new_at(MapPlace *to, Desc *kd, i64 kkind, i64 vkind) { // often one for every attempt, and most stay empty: as few stores as can be
    int how = (u64)kd->kind < sizeof HOW ? HOW[kd->kind] : 0;
    if (UNLIKELY(!seed[1] || !how)) return map_new_rare(to, kd, kkind, vkind);
    Map *m = &to->m;
    __builtin_memset(m, 0, 16), m->es = to->words; // count, n, cap; for all of the head it would be a call, and 8 stores make vectors, which
    __builtin_memset(&m->idx, 0, 16), m->kd = kd, m->tags = 0; // release/rt_inline.py leaves out; idx, dead
    typedef u64 __attribute__((may_alias)) Word;
    ((Word *)m)[6] = (u64)(how - 1) << 32 | (u64)kkind << 48 | (u64)vkind << 56; // isize, how, pair, kkind, vkind
    return m;
}
_Static_assert(offsetof(Map, isize) == 48 && offsetof(Map, how) == 52 && offsetof(Map, pair) == 53 && offsetof(Map, kkind) == 54 && offsetof(Map, vkind) == 55, "map_new_at");

static void grow(Map *m) {
    if (m->cap == 0 && m->es) { // only map_new_at makes that (in_frame may say yes for a block of the heap)
        u64 *w = ((MapPlace *)m)->words;
        for (int i = 0; i < 12; i += 4) w[i] = w[i + 1] = w[i + 2] = w[i + 3] = 0;
        m->es = coded(m) ? w + 4 : w, m->cap = 4;
        return;
    }
    i64 cap = m->cap ? (i64)m->cap * 2 : 4;
    u64 *es = new_entries(m, cap), *dead = 0;
    if (m->dead) dead = rt_alloc((cap + 63) / 64 * 8, ATOMIC);
    if (m->n) copy_entries(m, es, m->es, m->n);
    if (m->dead) memcpy(dead, m->dead, ((i64)m->n + 63) / 64 * 8);
    if (m->cap == 4) room_left(m);
    if (m->cap) rt_free(coded(m) ? m->es - m->cap : m->es, room_bytes(m, m->cap));
    m->es = es, m->cap = (u32)cap, m->dead = dead;
}

INLINE bool full(Map *m) { // whether there is no room for one more, or none in the index
    i64 n = m->n;
    return n == m->cap || (m->isize == 0 ? n >= SMALL : ((m->used > n ? m->used : n) + 1) * 2 > m->isize);
}
// A map keeps its keys for long. A short piece of a longer text gets its own bytes: `seen.add(line.split(" ")[0])` would
// keep the whole input alive. So does a text in a frame (escape.h).
NOINLINE Str *own_text(Str *s) { return s->len <= PLACE_TEXT ? str_new(s->p, s->len) : text_own(s); }
INLINE void append(Map *m, u64 k, u64 v, u64 c, u64 h) {
    if (m->how == STR) { // literals and the texts of str_new and of JSON have their bytes behind the head: nothing to do
        Str *s = (Str *)k;
        if (s->p != (u8 *)(s + 1) || in_frame(s)) k = (u64)own_text(s);
    }
    i64 i = m->n;
    u64 *es = m->es;
    if (m->isize) put_slot(m->idx, m->isize - 1, h, i, &m->used);
    else m->tags |= tag_of(c) << 8 * i;
    if (coded(m)) CODE(es, i) = c;
    es[i << m->pair] = k;
    if (m->pair) es[2 * i + 1] = v;
    m->n++, m->count++;
}
NOINLINE void add_growing(Map *m, u64 k, u64 v, u64 c) {
    if (m->n == m->cap) grow(m);
    if (full(m)) reindex(m);
    append(m, k, v, c, m->how == WORD ? hash_word(c) : code_hash(c));
}
// add appends an entry for a key that is not there; c is its code, h its hash if there is an index, and v its value if entries
// have values.
NOINLINE void add(Map *m, u64 k, u64 v, u64 c, u64 h) {
    if (UNLIKELY(full(m))) add_growing(m, k, v, c);
    else append(m, k, v, c, h);
}

// Setting goes the ways of finding.
INLINE void set_as(Map *m, u64 k, u64 v, u64 c, int how, int pair) {
    u64 h = m->isize ? hash_as(c, how) : 0, *at = m->isize ? search(m, k, c, h, how, pair) : scan(m, k, c, how, pair);
    if (!at) add(m, k, v, c, h);
    else if (pair) *at = v;
}

NOINLINE void set_far(Map *m, u64 k, u64 v) { // a text of more than 16 bytes
    u64 c = long_code(hash_far(((Str *)k)->p, ((Str *)k)->len));
    if (m->pair) set_as(m, k, v, c, STR, 1);
    else set_as(m, k, v, c, STR, 0);
}
INLINE void set_str(Map *m, u64 k, u64 v, int pair) {
    Str *s = (Str *)k;
    i64 n = s->len;
    if (LIKELY(n < 8)) {
        u64 c = short_code(s->p, n);
        set_as(m, k, v, c, SHORT, pair);
    } else if (UNLIKELY(n > 16)) {
        set_far(m, k, v);
    } else {
        u64 c = long_code(hash_long(s->p, n));
        set_as(m, k, v, c, STR, pair);
    }
}

#define SETTER __attribute__((noinline)) void
SETTER map_set_word(Map *m, u64 k, u64 v) { set_as(m, k, v, k, WORD, 1); }
SETTER map_set_str(Map *m, u64 k, u64 v) { set_str(m, k, v, 1); }
SETTER set_add_word(Map *m, u64 k) { set_as(m, k, 0, k, WORD, 0); }
SETTER set_add_str(Map *m, u64 k) { set_str(m, k, 0, 0); }
SETTER map_set_other(Map *m, u64 k, u64 v) {
    int how = m->how;
    u64 c = code_other(m, k, how);
    set_as(m, k, v, c, how, m->pair);
}

void set_add(Map *s, u64 x);

void map_set(Map *m, u64 k, u64 v) {
    u8 how = m->how;
    if (UNLIKELY(!m->pair)) {
        if (m->cap) { // a set
            set_add(m, k);
            return;
        }
        m->pair = 1;
    }
    if (LIKELY(how == WORD)) map_set_word(m, k, v);
    else if (LIKELY(how == STR)) map_set_str(m, k, v);
    else map_set_other(m, k, v);
}

u64 map_setdefault(Map *m, u64 k, u64 d) {
    u64 *v = map_find(m, k);
    if (v) return *v;
    map_set(m, k, d);
    return d;
}

// --- removing ---

// squeeze removes the entry gone and gives up the places of all the removed ones. If there is no memory for it, nothing has changed.
static void squeeze(Map *m, i64 gone) {
    i64 count = m->count - 1, cap = count + count / 2 + 1, n = 0;
    u64 *es = m->es, *from = es;
    if (cap < m->cap / 4) es = new_entries(m, cap);
    else cap = m->cap;
    i64 size = index_size(count);
    u32 *idx = index_for(m, size);
    int pair = m->pair;
    m->dead[gone >> 6] |= (u64)1 << (gone & 63);
    EACH(m, i) {
        u64 *e = from + (i << pair);
        if (coded(m)) CODE(es, n) = CODE(from, i);
        es[n << pair] = e[0];
        if (pair) es[2 * n + 1] = e[1];
        n++;
    }
    if (es == from) memset(es + (n << pair), 0, (m->n - n) * 8 << pair);
    m->es = es, m->count = n, m->n = (u32)n, m->cap = (u32)cap, m->dead = 0;
    use_index(m, idx, size);
}

NOINLINE void need_dead(Map *m) { m->dead = rt_alloc(((i64)m->cap + 63) / 64 * 8, ATOMIC); }

// find_to_cut finds the entry of k and its slot, if there is an index.
NOINLINE u64 *find_to_cut(Map *m, u64 k, u64 *slot) {
    int how = m->how, pair = m->pair;
    if (LIKELY(how == WORD)) return find_slot(m, k, k, WORD, pair, slot);
    if (LIKELY(how == STR)) {
        Str *s = (Str *)k;
        if (LIKELY(s->len < 8)) return find_slot(m, k, short_code(s->p, s->len), SHORT, pair, slot);
        return find_slot(m, k, code_key(m, k, STR), STR, pair, slot);
    }
    return find_slot(m, k, code_key(m, k, how), how, pair, slot);
}

// cut removes the entry of k and puts its value in *v; it returns false if there is none.
static bool cut(Map *m, u64 k, u64 *v) {
    u64 slot, *at = find_to_cut(m, k, &slot);
    if (UNLIKELY(!at)) return false;
    i64 i = (at - m->es) >> m->pair;
    bool last = i == (i64)m->n - 1;
    *v = *at;
    if (!last) { // whatever needs memory comes before anything changes
        if (UNLIKELY(!m->dead)) need_dead(m);
        if (m->n > 16 && m->count - 1 < m->n / 2) { // when version 0.2.6 did it: a loop that removes and adds keys can see it
            squeeze(m, i);
            return true;
        }
        m->dead[i >> 6] |= (u64)1 << (i & 63);
    }
    if (m->isize) m->idx[slot] = 1;
    else m->tags &= ~(0xffull << (8 * i & 63));
    *entry(m, i) = *at = 0;
    m->count--, m->n -= last;
    return true;
}

u64 map_pop(Map *m, u64 k) {
    u64 v;
    if (!cut(m, k, &v)) failf("key %s is not in the map", key_text(m->kd, k, true));
    return v;
}

u64 map_popOr(Map *m, u64 k, u64 d) {
    u64 v;
    return cut(m, k, &v) ? v : d;
}

void map_clear(Map *m) {
    if (m->cap == 4) room_left(m);
    m->count = m->n = m->cap = m->isize = 0, m->tags = 0;
    m->es = 0, m->idx = 0, m->dead = 0;
}

// --- going over all entries ---

// map_next returns the number of the first entry from i on, or -1 at the end. n is the size of the map when the loop began.
__attribute__((noinline)) i64 map_next_live(Map *m, i64 i) {
    i = live(m, i);
    return i < m->n ? i : -1;
}
_Noreturn NOINLINE void changed(void) { failc("the map or set changed size during the loop (loop over a copy: list(m))"); }
i64 map_next(Map *m, i64 i, i64 n) { // (short, so that it is inlined into programs)
    if (UNLIKELY(m->count != n)) changed();
    if (UNLIKELY(m->dead)) return map_next_live(m, i);
    return i < m->n ? i : -1;
}

u64 map_key(Map *m, i64 i) { return *entry(m, i); }
u64 map_val(Map *m, i64 i) { return entry(m, i)[m->pair]; }

INLINE void column(Map *m, u64 *to, i64 at) { // word `at` of every entry
    u64 *e = m->es + at;
    int pair = m->pair;
    if (m->dead) EACH(m, i) *to++ = e[i << pair];
    else if (pair) for (i64 i = 0, n = m->n; i < n; i++) to[i] = e[2 * i];
    else memcpy(to, e, (i64)m->n * 8);
}

List *map_keys(Map *m) {
    if (m->kd->kind == K_BOOL) {
        List *l = list_new(m->count, 1, m->kkind);
        u8 *d = l->data;
        EACH(m, i) *d++ = (u8)*entry(m, i);
        return l;
    }
    List *l = list_new(m->count, 8, m->kkind);
    if (m->count) column(m, l->data, 0);
    return l;
}

List *map_values(Map *m, i64 esz) {
    List *l = list_new(m->count, esz, m->vkind);
    if (esz == 1) { u8 *d = l->data; EACH(m, i) *d++ = (u8)entry(m, i)[m->pair]; }
    else if (m->count) column(m, l->data, m->pair);
    return l;
}

List *mapItems(Map *m) {
    List *l = list_new(m->count, 8, SCAN);
    i64 j = 0;
    EACH(m, i) {
        u64 *t = rt_alloc(16, m->kkind && m->vkind), *e = entry(m, i);
        t[0] = e[0], t[1] = e[1];
        ((u64 **)l->data)[j++] = t;
    }
    return l;
}

void map_update(Map *m, Map *o) { // of two sets as well: s |= t
    i64 n = o->n; // o may be m, and a nan in it is added once more: go over the entries it has now
    for (i64 i = live(o, 0); i < n; i = live(o, i + 1)) {
        u64 *e = entry(o, i);
        if (o->pair) map_set(m, e[0], e[1]);
        else set_add(m, e[0]);
    }
}

Map *map_copy(Map *m) {
    Map *r = map_new(m->kd, m->kkind, m->vkind);
    r->pair = m->pair;
    if (!m->count) return r;
    i64 n = m->n, cap = m->count;
    r->es = new_entries(r, cap), r->cap = (u32)cap;
    if (!m->dead) {
        copy_entries(m, r->es, m->es, n);
        if (m->isize) {
            r->idx = rt_alloc((u64)m->isize * 4, ATOMIC);
            memcpy(r->idx, m->idx, (u64)m->isize * 4);
        }
        r->count = n, r->n = (u32)n, r->isize = m->isize, r->tags = m->tags;
        return r;
    }
    EACH(m, i) {
        u64 *e = entry(m, i), *to = entry(r, r->n);
        to[0] = e[0], to[r->pair] = e[r->pair];
        if (coded(m)) CODE(r->es, r->n) = CODE(m->es, i);
        r->n++;
    }
    r->count = r->n;
    reindex(r);
    return r;
}

// For values in tables (pack.c): map_pack writes the map as one block of map_packed(m) bytes: this struct, the codes, the
// entries that are not removed, the index. Its pointers are right for a block at out. Nothing is allocated.
u64 map_packed(Map *m) {
    if (m->count == 0) return sizeof(Map);
    return sizeof(Map) + room_bytes(m, m->count) + (m->dead ? index_size(m->count) : m->isize) * 4;
}

void map_pack(Map *m, u8 *out) {
    Map *r = (Map *)out;
    *r = *m;
    i64 cap = m->count;
    r->n = (u32)m->count, r->cap = (u32)cap, r->dead = 0;
    if (r->n == 0) { // no index stays from the entries there were: pack.c does not look for one
        r->es = 0, r->idx = 0, r->isize = 0, r->tags = 0;
        return;
    }
    memset(r + 1, 0, room_bytes(m, cap));
    r->es = (u64 *)(r + 1) + (coded(m) ? cap : 0);
    u32 *idx = (u32 *)(r->es + (cap << r->pair));
    if (m->dead) {
        i64 n = 0;
        EACH(m, i) {
            u64 *e = entry(m, i), *to = entry(r, n);
            to[0] = e[0], to[r->pair] = e[r->pair];
            if (coded(m)) CODE(r->es, n) = CODE(m->es, i);
            n++;
        }
        r->isize = (u32)index_size(n);
        r->idx = r->isize ? idx : 0;
        if (r->isize) memset(idx, 0, (u64)r->isize * 4);
        fill_index(r);
        return;
    }
    if (r->n) copy_entries(m, r->es, m->es, r->n);
    r->idx = r->isize ? idx : 0;
    if (r->isize) memcpy(idx, m->idx, (u64)r->isize * 4);
}

// Gives the entries of a map without removed ones the places that they had among n, where dead has a bit for every removed one.
// If there is no memory for it, nothing has changed.
void map_spread(Map *m, const u64 *dead, i64 n) {
    u64 *es = new_entries(m, n), *bits = rt_alloc((n + 63) / 64 * 8, ATOMIC);
    i64 size = index_size(n); // (it had an index of this size once)
    u32 *idx = size ? rt_alloc(size * 4, ATOMIC) : 0;
    memcpy(bits, dead, (n + 63) / 64 * 8);
    for (i64 i = 0, from = 0; i < n; i++)
        if (!(dead[i >> 6] >> (i & 63) & 1)) {
            if (coded(m)) CODE(es, i) = CODE(m->es, from);
            memcpy(&es[i << m->pair], entry(m, from++), 8 << m->pair);
        }
    m->es = es, m->dead = bits, m->n = m->cap = (u32)n, m->isize = 0; // the index there is lies in the block of the packed value
    use_index(m, idx, size);
}

i64 eqMap(Map *a, Map *b, Desc *vd) {
    if (a->count != b->count) return 0;
    EACH(a, i) {
        u64 *e = entry(a, i), *v = map_find(b, e[0]);
        if (!v || !rt_eq(vd, e[a->pair], *v)) return 0;
    }
    return 1;
}

// --- sets ---

void set_add(Map *s, u64 x) {
    u8 how = s->how;
    if (UNLIKELY(s->pair)) {
        if (s->cap) { // a set that was filled by map_set
            map_set(s, x, 0);
            return;
        }
        s->pair = 0;
    }
    if (LIKELY(how == WORD)) set_add_word(s, x);
    else if (LIKELY(how == STR)) set_add_str(s, x);
    else map_set_other(s, x, 0);
}
void set_remove(Map *s, u64 x) {
    u64 v;
    if (!cut(s, x, &v)) failf("%s is not in the set", key_text(s->kd, x, true));
}
void set_discard(Map *s, u64 x) { map_popOr(s, x, 0); }

void set_update(Map *s, List *l) {
    for (i64 i = 0; i < l->len; i++) set_add(s, list_get(l, i));
}

Map *setFrom(List *l, Desc *kd, i64 kkind) {
    Map *s = map_new(kd, kkind, ATOMIC);
    set_update(s, l);
    return s;
}

Map *set_copy(Map *s) { return map_copy(s); }

u64 set_pop(Map *s) {
    if (s->count == 0) failc("pop from an empty set");
    u64 k = *entry(s, live(s, 0)), v;
    if (!cut(s, k, &v)) failf("%s is not in the set", key_text(s->kd, k, true)); // a NaN
    return k;
}

static Map *pick(Map *s, Map *o, bool want) { // the elements of s that are (or are not) in o
    Map *r = map_new(s->kd, s->kkind, ATOMIC);
    EACH(s, i) if (map_has(o, *entry(s, i)) == want) set_add(r, *entry(s, i));
    return r;
}

Map *set_union(Map *s, Map *o) {
    Map *r = map_copy(s);
    EACH(o, i) set_add(r, *entry(o, i));
    return r;
}

Map *set_intersection(Map *s, Map *o) { return pick(s, o, true); }
Map *set_difference(Map *s, Map *o) { return pick(s, o, false); }
Map *set_symmetric(Map *s, Map *o) { return set_union(pick(s, o, false), pick(o, s, false)); }
i64 set_issubset(Map *s, Map *o) {
    EACH(s, i) if (!map_has(o, *entry(s, i))) return 0;
    return 1;
}
i64 set_issuperset(Map *s, Map *o) { return set_issubset(o, s); }
i64 eqSet(Map *a, Map *b) { return a->count == b->count && set_issubset(a, b); }

// --- printing, used by desc.c ---

void rt_show_map(Buf *b, Desc *d, u64 v, void (*show)(Buf *, Desc *, u64)) {
    Map *m = (Map *)v;
    if (d->kind == K_SET && m->count == 0) {
        buf_c(b, "set()");
        return;
    }
    buf_c(b, "{");
    bool first = true;
    EACH(m, i) {
        if (!first) buf_c(b, ", ");
        first = false;
        show(b, d->args[0], *entry(m, i));
        if (d->kind == K_MAP) {
            buf_c(b, ": ");
            show(b, d->args[1], entry(m, i)[1]);
        }
    }
    buf_c(b, "}");
}
