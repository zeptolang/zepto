// Maps and sets, as in runtime/rt.go: they keep the order of insertion. A set is a map without values.
//
// The entries are an array in that order: key, value, key, value, ... or only keys in a set. If a key is more than a word
// (a text, a tuple, a float), every entry has a code too, a word made of the key: a text of up to 7 bytes itself, with its
// length, and of all others 56 bits of the hash. The codes stand in front of the entries, from there backwards: es[-1] is
// the code of entry 0. So a text of up to 7 bytes is found, and any key is given a new place, without reading the keys.
//
// Up to 8 entries are found by looking at all their codes at once; if the keys are words, at a tag of 7 bits for each of them.
// More have an index: an open table of 4-byte slots, at most half full. A slot is 0 (empty), 1 (removed), or has the number
// of an entry and above it bits of the hash. The hash of a key names two slots next to each other, and nearly every entry
// is in one of them; if both are taken it goes to any other in the same 8 slots, or in the next 8 (quadratic steps). A
// search looks at the two, then at 8 at once (NEON, SSE2).
//
// Nothing here may show in what a program does: the order is that of the entries, whatever the hash. Searching changes
// nothing in a map.
#include "desc.h"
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
        u64 tags;    // without an index and with words as keys: a byte for every entry (word_tag), 0 for a removed one or none
    };
} Map;

enum { WORD, STR, WORDS, OTHER, SHORT }; // how: an int, bool or enum by its word, a str, a tuple of such words, all others by
// their description; SHORT only while searching: a str whose code is all of it
enum { SMALL = 8 };    // so many entries have no index
enum { GROUP_SZ = 8 }; // slots read at once
enum { LARGE = (1 << 20) - 1 }; // the mask of an index of 4 MB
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
// processor can read them; C cannot (its compiler may give anything for them if it knows the text), hence the instruction.
typedef struct { u8 b[8]; } Eight;
INLINE u64 load_over(const u8 *p) {
    u64 w;
#if defined(__aarch64__)
    __asm__("ldr %0, %1" : "=r"(w) : "Q"(*(const Eight *)p));
#elif defined(__x86_64__)
    __asm__("movq %1, %0" : "=r"(w) : "m"(*(const Eight *)p));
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
        return hash_word(*(u64 *)v); // the number of the variant
    }
    return hash_word(v);
}

u64 rt_hash(Desc *d, u64 v) {
    if (!seed[1]) make_seed();
    return hash_value(d, v);
}

INLINE u64 hash_words(u64 *p, i64 n) {
    u64 h = seed[0], s1 = seed[1];
    for (i64 i = 0; i < n; i++) h = mum(p[i] ^ h, s1);
    return mum(h, s1);
}

INLINE u64 hash_as(u64 c, int how) { return how == WORD || how == SHORT ? hash_word(c) : long_hash(c); }
INLINE u64 code_key(Map *m, u64 k, int how) { // a word is its own code
    return how == WORD ? k : how == STR ? code_str((Str *)k) : long_code(how == WORDS ? hash_words((u64 *)k, m->kd->n) : hash_value(m->kd, k));
}

// --- comparing ---

INLINE bool same_words(u64 *a, u64 *b, i64 n) {
    while (n > 0 && a[n - 1] == b[n - 1]) n--;
    return n == 0;
}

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

// same_key says whether entry i is that of the key k with the code c.
INLINE bool same_key(Map *m, u64 *es, i64 i, int pair, u64 k, u64 c, int how) {
    if (how == WORD) return es[i << pair] == k;
    if (CODE(es, i) != c) return false;
    if (how == SHORT) return true;
    if (how == STR) return !is_long(c) || same_long((Str *)es[i << pair], (Str *)k);
    if (how == WORDS) return same_words((u64 *)es[i << pair], (u64 *)k, m->kd->n);
    return same_value(m->kd, es[i << pair], k); // a NaN equals nothing, as in Go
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

// room is the room for n entries: without an index, 4 codes are read at once.
INLINE i64 room(i64 n) { return n <= SMALL ? (n + 3) & ~(i64)3 : n; }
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

NOINLINE int how_of_tuple(Desc *d) {
    for (i64 i = 0; i < d->n; i++)
        if (!is_word(d->args[i]->kind)) return OTHER;
    return WORDS;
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

// word_tag is 7 bits made of a word, and never 0. (An entry too many with the same ones is only compared in vain.)
INLINE u64 word_tag(u64 k) { return k * seed[1] >> 57 | 0x80; }
#define BYTES 0x0101010101010101ull

// four_codes compares the codes of the entries i to i + 3, of which some may not be there, but have room: a mask with
// FOUR_BITS bits for each of them, entry i lowest.
#if defined(__aarch64__)
#define FOUR_BITS 16
INLINE u64 four_codes(const u64 *es, i64 i, u64 c) {
    uint64x2_t v = vdupq_n_u64(c), a = vceqq_u64(vld1q_u64(es - 4 - i), v), b = vceqq_u64(vld1q_u64(es - 2 - i), v);
    uint32x4_t r = vrev64q_u32(vuzp1q_u32(vreinterpretq_u32_u64(b), vreinterpretq_u32_u64(a)));
    return vget_lane_u64(vreinterpret_u64_u16(vmovn_u32(r)), 0);
}
#elif defined(__x86_64__)
#define FOUR_BITS 1
INLINE u64 two_codes(const u64 *p, __m128i v) {
    __m128i e = _mm_cmpeq_epi32(_mm_loadu_si128((const __m128i *)p), v);
    e = _mm_and_si128(e, _mm_shuffle_epi32(e, 0xb1)); // both halves of a word
    return (u64)(u32)_mm_movemask_pd(_mm_castsi128_pd(_mm_shuffle_epi32(e, 0x4e)));
}
INLINE u64 four_codes(const u64 *es, i64 i, u64 c) {
    __m128i v = _mm_set1_epi64x((i64)c);
    return two_codes(es - 2 - i, v) | two_codes(es - 4 - i, v) << 2;
}
#endif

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
// nothing in the map. The common case, a key in one of its two slots, is straight code without a frame; all else is in
// functions of its own.

INLINE u64 *value(Map *m, i64 i, int pair) { return m->es + (i << pair) + pair; }

INLINE u64 *scan(Map *m, u64 k, u64 c, int how, int pair) { // of a map without an index
    u64 *es = m->es;
    if (how == WORD) {
        u64 x = m->tags ^ BYTES * word_tag(k); // a byte of 0 where the tag is the same
        for (u64 hit = (x - BYTES) & ~x & BYTES << 7; hit; hit &= hit - 1) { // (or of 1, above such a one)
            i64 i = __builtin_ctzll(hit) >> 3;
            if (LIKELY(es[i << pair] == k)) return value(m, i, pair);
        }
        return 0;
    }
    for (i64 i = 0, n = m->n; i < n; i += 4)
        for (u64 hit = four_codes(es, i, c); hit; hit &= hit - 1) { // (what is not there has the code 0)
            i64 j = i + __builtin_ctzll(hit) / FOUR_BITS;
            if (LIKELY(same_key(m, es, j, pair, k, c, how))) return value(m, j, pair);
        }
    return 0;
}

// search looks at whole groups, for a key that is not in one of its two slots, or that may be.
INLINE u64 *search(Map *m, u64 k, u64 c, u64 h, int how, int pair) {
    u32 *idx = m->idx, isize = m->isize, mask = isize - 1, tag = slot_tag(h) & ~mask;
    u64 *es = m->es, gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 x = idx[g + j] ^ tag;
            if (LIKELY(same_key(m, es, x, pair, k, c, how))) return value(m, x, pair);
            hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
        }
        if (LIKELY(grp_has_empty(grp))) return 0;
    }
}

NOINLINE u64 *search_word(Map *m, u64 k, u64 h) { return search(m, k, k, h, WORD, m->pair); }
NOINLINE u64 *search_str(Map *m, u64 k, u64 c, u64 h) { return search(m, k, c, h, STR, m->pair); }
NOINLINE u64 *search_other(Map *m, u64 k, u64 c, u64 h) { return search(m, k, c, h, m->how, m->pair); }
NOINLINE u64 *scan_word(Map *m, u64 k) { return scan(m, k, k, WORD, m->pair); }
NOINLINE u64 *scan_short(Map *m, u64 k, u64 c) { return scan(m, k, c, SHORT, m->pair); }
NOINLINE u64 *scan_long(Map *m, u64 k, u64 c) { return scan(m, k, c, STR, m->pair); }
NOINLINE u64 *scan_other(Map *m, u64 k, u64 c) { return scan(m, k, c, m->how, m->pair); }

// in_two looks for the key k with the code c and the hash h where it is nearly always: an entry goes to one of the two slots
// that its hash names if one of them is empty, the first one before the second. Which of them has it is found without a
// branch, for the processor cannot guess it. No slot becomes empty again: so if the second one is, no other place can have
// the key. The result is the number of the entry, NOT_THERE or ELSEWHERE.
// In an index too large for the caches the whole group is read at once instead: to guess wrong costs more there, as it stops
// the processor from reading ahead for the next keys.
enum { NOT_THERE = -1, ELSEWHERE = -2 };
INLINE i64 in_two(Map *m, u64 k, u64 c, u64 h, int how, int pair) {
    u32 mask = m->isize - 1, tag = slot_tag(h);
    u64 two = load8((const u8 *)(m->idx + (h & mask & ~1u)));
    u32 s = (u32)two, t = (u32)(two >> 32);
    s = ((s ^ tag) & ~mask) == 0 ? s : t;
    if (LIKELY(((s ^ tag) & ~mask) == 0)) return LIKELY(same_key(m, m->es, s & mask, pair, k, c, how)) ? (i64)(s & mask) : ELSEWHERE;
    return LIKELY(t == 0) ? NOT_THERE : ELSEWHERE;
}
INLINE bool small_or_large(Map *m) { return m->isize - 1 >= LARGE; } // no index, or one too large for the caches

INLINE u64 *find_as(Map *m, u64 k, u64 c, int how, int pair) { // how is SHORT or STR for a text, never STR for a short one
    if (UNLIKELY(small_or_large(m))) {
        u64 h = hash_as(c, how);
        if (UNLIKELY(m->isize)) return how == WORD ? search(m, k, k, h, WORD, pair) : how == SHORT || how == STR ? search_str(m, k, c, h) : search_other(m, k, c, h);
        return how == WORD ? scan_word(m, k) : how == SHORT ? scan_short(m, k, c) : how == STR ? scan_long(m, k, c) : scan_other(m, k, c);
    }
    u64 h = hash_as(c, how);
    i64 i = in_two(m, k, c, h, how, pair);
    if (LIKELY(i >= 0)) return value(m, i, pair);
    if (i == NOT_THERE) return 0;
    return how == WORD ? search_word(m, k, h) : how == SHORT || how == STR ? search_str(m, k, c, h) : search_other(m, k, c, h);
}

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
    u64 c = how == WORDS ? code_key(m, k, WORDS) : code_key(m, k, OTHER);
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

INLINE void put_slot(u32 *idx, u32 mask, u64 h, i64 i, u32 *used) { // the first free one
    u64 p = h & mask & ~1u, gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    p += idx[p] >> 31;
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
        if (how == WORD) EACH(m, i) m->tags |= word_tag(es[i << pair]) << 8 * i;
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

static void grow(Map *m) {
    i64 cap = m->cap ? (i64)m->cap * 2 : 4;
    u64 *es = new_entries(m, cap), *dead = 0;
    if (m->dead) dead = rt_alloc((cap + 63) / 64 * 8, ATOMIC);
    if (m->n) copy_entries(m, es, m->es, m->n);
    if (m->dead) memcpy(dead, m->dead, ((i64)m->n + 63) / 64 * 8);
    if (m->cap) rt_free(coded(m) ? m->es - m->cap : m->es, room_bytes(m, m->cap));
    m->es = es, m->cap = (u32)cap, m->dead = dead;
}

INLINE bool full(Map *m) { // whether there is no room for one more, or none in the index
    i64 n = m->n;
    return n == m->cap || (m->isize == 0 ? n >= SMALL : ((m->used > n ? m->used : n) + 1) * 2 > m->isize);
}
INLINE void append(Map *m, u64 k, u64 v, u64 c, u64 h) {
    i64 i = m->n;
    u64 *es = m->es;
    if (m->isize) put_slot(m->idx, m->isize - 1, h, i, &m->used);
    else if (!coded(m)) m->tags |= word_tag(k) << 8 * i;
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

// Setting goes the ways of finding. First what is not in one of the two slots:
INLINE void set_at(Map *m, u64 *at, u64 k, u64 v, u64 c, u64 h) {
    if (!at) add(m, k, v, c, h);
    else if (m->pair) *at = v;
}
NOINLINE void set_word_small(Map *m, u64 k, u64 v) { set_at(m, scan(m, k, k, WORD, m->pair), k, v, k, 0); }
NOINLINE void set_short_small(Map *m, u64 k, u64 v, u64 c) { set_at(m, scan(m, k, c, SHORT, m->pair), k, v, c, 0); }
NOINLINE void set_code_small(Map *m, u64 k, u64 v, u64 c) { set_at(m, scan(m, k, c, m->how, m->pair), k, v, c, 0); }
NOINLINE void set_word_far(Map *m, u64 k, u64 v, u64 h) { set_at(m, search(m, k, k, h, WORD, m->pair), k, v, k, h); }
NOINLINE void set_code_far(Map *m, u64 k, u64 v, u64 c, u64 h) { set_at(m, search(m, k, c, h, m->how, m->pair), k, v, c, h); }

INLINE void set_as(Map *m, u64 k, u64 v, u64 c, int how, int pair) {
    if (UNLIKELY(m->isize == 0)) {
        if (how == WORD) set_word_small(m, k, v);
        else if (how == SHORT) set_short_small(m, k, v, c);
        else set_code_small(m, k, v, c);
        return;
    }
    u64 h = hash_as(c, how);
    i64 i = LIKELY(!small_or_large(m)) ? in_two(m, k, c, h, how, pair) : ELSEWHERE;
    if (LIKELY(i >= 0)) {
        if (pair) *value(m, i, 1) = v;
    } else if (i == NOT_THERE) add(m, k, v, c, h);
    else if (how == WORD) set_word_far(m, k, v, h);
    else set_code_far(m, k, v, c, h);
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
    u64 c = how == WORDS ? code_key(m, k, WORDS) : code_key(m, k, OTHER);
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

static void squeeze(Map *m) { // the same entries without the removed ones
    i64 cap = room((i64)m->count + m->count / 2 + 1), n = 0;
    u64 *es = m->es, *from = es;
    if (cap < m->cap / 4) es = new_entries(m, cap);
    else cap = m->cap;
    i64 size = index_size(m->count);
    u32 *idx = index_for(m, size); // before anything changes
    int pair = m->pair;
    EACH(m, i) {
        u64 *e = from + (i << pair);
        if (coded(m)) CODE(es, n) = CODE(from, i);
        es[n << pair] = e[0];
        if (pair) es[2 * n + 1] = e[1];
        n++;
    }
    if (es == from) {
        memset(es + (n << pair), 0, (m->n - n) * 8 << pair);
        if (coded(m)) memset(es - m->n, 0, (m->n - n) * 8);
    }
    m->es = es, m->n = (u32)n, m->cap = (u32)cap, m->dead = 0;
    use_index(m, idx, size);
}

NOINLINE void cut_slow_dead(Map *m, i64 i) {
    if (!m->dead) m->dead = rt_alloc(((i64)m->cap + 63) / 64 * 8, ATOMIC);
    m->dead[i >> 6] |= (u64)1 << (i & 63);
    if (m->n > 16 && m->count < m->n / 2) squeeze(m); // when rt.go does it
}

// slot_of returns the slot of entry i, whose key has the hash h.
static u64 slot_of(Map *m, u64 h, i64 i) {
    u32 mask = m->isize - 1, want = (slot_tag(h) & ~mask) | (u32)i;
    u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask)
        for (int j = 0; j < GROUP_SZ; j++)
            if (m->idx[g + j] == want) return g + j;
}

// cut removes the entry of k and puts its value in *v; it returns false if there is none.
static bool cut(Map *m, u64 k, u64 *v) {
    u64 *at = m->pair ? map_find(m, k) : set_find(m, k);
    if (UNLIKELY(!at)) return false;
    int pair = m->pair;
    i64 i = (at - m->es) >> pair;
    u64 *e = entry(m, i);
    if (m->isize) {
        u64 h = coded(m) ? code_hash(CODE(m->es, i)) : hash_word(e[0]);
        m->idx[slot_of(m, h, i)] = 1;
    } else {
        m->tags &= ~(0xffull << (8 * i & 63)); // (they are 0 anyway if there are codes)
    }
    *v = *at;
    e[0] = *at = 0;
    if (coded(m)) CODE(m->es, i) = 0;
    m->count--;
    if (i == (i64)m->n - 1) m->n--;
    else cut_slow_dead(m, i);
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
    m->count = m->n = m->cap = m->isize = 0, m->tags = 0;
    m->es = 0, m->idx = 0, m->dead = 0;
}

// --- going over all entries ---

// map_next returns the number of the first entry from i on, or -1 at the end. n is the size of the map when the loop began.
i64 map_next(Map *m, i64 i, i64 n) {
    if (UNLIKELY(m->count != n)) failc("the map or set changed size during the loop (loop over a copy: list(m))");
    if (UNLIKELY(m->dead)) i = live(m, i);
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
    i64 n = m->n, cap = room(m->count);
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
    return sizeof(Map) + room_bytes(m, room(m->count)) + (m->dead ? index_size(m->count) : m->isize) * 4;
}

void map_pack(Map *m, u8 *out) {
    Map *r = (Map *)out;
    *r = *m;
    i64 cap = room(m->count);
    r->n = (u32)m->count, r->cap = (u32)cap, r->dead = 0;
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
void map_spread(Map *m, const u64 *dead, i64 n) {
    i64 cap = room(n);
    u64 *es = new_entries(m, cap), *bits = rt_alloc((cap + 63) / 64 * 8, ATOMIC);
    memcpy(bits, dead, (n + 63) / 64 * 8);
    for (i64 i = 0, from = 0; i < n; i++)
        if (!(dead[i >> 6] >> (i & 63) & 1)) {
            if (coded(m)) CODE(es, i) = CODE(m->es, from);
            memcpy(&es[i << m->pair], entry(m, from++), 8 << m->pair);
        }
    m->es = es, m->dead = bits, m->n = (u32)n, m->cap = (u32)cap, m->isize = 0;
    reindex(m);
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
