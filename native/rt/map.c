// Maps and sets, as in runtime/rt.go: they keep the order of insertion. A set is a map without values.
//
// The entries are an array in that order: key, value, key, value, ... or only keys in a set. Up to SMALL
// entries are found by a byte of the hash of each, all compared at once in one word. More entries
// have an index: an open table of 4-byte slots, at most half full, probed in aligned 8-slot groups
// (quadratic group steps, checked in parallel with NEON/SSE2). Each slot is 0 (empty), 1 (removed),
// or (tag | entry_index) with bit 31 set so tag bits filter non-matching entries before reading m->es.
//
// Nothing here may show in what a program does: the order is that of the entries, whatever the hash.
#include "escape.h"
#include "desc.h"
#include "strings.h"
#include "sys.h"
#if defined(__aarch64__)
#include <arm_neon.h>
#elif defined(__x86_64__)
#include <emmintrin.h>
#endif

Str *showInt(i64 v);

typedef struct Map { // table.c and pack.c read the fields up to dead
    i64 count;       // entries that are not removed
    i64 n, cap;      // entries with the removed ones, and the room for them
    u64 *es;
    u32 *idx;        // 0 for an empty slot, 1 for a removed entry, else bit-31 tag | entry number
    i64 isize, used; // slots (0 for a small map, always a power of 2), and those not empty; in a small map `used` is its tags
    Desc *kd;
    i64 kkind, vkind; // SCAN or ATOMIC, for the lists that keys() and values() make
    u64 *dead;        // a bit for every removed entry, or 0 while there are none between the others
    u32 last;         // the entry that get found last, or NONE: for m[k] = m.get(k, 0) + 1
    u8 how;           // how keys are hashed and compared
    u8 pair;          // 1 if entries have values (decided by the first one)
} Map;

enum { WORD, STR, WORDS, OTHER }; // how: an int, bool or enum by its word, a str, a tuple of such words, all others by their description
enum { SMALL = 8, GROUP_SZ = 8 };
#define NONE 0xffffffffu
#define INLINE static inline __attribute__((always_inline))
#define NOINLINE static __attribute__((noinline))
#define LIKELY(x) __builtin_expect(!!(x), 1)
#define UNLIKELY(x) __builtin_expect(!!(x), 0)

// --- hashing ---
// The hash multiplies 64 by 64 bits and folds the product (as wyhash, and Go where it has no AES), with two random
// numbers made once per process. Keys often come from requests; who does not know the numbers cannot
// choose keys that all land in one place.

static u64 seed[2]; // map_new is inlined into programs too (release/rt_inline.sh): what it calls is not static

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

// load_str_short hashes a string of at most 16 bytes and outputs its lossless (a, b) words for reuse in comparison.
INLINE u64 load_str_short(const u8 *p, i64 n, u64 *pa, u64 *pb) {
    u64 s0 = seed[0], s1 = seed[1];
    u64 a, b;
    if (n >= 8) {
        a = load8(p), b = load8(p + n - 8);
    } else if (n >= 4) {
        a = load4(p), b = load4(p + n - 4);
    } else {
        a = n > 0 ? (u64)p[0] << 16 | (u64)p[n >> 1] << 8 | p[n - 1] : 0, b = 0;
    }
    *pa = a, *pb = b;
    return mum(mum(a ^ s1, b ^ s0) ^ (u64)n, s1);
}

INLINE u64 hash_str(Str *s) {
    const u8 *p = s->p;
    i64 len = s->len, n = len;
    if (LIKELY(n <= 16)) {
        u64 a, b;
        return load_str_short(p, n, &a, &b);
    }
    u64 s1 = seed[1], h = seed[0];
    for (; n > 16; p += 16, n -= 16) h = mum(load8(p) ^ s1, load8(p + 8) ^ h);
    u64 a = load8(p + n - 16), b = load8(p + n - 8); // the last 16 bytes, some of them again
    return mum(mum(a ^ s1, b ^ h) ^ (u64)len, s1);
}

// rt_hash is the same for values that are equal by rt_eq.
static u64 nans; // a NaN is never found again, so each gets a place of its own instead of all the same

static u64 hash_value(Desc *d, u64 v) {
    switch (d->kind) {
    case K_FLOAT:
        if (bits_float(v) != bits_float(v)) return hash_word(++nans);
        return hash_word(bits_float(v) == 0 ? 0 : v); // 0.0 and -0.0 are one key
    case K_STR:
        return hash_str((Str *)v);
    case K_TUPLE: {
        u64 h = 0;
        for (i64 i = 0; i < d->n; i++) {
            u64 x = ((u64 *)v)[i];
            i64 k = d->args[i]->kind;
            h = mum(h ^ (k == K_INT ? x : k == K_STR ? hash_str((Str *)x) : hash_value(d->args[i], x)) ^ seed[0], seed[1]);
        }
        return mum(h, seed[1]);
    }
    case K_ENUM:
        return hash_word(*enum_block(v)); // the number of the variant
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

static inline u64 hash_key(Map *m, u64 k, int how) {
    return how == WORD ? hash_word(k) : how == STR ? hash_str((Str *)k) : how == WORDS ? hash_words((u64 *)k, m->kd->n) : hash_value(m->kd, k);
}

INLINE bool same_words(u64 *a, u64 *b, i64 n) {
    while (n > 0 && a[n - 1] == b[n - 1]) n--;
    return n == 0;
}

// same_str_ab compares a stored string e against the pre-loaded (a, b, n) words of a short string (n <= 16).
INLINE bool same_str_ab(Str *e, u64 a, u64 b, i64 n) {
    if (e->len != n) return false;
    const u8 *p = e->p;
    if (n >= 8) return ((load8(p) ^ a) | (load8(p + n - 8) ^ b)) == 0;
    if (n >= 4) return ((load4(p) ^ a) | (load4(p + n - 4) ^ b)) == 0;
    if (n == 0) return true;
    return (((u64)p[0] << 16 | (u64)p[n >> 1] << 8 | p[n - 1]) == a);
}

INLINE bool same_str(Str *a, Str *b) {
    if (a == b) return true;
    i64 n = a->len;
    if (n != b->len) return false;
    const u8 *p = a->p, *q = b->p;
    if (n >= 8) {
        if (UNLIKELY(n > 16)) {
            for (i64 i = 0; i < n - 8; i += 8)
                if (load8(p + i) != load8(q + i)) return false;
            return load8(p + n - 8) == load8(q + n - 8);
        }
        return ((load8(p) ^ load8(q)) | (load8(p + n - 8) ^ load8(q + n - 8))) == 0;
    }
    if (n >= 4) return ((load4(p) ^ load4(q)) | (load4(p + n - 4) ^ load4(q + n - 4))) == 0;
    if (n == 0) return true;
    return ((p[0] ^ q[0]) | (p[n >> 1] ^ q[n >> 1]) | (p[n - 1] ^ q[n - 1])) == 0;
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

INLINE bool same_key(Map *m, i64 i, u64 k, int how) {
    u64 e = *entry(m, i);
    if (how == WORD) return e == k;
    if (how == STR) return same_str((Str *)e, (Str *)k);
    if (how == WORDS) return same_words((u64 *)e, (u64 *)k, m->kd->n);
    return same_value(m->kd, e, k); // a NaN equals nothing, as in Go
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
    if (!seed[1]) make_seed();
    Map *m = rt_alloc(sizeof(Map), SCAN);
    m->kd = kd, m->kkind = kkind, m->vkind = vkind, m->last = NONE;
    m->how = how_of(kd);
    return m;
}

// --- 8-slot group probing ---

#define BYTES 0x0101010101010101ull
INLINE u64 small_tag(u64 h) { return h >> 57 | 0x80; } // never 0, which is a removed entry or none
INLINE u32 slot_tag(u64 h, u32 mask) { return ((u32)(h >> 32) & ~mask) | 0x80000000u; }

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
INLINE u64 grp_empty(Grp g) {
    uint32x4_t z = vdupq_n_u32(0);
    return grp_pack(vceqq_u32(g.v0, z), vceqq_u32(g.v1, z));
}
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
INLINE u64 grp_empty(Grp g) {
    __m128i z = _mm_setzero_si128();
    return (u64)(u32)_mm_movemask_ps(_mm_castsi128_ps(_mm_cmpeq_epi32(g.v0, z))) |
           ((u64)(u32)_mm_movemask_ps(_mm_castsi128_ps(_mm_cmpeq_epi32(g.v1, z))) << 4);
}
INLINE bool grp_has_empty(Grp g) { return grp_empty(g) != 0; }
INLINE u64 grp_avail(Grp g) {
    return (u64)(u32)(_mm_movemask_ps(_mm_castsi128_ps(g.v0)) ^ 0xf) |
           ((u64)(u32)(_mm_movemask_ps(_mm_castsi128_ps(g.v1)) ^ 0xf) << 4);
}
#else
#define GRP_SHIFT 0
#define GRP_LANE_MASK 1ull
typedef struct { const u32 *p; } Grp;
INLINE Grp grp_load(const u32 *p) { Grp g = {p}; return g; }
INLINE u64 grp_match(Grp g, u32 tag, u32 isize) {
    u64 m = 0;
    for (int k = 0; k < GROUP_SZ; k++)
        if ((g.p[k] ^ tag) < isize) m |= 1ull << k;
    return m;
}
INLINE u64 grp_empty(Grp g) {
    u64 m = 0;
    for (int k = 0; k < GROUP_SZ; k++)
        if (g.p[k] == 0) m |= 1ull << k;
    return m;
}
INLINE bool grp_has_empty(Grp g) { return grp_empty(g) != 0; }
INLINE u64 grp_avail(Grp g) {
    u64 m = 0;
    for (int k = 0; k < GROUP_SZ; k++)
        if ((g.p[k] & 0x80000000u) == 0) m |= 1ull << k;
    return m;
}
#endif

// --- finding ---

INLINE i64 find_small(Map *m, u64 k, u64 h, int how) {
    u64 x = (u64)m->used ^ BYTES * small_tag(h); // a byte of 0 where the tag is the same (a few others are found too)
    for (x = (x - BYTES) & ~x & BYTES << 7; x; x &= x - 1) {
        i64 i = __builtin_ctzll(x) >> 3;
        if (i < m->n && same_key(m, i, k, how)) return i;
    }
    return -1;
}

INLINE i64 find_ro(Map *m, u64 k, u64 h, int how) {
    u32 *idx = m->idx;
    u64 isz = (u64)m->isize;
    if (UNLIKELY(isz == 0)) return find_small(m, k, h, how);
    u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
    u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 i = idx[g + j] ^ tag;
            if (LIKELY(same_key(m, i, k, how))) return i;
            hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
        }
        if (LIKELY(grp_has_empty(grp))) return -1;
    }
}

// find_slot returns the entry number (and its slot in *slot), or -1.
INLINE i64 find_slot(Map *m, u64 k, u64 h, int how, u64 *slot) {
    u32 *idx = m->idx;
    u64 isz = (u64)m->isize;
    if (UNLIKELY(isz == 0)) return find_small(m, k, h, how);
    u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
    u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 i = idx[g + j] ^ tag;
            if (LIKELY(same_key(m, i, k, how))) {
                *slot = g + j;
                return i;
            }
            hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
        }
        if (LIKELY(grp_has_empty(grp))) return -1;
    }
}

// find_rw returns the entry number (and its slot), or -1 with *slot set to the earliest tombstone or empty slot.
INLINE i64 find_rw(Map *m, u64 k, u64 h, int how, u64 *slot) {
    u32 *idx = m->idx;
    u64 isz = (u64)m->isize;
    if (UNLIKELY(isz == 0)) return find_small(m, k, h, how);
    u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
    u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    u64 first_avail = ~(u64)0;
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 i = idx[g + j] ^ tag;
            if (LIKELY(same_key(m, i, k, how))) {
                *slot = g + j;
                return i;
            }
            hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
        }
        if (UNLIKELY(m->used > m->count) && first_avail == ~(u64)0) {
            u64 av = grp_avail(grp);
            if (av) first_avail = g + ((u64)__builtin_ctzll(av) >> GRP_SHIFT);
        }
        u64 em = grp_empty(grp);
        if (LIKELY(em != 0)) {
            *slot = first_avail != ~(u64)0 ? first_avail : g + ((u64)__builtin_ctzll(em) >> GRP_SHIFT);
            return -1;
        }
    }
}

INLINE void put_slot(Map *m, u64 h, i64 i) { // the first slot without an entry gets entry i
    u32 isize = (u32)m->isize, mask = isize - 1, tag = slot_tag(h, mask);
    u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    u32 *idx = m->idx;
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        u64 av = grp_avail(grp_load(idx + g));
        if (LIKELY(av != 0)) {
            u64 p = g + ((u64)__builtin_ctzll(av) >> GRP_SHIFT);
            m->used += (idx[p] == 0);
            idx[p] = tag | (u32)i;
            return;
        }
    }
}

INLINE void put_slot_fresh(u32 *idx, u32 mask, u64 gmask, u64 h, i64 i) {
    u32 tag = slot_tag(h, mask);
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        u64 em = grp_empty(grp_load(idx + g));
        if (LIKELY(em != 0)) {
            idx[g + ((u64)__builtin_ctzll(em) >> GRP_SHIFT)] = tag | (u32)i;
            return;
        }
    }
}

NOINLINE i64 lookup_other(Map *m, u64 k) {
    if (m->how == WORDS) return find_ro(m, k, hash_words((u64 *)k, m->kd->n), WORDS);
    return find_ro(m, k, hash_value(m->kd, k), OTHER);
}

NOINLINE i64 map_has_str_cold(Map *m, u64 k) { return find_ro(m, k, hash_str((Str *)k), STR) >= 0; }
NOINLINE i64 map_has_other(Map *m, u64 k) { return lookup_other(m, k) >= 0; }
NOINLINE i64 map_has_word_small(Map *m, u64 k, u64 h) { return find_small(m, k, h, WORD) >= 0; }

NOINLINE i64 map_has_str(Map *m, u64 k) {
    Str *s = (Str *)k;
    i64 len = s->len;
    u64 isz = (u64)m->isize;
    if (UNLIKELY(len > 16 || isz == 0)) return map_has_str_cold(m, k);
    u64 a, b, h = load_str_short(s->p, len, &a, &b);
    u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
    u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    u32 *idx = m->idx;
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 i = idx[g + j] ^ tag;
            if (LIKELY(same_str_ab((Str *)m->es[(u64)i << m->pair], a, b, len))) return 1;
            hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
        }
        if (LIKELY(grp_has_empty(grp))) return 0;
    }
}

i64 map_has(Map *m, u64 k) {
    u8 how = m->how;
    if (LIKELY(how == WORD)) {
        u64 h = hash_word(k);
        u64 isz = (u64)m->isize;
        if (UNLIKELY(isz == 0)) return map_has_word_small(m, k, h);
        u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
        u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
        u32 *idx = m->idx;
        u64 *es = m->es;
        u8 pair = m->pair;
        for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
            Grp grp = grp_load(idx + g);
            u64 hit = grp_match(grp, tag, isize);
            while (hit) {
                u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
                u32 i = idx[g + j] ^ tag;
                if (LIKELY(es[(u64)i << pair] == k)) return 1;
                hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
            }
            if (LIKELY(grp_has_empty(grp))) return 0;
        }
    }
    if (LIKELY(how == STR)) return map_has_str(m, k);
    return map_has_other(m, k);
}

NOINLINE u64 *map_find_str_cold(Map *m, u64 k) {
    i64 i = find_ro(m, k, hash_str((Str *)k), STR);
    m->last = (u32)i;
    return i < 0 ? 0 : entry(m, i) + m->pair;
}
NOINLINE u64 *map_find_str(Map *m, u64 k) {
    Str *s = (Str *)k;
    i64 len = s->len;
    u64 isz = (u64)m->isize;
    if (UNLIKELY(len > 16 || isz == 0 || !m->pair)) return map_find_str_cold(m, k);
    u64 a, b, h = load_str_short(s->p, len, &a, &b);
    u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
    u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    u32 *idx = m->idx;
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 i = idx[g + j] ^ tag;
            u64 *e = m->es + ((u64)i << 1);
            if (LIKELY(same_str_ab((Str *)e[0], a, b, len))) {
                m->last = i;
                return e + 1;
            }
            hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
        }
        if (LIKELY(grp_has_empty(grp))) {
            m->last = NONE;
            return 0;
        }
    }
}
NOINLINE u64 *map_find_other(Map *m, u64 k) {
    i64 i = lookup_other(m, k);
    m->last = (u32)i;
    return i < 0 ? 0 : entry(m, i) + m->pair;
}
NOINLINE u64 *map_find_word_cold(Map *m, u64 k) {
    i64 i = find_ro(m, k, hash_word(k), WORD);
    m->last = (u32)i;
    return i < 0 ? 0 : entry(m, i) + m->pair;
}

// map_find returns the address of the value of the key, or 0.
u64 *map_find(Map *m, u64 k) {
    u8 how = m->how;
    if (LIKELY(how == WORD)) {
        u64 isz = (u64)m->isize;
        if (UNLIKELY(isz == 0 || !m->pair)) return map_find_word_cold(m, k);
        u64 h = hash_word(k);
        u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
        u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
        u32 *idx = m->idx;
        u64 *es = m->es;
        for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
            Grp grp = grp_load(idx + g);
            u64 hit = grp_match(grp, tag, isize);
            while (hit) {
                u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
                u32 i = idx[g + j] ^ tag;
                u64 *e = es + ((u64)i << 1);
                if (LIKELY(e[0] == k)) {
                    m->last = i;
                    return e + 1;
                }
                hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
            }
            if (LIKELY(grp_has_empty(grp))) {
                m->last = NONE;
                return 0;
            }
        }
    }
    if (LIKELY(how == STR)) return map_find_str(m, k);
    return map_find_other(m, k);
}

NOINLINE u64 map_getOr_str_cold(Map *m, u64 k, u64 d) {
    i64 i = find_ro(m, k, hash_str((Str *)k), STR);
    m->last = (u32)i;
    return i < 0 ? d : entry(m, i)[m->pair];
}
NOINLINE u64 map_getOr_str(Map *m, u64 k, u64 d) {
    Str *s = (Str *)k;
    i64 len = s->len;
    u64 isz = (u64)m->isize;
    if (UNLIKELY(len > 16 || isz == 0 || !m->pair)) return map_getOr_str_cold(m, k, d);
    u64 a, b, h = load_str_short(s->p, len, &a, &b);
    u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
    u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    u32 *idx = m->idx;
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 i = idx[g + j] ^ tag;
            u64 *e = m->es + ((u64)i << 1);
            if (LIKELY(same_str_ab((Str *)e[0], a, b, len))) {
                m->last = i;
                return e[1];
            }
            hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
        }
        if (LIKELY(grp_has_empty(grp))) {
            m->last = NONE;
            return d;
        }
    }
}
NOINLINE u64 map_getOr_other(Map *m, u64 k, u64 d) {
    i64 i = lookup_other(m, k);
    m->last = (u32)i;
    return i < 0 ? d : entry(m, i)[m->pair];
}
NOINLINE u64 map_getOr_word_cold(Map *m, u64 k, u64 d) {
    i64 i = find_ro(m, k, hash_word(k), WORD);
    m->last = (u32)i;
    return i < 0 ? d : entry(m, i)[m->pair];
}

u64 map_getOr(Map *m, u64 k, u64 d) {
    u8 how = m->how;
    if (LIKELY(how == WORD)) {
        u64 isz = (u64)m->isize;
        if (UNLIKELY(isz == 0 || !m->pair)) return map_getOr_word_cold(m, k, d);
        u64 h = hash_word(k);
        u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
        u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
        u32 *idx = m->idx;
        u64 *es = m->es;
        for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
            Grp grp = grp_load(idx + g);
            u64 hit = grp_match(grp, tag, isize);
            if (LIKELY(hit != 0)) {
                u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
                u32 i = idx[g + j] ^ tag;
                u64 *e = es + ((u64)i << 1);
                if (LIKELY(e[0] == k)) {
                    m->last = i;
                    return e[1];
                }
                hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
                while (hit) {
                    j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
                    i = idx[g + j] ^ tag;
                    e = es + ((u64)i << 1);
                    if (e[0] == k) {
                        m->last = i;
                        return e[1];
                    }
                    hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
                }
            }
            if (LIKELY(grp_has_empty(grp))) {
                m->last = NONE;
                return d;
            }
        }
    }
    if (LIKELY(how == STR)) return map_getOr_str(m, k, d);
    return map_getOr_other(m, k, d);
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

NOINLINE _Noreturn void map_at_fail(Map *m, u64 k) {
    failf("key %s is not in the map", key_text(m->kd, k, true));
}

NOINLINE u64 map_at_str_cold(Map *m, u64 k) {
    i64 i = find_ro(m, k, hash_str((Str *)k), STR);
    m->last = (u32)i;
    if (UNLIKELY(i < 0)) map_at_fail(m, k);
    return entry(m, i)[m->pair];
}
NOINLINE u64 map_at_str(Map *m, u64 k) {
    Str *s = (Str *)k;
    i64 len = s->len;
    u64 isz = (u64)m->isize;
    if (UNLIKELY(len > 16 || isz == 0 || !m->pair)) return map_at_str_cold(m, k);
    u64 a, b, h = load_str_short(s->p, len, &a, &b);
    u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
    u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    u32 *idx = m->idx;
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 i = idx[g + j] ^ tag;
            u64 *e = m->es + ((u64)i << 1);
            if (LIKELY(same_str_ab((Str *)e[0], a, b, len))) {
                m->last = i;
                return e[1];
            }
            hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
        }
        if (LIKELY(grp_has_empty(grp))) {
            m->last = NONE;
            map_at_fail(m, k);
        }
    }
}
NOINLINE u64 map_at_other(Map *m, u64 k) {
    i64 i = lookup_other(m, k);
    m->last = (u32)i;
    if (UNLIKELY(i < 0)) map_at_fail(m, k);
    return entry(m, i)[m->pair];
}
NOINLINE u64 map_at_word_cold(Map *m, u64 k) {
    i64 i = find_ro(m, k, hash_word(k), WORD);
    m->last = (u32)i;
    if (UNLIKELY(i < 0)) map_at_fail(m, k);
    return entry(m, i)[m->pair];
}

u64 map_at(Map *m, u64 k) {
    u8 how = m->how;
    if (LIKELY(how == WORD)) {
        u64 isz = (u64)m->isize;
        if (UNLIKELY(isz == 0 || !m->pair)) return map_at_word_cold(m, k);
        u64 h = hash_word(k);
        u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
        u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
        u32 *idx = m->idx;
        u64 *es = m->es;
        for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
            Grp grp = grp_load(idx + g);
            u64 hit = grp_match(grp, tag, isize);
            while (hit) {
                u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
                u32 i = idx[g + j] ^ tag;
                u64 *e = es + ((u64)i << 1);
                if (LIKELY(e[0] == k)) {
                    m->last = i;
                    return e[1];
                }
                hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
            }
            if (LIKELY(grp_has_empty(grp))) {
                m->last = NONE;
                map_at_fail(m, k);
            }
        }
    }
    if (LIKELY(how == STR)) return map_at_str(m, k);
    return map_at_other(m, k);
}

// --- adding ---

static i64 index_size(i64 n) { // slots for n entries, so that some can come before the next time
    if (n < SMALL) return 0;
    i64 size = 4 * SMALL;
    while (size < n * 2 + n / 4 + 2) size *= 2;
    return size;
}

// fill_index puts the entries there are into an empty index, or makes the tags of a small map.
static void fill_index(Map *m) {
    u32 *idx = m->idx;
    i64 size = m->isize;
    m->used = 0;
    u8 how = m->how;
    if (size) {
        u32 mask = (u32)(size - 1);
        u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
        if (how == WORD && !m->dead) {
            u64 *es = m->es;
            u8 pair = m->pair;
            for (i64 i = 0; i < m->n; i++) put_slot_fresh(idx, mask, gmask, hash_word(es[i << pair]), i);
            m->used = m->count;
            return;
        }
        if (how == STR && !m->dead) {
            u64 *es = m->es;
            u8 pair = m->pair;
            for (i64 i = 0; i < m->n; i++) put_slot_fresh(idx, mask, gmask, hash_str((Str *)es[i << pair]), i);
            m->used = m->count;
            return;
        }
        EACH(m, i) put_slot_fresh(idx, mask, gmask, hash_key(m, *entry(m, i), how), i);
        m->used = m->count;
    } else {
        EACH(m, i) m->used |= (i64)(small_tag(hash_key(m, *entry(m, i), how)) << 8 * i);
    }
}

// reindex makes the tags or the index anew for the entries there are and at least one more.
static void reindex(Map *m) {
    i64 size = index_size(m->n);
    if (size > (i64)1 << 31) failc("out of memory");
    if (size && size == m->isize) memset(m->idx, 0, size * 4);
    else {
        u32 *idx = size ? rt_alloc(size * 4, ATOMIC) : 0; // this can fail, and the map stays as it was
        if (m->isize) rt_free(m->idx, m->isize * 4);
        m->idx = idx;
    }
    m->isize = size;
    fill_index(m);
}

static void grow(Map *m) {
    i64 cap = m->cap ? m->cap * 2 : 4;
    u64 *es = rt_alloc(cap * 8 << m->pair, m->kkind && (!m->pair || m->vkind)), *dead = 0;
    if (m->dead) dead = rt_alloc((cap + 63) / 64 * 8, ATOMIC);
    if (m->n) memcpy(es, m->es, m->n * 8 << m->pair);
    if (m->dead) memcpy(dead, m->dead, (m->n + 63) / 64 * 8);
    if (m->cap) rt_free(m->es, m->cap * 8 << m->pair);
    m->es = es, m->cap = cap, m->dead = dead;
}

// add_set appends an entry for a key that is not there, whose search chose slot, and stores v if pair.
NOINLINE void add_set(Map *m, u64 k, u64 v, u64 h, u64 slot) {
    if (m->how == STR) k = (u64)text_own((Str *)k); // it may lie in a frame: escape.h
    if (m->n == m->cap) grow(m);
    i64 i = m->n;
    if (m->isize == 0 && i < SMALL) {
        m->used |= (i64)(small_tag(h) << 8 * i);
    } else if (m->isize == 0 || ((m->used > i ? m->used : i) + 1) * 2 > m->isize) {
        reindex(m);
        if (m->isize) put_slot(m, h, i);
        else m->used |= (i64)(small_tag(h) << 8 * i);
    } else {
        u32 mask = (u32)(m->isize - 1);
        m->used += (m->idx[slot] == 0);
        m->idx[slot] = slot_tag(h, mask) | (u32)i;
    }
    m->n++, m->count++;
    u64 *e = entry(m, i);
    *e = k;
    if (m->pair) e[1] = v;
}

NOINLINE void set_word_cold(Map *m, u64 k, u64 v, u64 h) {
    i64 i = find_small(m, k, h, WORD);
    if (i >= 0) {
        if (m->pair) entry(m, i)[1] = v;
        return;
    }
    add_set(m, k, v, h, 0);
}

NOINLINE void set_word_tomb(Map *m, u64 k, u64 v, u64 h) {
    u64 slot = 0;
    i64 i = find_rw(m, k, h, WORD, &slot);
    if (i >= 0) {
        if (m->pair) entry(m, i)[1] = v;
        return;
    }
    add_set(m, k, v, h, slot);
}

NOINLINE void set_word(Map *m, u64 k, u64 v) {
    u64 h = hash_word(k);
    u64 isz = (u64)m->isize;
    if (UNLIKELY(isz == 0)) { set_word_cold(m, k, v, h); return; }
    if (UNLIKELY(m->used > m->count)) { set_word_tomb(m, k, v, h); return; }
    u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
    u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    u32 *idx = m->idx;
    u64 *es = m->es;
    u8 pair = m->pair;
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 i = idx[g + j] ^ tag;
            u64 *e = es + ((u64)i << pair);
            if (LIKELY(e[0] == k)) {
                if (pair) e[1] = v;
                return;
            }
            hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
        }
        u64 em = grp_empty(grp);
        if (LIKELY(em != 0)) {
            add_set(m, k, v, h, g + ((u64)__builtin_ctzll(em) >> GRP_SHIFT));
            return;
        }
    }
}

NOINLINE void set_str_cold(Map *m, u64 k, u64 v) {
    u64 slot = 0, h = hash_str((Str *)k);
    i64 i = find_rw(m, k, h, STR, &slot);
    if (i >= 0) {
        if (m->pair) entry(m, i)[1] = v;
        return;
    }
    add_set(m, k, v, h, slot);
}

NOINLINE void set_str(Map *m, u64 k, u64 v) {
    Str *s = (Str *)k;
    i64 len = s->len;
    u64 isz = (u64)m->isize;
    if (UNLIKELY(len > 16 || isz == 0 || m->used > m->count)) { set_str_cold(m, k, v); return; }
    u64 a, b, h = load_str_short(s->p, len, &a, &b);
    u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
    u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    u32 *idx = m->idx;
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 i = idx[g + j] ^ tag;
            u8 pair = m->pair;
            u64 *e = m->es + ((u64)i << pair);
            if (LIKELY(same_str_ab((Str *)e[0], a, b, len))) {
                if (pair) e[1] = v;
                return;
            }
            hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
        }
        u64 em = grp_empty(grp);
        if (LIKELY(em != 0)) {
            add_set(m, k, v, h, g + ((u64)__builtin_ctzll(em) >> GRP_SHIFT));
            return;
        }
    }
}

NOINLINE void set_other(Map *m, u64 k, u64 v) {
    u64 slot = 0;
    int how = m->how;
    u64 h = how == WORDS ? hash_words((u64 *)k, m->kd->n) : hash_value(m->kd, k);
    i64 i = find_rw(m, k, h, how, &slot);
    if (i >= 0) {
        if (m->pair) entry(m, i)[1] = v;
        return;
    }
    add_set(m, k, v, h, slot);
}

static inline void set_any(Map *m, u64 k, u64 v) {
    u8 how = m->how;
    if (LIKELY(how == WORD)) set_word(m, k, v);
    else if (LIKELY(how == STR)) set_str(m, k, v);
    else set_other(m, k, v);
}

NOINLINE void map_set_other(Map *m, u64 k, u64 v) {
    if (m->last < m->n) {
        if (m->pair && same_key(m, m->last, k, m->how)) {
            entry(m, m->last)[1] = v;
            return;
        }
        m->last = NONE;
    }
    if (m->cap == 0) m->pair = 1;
    set_other(m, k, v);
}

void map_set(Map *m, u64 k, u64 v) {
    u8 how = m->how;
    u32 last = m->last;
    if (LIKELY(how == WORD)) {
        if ((i64)last < m->n) { // the entry of the same key, as a rule; if not, it is not tried again
            if (LIKELY(m->pair)) {
                u64 *e = m->es + ((u64)last << 1);
                if (LIKELY(*e == k)) {
                    e[1] = v;
                    return;
                }
            }
            m->last = NONE;
        }
        if (UNLIKELY(m->cap == 0)) m->pair = 1;
        set_word(m, k, v);
        return;
    }
    if (LIKELY(how == STR)) {
        if ((i64)last < m->n) {
            if (LIKELY(m->pair)) {
                u64 *e = m->es + ((u64)last << 1);
                if (LIKELY(same_str((Str *)*e, (Str *)k))) {
                    e[1] = v;
                    return;
                }
            }
            m->last = NONE;
        }
        if (UNLIKELY(m->cap == 0)) m->pair = 1;
        set_str(m, k, v);
        return;
    }
    map_set_other(m, k, v);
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
    i64 count = m->count - 1, cap = count + count / 2 + 1, size = index_size(count), n = 0;
    u64 *es = m->es;
    if (cap < m->cap / 4) es = rt_alloc(cap * 8 << m->pair, m->kkind && (!m->pair || m->vkind));
    else cap = m->cap;
    u32 *idx = size == 0 ? 0 : size == m->isize ? m->idx : rt_alloc(size * 4, ATOMIC);
    m->dead[gone >> 6] |= (u64)1 << (gone & 63);
    EACH(m, i) {
        u64 *e = entry(m, i);
        es[n << m->pair] = e[0];
        if (m->pair) es[2 * n + 1] = e[1];
        n++;
    }
    if (es == m->es) memset(es + (n << m->pair), 0, (m->n - n) * 8 << m->pair);
    if (idx && idx == m->idx) memset(idx, 0, size * 4);
    m->es = es, m->count = m->n = n, m->cap = cap, m->dead = 0, m->last = NONE;
    m->idx = idx, m->isize = size;
    fill_index(m);
}

NOINLINE i64 find_slot_str(Map *m, u64 k, u64 *slot) {
    Str *s = (Str *)k;
    i64 len = s->len;
    u64 isz = (u64)m->isize;
    if (UNLIKELY(len > 16 || isz == 0)) return find_slot(m, k, hash_str(s), STR, slot);
    u64 a, b, h = load_str_short(s->p, len, &a, &b);
    u32 isize = (u32)isz, mask = isize - 1, tag = slot_tag(h, mask);
    u64 gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    u32 *idx = m->idx;
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 i = idx[g + j] ^ tag;
            if (LIKELY(same_str_ab((Str *)m->es[(u64)i << m->pair], a, b, len))) {
                *slot = g + j;
                return i;
            }
            hit &= ~(GRP_LANE_MASK << (j << GRP_SHIFT));
        }
        if (LIKELY(grp_has_empty(grp))) return -1;
    }
}

NOINLINE i64 find_slot_other(Map *m, u64 k, u64 *slot) {
    int how = m->how;
    return find_slot(m, k, hash_key(m, k, how), how, slot);
}

NOINLINE void need_dead(Map *m) { m->dead = rt_alloc((m->cap + 63) / 64 * 8, ATOMIC); }

// cut removes the entry of k and puts its value in *v; it returns false if there is none.
static bool cut(Map *m, u64 k, u64 *v) {
    u64 slot = 0;
    u8 how = m->how;
    i64 i;
    if (LIKELY(how == WORD)) i = find_slot(m, k, hash_word(k), WORD, &slot);
    else if (LIKELY(how == STR)) i = find_slot_str(m, k, &slot);
    else i = find_slot_other(m, k, &slot);
    if (UNLIKELY(i < 0)) return false;
    u64 *e = entry(m, i);
    *v = e[m->pair];
    if (i != m->n - 1) { // whatever needs memory comes before anything changes
        if (UNLIKELY(!m->dead)) need_dead(m);
        if (m->n > 16 && m->count - 1 < m->n / 2) { // when rt.go does it
            squeeze(m, i);
            return true;
        }
        m->dead[i >> 6] |= (u64)1 << (i & 63);
    } else {
        m->n--;
    }
    e[0] = e[m->pair] = 0;
    if (m->isize) m->idx[slot] = 1;
    else m->used &= ~(i64)((u64)0xff << 8 * i);
    m->count--, m->last = NONE;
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
    m->count = m->n = m->cap = m->isize = m->used = 0;
    m->es = 0, m->idx = 0, m->dead = 0, m->last = NONE;
}

// --- going over all entries ---

// map_next returns the number of the first entry from i on, or -1 at the end. n is the size of the map when the loop began.
i64 map_next(Map *m, i64 i, i64 n) {
    if (m->count != n) failc("the map or set changed size during the loop (loop over a copy: list(m))");
    i = live(m, i);
    return i < m->n ? i : -1;
}

u64 map_key(Map *m, i64 i) { return *entry(m, i); }
u64 map_val(Map *m, i64 i) { return entry(m, i)[m->pair]; }

List *map_keys(Map *m) {
    if (m->kd->kind == K_BOOL) {
        List *l = list_new(m->count, 1, m->kkind);
        u8 *d = l->data;
        EACH(m, i) *d++ = (u8)*entry(m, i);
        return l;
    }
    List *l = list_new(m->count, 8, m->kkind);
    u64 *d = l->data;
    EACH(m, i) *d++ = *entry(m, i);
    return l;
}

List *map_values(Map *m, i64 esz) {
    List *l = list_new(m->count, esz, m->vkind);
    if (esz == 1) { u8 *d = l->data; EACH(m, i) *d++ = (u8)entry(m, i)[m->pair]; }
    else { u64 *d = l->data; EACH(m, i) *d++ = entry(m, i)[m->pair]; }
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

void set_add(Map *s, u64 x);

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
    if (m->dead) {
        EACH(m, i) set_any(r, *entry(m, i), entry(m, i)[m->pair]);
    } else if (m->n) {
        r->es = rt_alloc(m->n * 8 << m->pair, m->kkind && (!m->pair || m->vkind));
        memcpy(r->es, m->es, m->n * 8 << m->pair);
        if (m->isize) {
            r->idx = rt_alloc(m->isize * 4, ATOMIC);
            memcpy(r->idx, m->idx, m->isize * 4);
        }
        r->count = r->n = r->cap = m->n, r->isize = m->isize, r->used = m->used;
    }
    return r;
}

// For values in tables (pack.c): map_pack writes the map as one block of map_packed(m) bytes: this struct, the entries
// that are not removed, the index. Its pointers are right for a block at out. Nothing is allocated.
u64 map_packed(Map *m) {
    if (m->count == 0) return sizeof(Map);
    return sizeof(Map) + (m->count * 8 << m->pair) + (m->dead ? index_size(m->count) : m->isize) * 4;
}

void map_pack(Map *m, u8 *out) {
    Map *r = (Map *)out;
    *r = *m;
    r->n = r->cap = m->count, r->dead = 0, r->last = NONE;
    if (r->n == 0) { // no index stays from the entries there were: pack.c does not look for one
        r->es = 0, r->idx = 0, r->isize = r->used = 0;
        return;
    }
    r->es = (u64 *)(r + 1);
    if (m->dead) {
        i64 n = 0;
        EACH(m, i) {
            u64 *e = entry(m, i), *to = entry(r, n++);
            to[0] = e[0];
            if (m->pair) to[1] = e[1];
        }
        r->isize = index_size(r->n);
        r->idx = r->isize ? (u32 *)(r->es + (r->n << r->pair)) : 0;
        if (r->isize) memset(r->idx, 0, r->isize * 4);
        fill_index(r);
        return;
    }
    if (r->n) memcpy(r->es, m->es, r->n * 8 << r->pair);
    r->idx = r->isize ? (u32 *)(r->es + (r->n << r->pair)) : 0;
    if (r->isize) memcpy(r->idx, m->idx, r->isize * 4);
}

// Gives the entries of a map without removed ones the places that they had among n, where dead has a bit for every removed one.
// If there is no memory for it, nothing has changed.
void map_spread(Map *m, const u64 *dead, i64 n) {
    u64 *es = rt_alloc(n * 8 << m->pair, m->kkind && (!m->pair || m->vkind)), *bits = rt_alloc((n + 63) / 64 * 8, ATOMIC);
    i64 size = index_size(n); // (it had an index of this size once)
    u32 *idx = size ? rt_alloc(size * 4, ATOMIC) : 0;
    memcpy(bits, dead, (n + 63) / 64 * 8);
    for (i64 i = 0, from = 0; i < n; i++)
        if (!(dead[i >> 6] >> (i & 63) & 1)) memcpy(&es[i << m->pair], entry(m, from++), 8 << m->pair);
    m->es = es, m->dead = bits, m->n = m->cap = n, m->last = NONE;
    m->idx = idx, m->isize = size;
    fill_index(m);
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
    if (s->cap == 0) s->pair = 0;
    set_any(s, x, 0);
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
