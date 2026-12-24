// Maps and sets: they keep the order of insertion. A set is a map without values.
//
// The entries are an array in that order: key, value, key, value, ... or only keys in a set. If a key is more than a word
// (a text, a tuple, a float), every entry has a code too, a word made of the key: a text of up to 7 bytes itself, with its
// length, and of all others 56 bits of the hash. The codes stand in front of the entries, from there backwards: es[-1] is
// the code of entry 0. So a text of up to 7 bytes is found, and any key is given a new place, without reading the keys.
//
// Up to 8 entries have no index: a word in the head has a tag of 7 bits for each of them, compared all at once. So a small
// map is a head of four words (map.h) and one block with its entries. One that never had more than one entry has it in the
// head, without a code, and no block at all.
// More have an index: an open table of 4-byte slots, at most half full. A slot is 0 (empty), 1 (removed), or has the number
// of an entry and above it bits of the hash. The hash of a key names 8 slots, and nearly every entry is in one of them; else
// it is in the next 8 (quadratic steps). A search compares 8 slots at once (NEON, SSE2): so there is no branch in it that the
// processor cannot guess.
//
// Nothing here may show in what a program does: the order is that of the entries, whatever the hash. Searching changes
// nothing in a map.
#include "desc.h"
#include "escape.h"
#include "map.h"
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

// Of a map with an index, a large one, the block of the entries holds more: two words in front of the first entry, so the codes
// begin that much further down, and behind the last one a bit for every entry, set if it is removed.
typedef struct Room {
    u32 cap;  // room for so many entries
    u32 end;  // so many places can be taken for sure before the entries or the index need more room (set_room)
    u32 dead; // slots of the index whose entry was removed
    u32 bits; // so many words behind the first entry are the bits of the removed ones
} Room;
enum { ROOM_WORDS = 2 };
#define ROOM(es) ((Room *)((es) - ROOM_WORDS))
#define BITS(es) ((es) + ROOM(es)->bits)
#define CODE(es, i, large) (es)[-1 - ((large) ? ROOM_WORDS : 0) - (i64)(i)] // (signed: below es, not far above it)

// how a map hashes and compares its keys: an int, bool or enum by its word, a str, a tuple of up to 7 such words and texts
// (FIELDS and a bit for every field that is a text; PAIR for two words), and all others by their description. SHORT is a str of
// up to 7 bytes.
enum { WORD, STR, OTHER, SHORT, PAIR, FIELDS = 0x80 };
enum { SMALL = 16 };   // so many entries have no index
enum { SECOND = 4 };   // room for so many comes with the second one, if there is not one in the frame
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

INLINE const u64 *seeds(void) {
    const u64 *s = seed;
    __asm__("" : "+r"(s)); // its address once, both words with one instruction (on both processors, or release/rt_inline.py takes no map_find)
    return s;
}
INLINE u64 hash_word(u64 x) {
    const u64 *s = seeds();
    u64 s0 = s[0], s1 = s[1];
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
    const u64 *s = seeds();
    u64 s0 = s[0], s1 = s[1];
    return mum(mum(load8(p) ^ s1, load8(p + n - 8) ^ s0) ^ (u64)n, s1);
}

INLINE u64 code_str(Str *s) {
    i64 n = s->len;
    return LIKELY(n < 8) ? short_code(s->p, n) : long_code(hash_long(s->p, n));
}
INLINE u64 long_hash(u64 c) { return c >> 32 | c << 32; } // the byte 0xff is where a slot has the number of the entry
INLINE u64 code_hash(u64 c) { return is_long(c) ? long_hash(c) : hash_word(c); }

// rt_hash is the same for values that are equal by rt_eq.
static u64 nans; // a NaN is never found again, so each gets a place of its own instead of all the same: whoever adds a key counts on

static u64 hash_value(Desc *d, u64 v) {
    switch (d->kind) {
    case K_FLOAT:
        if (bits_float(v) != bits_float(v)) return hash_word(nans);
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

void hash_seed(void) { // before other processes are forked that look at the same tables
    if (!seed[1]) make_seed();
}

u64 rt_hash(Desc *d, u64 v) {
    nans++;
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
INLINE int fields_of(Map *m) { // `how` of a map whose keys are tuples of words and texts, but not of two words
    int how = m->how;
    if (how < FIELDS) __builtin_unreachable();
    return how;
}
INLINE u64 code_pair(u64 k) { return long_code(hash_fields((u64 *)k, 2, FIELDS)); }
INLINE u64 code_other(Map *m, u64 k, int how) { // FIELDS, PAIR or OTHER
    if (how == PAIR) return code_pair(k);
    Desc *d = map_kd(m);
    i64 n = d->n;
    return long_code(how == OTHER ? hash_value(d, k) : n == 2 ? hash_fields((u64 *)k, 2, how) : hash_tuple((u64 *)k, n, how));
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

INLINE bool is_large(Map *m) { return m->rest & MAP_LARGE; }
INLINE bool is_one(Map *m) { return m->rest & MAP_ONE; }
INLINE bool is_far(Map *m) { return m->rest & MAP_FAR; }
INLINE int pair_of(Map *m) { return m->more & MAP_PAIR; } // 1 if entries have values (decided by the first one)
INLINE u64 *entry(Map *m, i64 i) { return map_entries(m) + (i << pair_of(m)); }
INLINE bool coded(Map *m) { return m->how != WORD; }
INLINE u32 slots_of(Map *m) { return 1u << (m->rest >> 59); } // of a large map
INLINE i64 cap_of(Map *m) { return is_large(m) ? ROOM(m->es)->cap : (i64)(m->rest >> 59); }

INLINE u64 *tags_at(Map *m, i64 i) { return (is_far(m) ? m->far : &m->tags) + (i >> 3); } // of a small map: the word with that of entry i

// same_as says whether two keys are the same: how is WORD, FIELDS, PAIR or OTHER.
INLINE bool same_as(Map *m, u64 a, u64 b, int how) {
    if (how == WORD) return a == b;
    if (how == PAIR) return ((u64 *)a)[0] == ((u64 *)b)[0] && ((u64 *)a)[1] == ((u64 *)b)[1];
    Desc *d = map_kd(m);
    i64 n = d->n;
    if (how == OTHER) return same_value(d, a, b); // a NaN equals nothing, as in Go
    return n == 2 ? same_fields((u64 *)a, (u64 *)b, 2, how) : same_tuple((u64 *)a, (u64 *)b, n, how);
}
// live_from returns the number of the first entry from i on that is not removed, or the number of all or more at the end.
INLINE i64 live_from(Map *m, i64 i) {
    i64 n = map_places(m);
    if (i >= n) return i;
    u64 *w = is_large(m) ? BITS(m->es) : tags_at(m, 0), x;
    if (is_large(m)) {
        while (UNLIKELY(!(x = ~w[i >> 6] >> (i & 63))))
            if ((i = (i | 63) + 1) >= n) return i;
        return i + __builtin_ctzll(x);
    }
    while (UNLIKELY(!(x = w[i >> 3] >> 8 * (i & 7))))
        if ((i = (i | 7) + 1) >= n) return i;
    return i + (__builtin_ctzll(x) >> 3);
}
NOINLINE i64 live_after(Map *m, i64 i) { return live_from(m, i); }
INLINE i64 live(Map *m, i64 i) { return LIKELY(!m->gone) ? i : live_after(m, i); }
#define EACH(m, i) for (i64 i = live(m, 0), places_ = map_places(m); i < places_; i = live(m, i + 1))
bool map_is_gone(Map *m, i64 i) { return m->gone && live_after(m, i) != i; }

// --- the block of the entries ---

INLINE i64 words_of(Map *m) { return 1 + pair_of(m) + coded(m); } // of an entry with its code
INLINE i64 block_bytes(Map *m, i64 cap, bool large) { return 8 * (cap * words_of(m) + (large ? ROOM_WORDS + (cap + 63) / 64 : cap > 8 ? 2 : 0)); }
INLINE u64 *block_of(Map *m) { return m->es - (is_large(m) ? ROOM_WORDS : 0) - (coded(m) ? cap_of(m) : 0); }
static u64 *new_entries(Map *m, i64 cap, bool large) {
    u64 *b = rt_alloc(block_bytes(m, cap, large), map_kkind(m) && (!pair_of(m) || map_vkind(m)));
    if (coded(m)) b += cap;
    if (!large) return b;
    ((Room *)b)->cap = (u32)cap, ((Room *)b)->bits = (u32)(cap << pair_of(m));
    return b + ROOM_WORDS;
}
// set_room says when a large map needs more room: when its entries have none, when half of the slots are not empty (or would not be
// enough for the places). A slot that is used again leaves more room than this says, so make_room calls it once more.
static void set_room(Map *m, u32 dead) {
    Room *r = ROOM(m->es);
    i64 half = slots_of(m) / 2, end = map_places(m) + half - m->count - dead;
    if (end > half) end = half;
    r->dead = dead, r->end = end < r->cap ? (u32)end : r->cap;
}
static void free_entries(Map *m) { rt_free(block_of(m), block_bytes(m, cap_of(m), is_large(m))); }
// The room of a large map is that of 16, 32, 64 ... entries, and of as many more as the block of the heap for them has anyway.
static i64 large_room(Map *m, i64 least) {
    i64 want = 2 * SMALL;
    while (want < least) want *= 2;
    return ((i64)rt_gives(block_bytes(m, want, true)) / 8 - ROOM_WORDS) * 64 / (64 * words_of(m) + 1);
}
INLINE void set_more(Map *m, u64 form, u64 n) { m->rest = (m->rest & ~(31ull << 59 | MAP_LARGE | MAP_ONE | MAP_FAR)) | n << 59 | form; } // n: see `more`
INLINE void set_small(Map *m, u64 *es, i64 cap, u64 tags0, u64 tags1) { // these entries, and their tags
    m->es = es;
    if (cap <= 8) set_more(m, 0, (u64)cap), m->tags = tags0;
    else set_more(m, MAP_FAR, (u64)cap), m->far = es + (cap << pair_of(m)), m->far[0] = tags0, m->far[1] = tags1;
}
INLINE void set_one(Map *m, u64 *e) { // gives a map without entries this one
    m->one[0] = e[0];
    if (pair_of(m)) m->one[1] = e[1];
    set_more(m, MAP_ONE, 1), m->count = 1;
}

// copy_entries copies those that are there, or their places too if they are kept, and says how many places that makes.
static i64 copy_entries(Map *m, u64 *to, bool large, bool places) {
    u64 *es = map_entries(m);
    int pair = pair_of(m);
    if (is_one(m)) {
        memcpy(to, es, 8 << pair);
        if (coded(m)) CODE(to, 0, large) = code_key(m, es[0], m->how);
        return 1;
    }
    bool from = is_large(m);
    if (!m->gone || places) {
        i64 n = map_places(m);
        memcpy(to, es, n * 8 << pair);
        if (coded(m)) memcpy(&CODE(to, n - 1, large), &CODE(es, n - 1, from), n * 8);
        return n;
    }
    i64 n = 0;
    EACH(m, i) {
        to[n << pair] = es[i << pair];
        if (pair) to[2 * n + 1] = es[2 * i + 1];
        if (coded(m)) CODE(to, n, large) = CODE(es, i, from);
        n++;
    }
    return n;
}

INLINE bool is_word(i64 k) { return k == K_INT || k == K_BOOL || k == K_ENUM; } // (an enum key is one object per variant)

static int how_of_tuple(Desc *d) {
    int how = FIELDS;
    for (i64 i = 0; i < d->n; i++) {
        i64 k = d->args[i]->kind;
        if (i == 7 || (k != K_STR && !is_word(k))) return OTHER;
        how |= (k == K_STR) << i;
    }
    return d->n == 2 && how == FIELDS ? PAIR : how;
}

INLINE int how_of(Desc *d) {
    i64 k = d->kind;
    return k == K_STR ? STR : is_word(k) ? WORD : k == K_TUPLE ? how_of_tuple(d) : OTHER;
}

// An empty map. What a program says of its keys and values is known when it is compiled: `bits` are the upper 16 bits of `rest`
// (compiler/ir/obj.zepto: map_bits). The random numbers come with the first entry (add_growing).
Map *map_empty(Desc *kd, u64 bits) {
    Map *m = rt_alloc(sizeof(Map), SCAN);
    m->rest = (u64)kd | bits;
    return m;
}
u64 map_bits(Desc *kd, i64 kkind, i64 vkind) { return (u64)how_of(kd) << 48 | (u64)kkind << 57 | (u64)vkind << 58; }
Map *map_new(Desc *kd, i64 kkind, i64 vkind) { return map_empty(kd, map_bits(kd, kkind, vkind)); }

// --- a few entries ---

// tag_of is 7 bits made of a code (of a word: the word itself), and never 0.
INLINE u64 tag_of(u64 c) { return c * seed[1] >> 57 | 0x80; }
#define BYTES 0x0101010101010101ull

// --- 8 slots at once ---

// A slot in use holds the number of an entry (in the bits of mask) and above it bits of the hash, with bit 31 set.
INLINE u32 slot_tag(u64 h) { return (u32)((h | 1ull << 63) >> 32); } // the bits of mask are to be cleared

#if defined(__aarch64__)
#define GRP_SHIFT 3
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
#define TAG_SHIFT 2
#define TAG_LANE 0xfull
INLINE u64 tags_match(const u64 *p, u8 tag) { // 16 tags at once
    return vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(vreinterpretq_u16_u8(vceqq_u8(vld1q_u8((const u8 *)p), vdupq_n_u8(tag))), 4)), 0);
}
#elif defined(__x86_64__)
#define TAG_SHIFT 0
#define TAG_LANE 1ull
INLINE u64 tags_match(const u64 *p, u8 tag) {
    return (u32)_mm_movemask_epi8(_mm_cmpeq_epi8(_mm_loadu_si128((const __m128i *)p), _mm_set1_epi8((char)tag)));
}
#define GRP_SHIFT 0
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
INLINE bool same_entry(Map *m, u64 *es, i64 i, int pair, u64 k, u64 c, int how, bool large) {
    if (how == SHORT) return CODE(es, i, large) == c;
    if (how == STR) return same_long((Str *)es[i << pair], (Str *)k);
    return same_as(m, es[i << pair], k, how);
}

// how is SHORT or STR for a text from here on, never STR for a short one.
INLINE u64 *scan(Map *m, u64 k, u64 c, int how, int pair) { // of a map without an index
    u64 *es = m->es;
    if (is_far(m)) {
        for (u64 hit = tags_match(m->far, (u8)tag_of(c)); hit;) {
            i64 i = __builtin_ctzll(hit) >> TAG_SHIFT;
            if (LIKELY(same_entry(m, es, i, pair, k, c, how, false))) return value(m, i, pair);
            hit &= ~(TAG_LANE << (i << TAG_SHIFT));
        }
        return 0;
    }
    u64 x = m->tags ^ BYTES * tag_of(c); // a byte of 0 where the tag is the same
    for (u64 hit = (x - BYTES) & ~x & BYTES << 7; hit; hit &= hit - 1) { // (or of 1, above such a one)
        i64 i = __builtin_ctzll(hit) >> 3;
        if (LIKELY(same_entry(m, es, i, pair, k, c, how, false))) return value(m, i, pair);
    }
    return 0;
}

// Of one with an index. If slot is not 0, *slot becomes the number of the slot of the entry found.
INLINE u64 *search_slot(Map *m, u64 k, u64 c, u64 h, int how, int pair, u64 *slot) {
    u32 *idx = m->idx, isize = slots_of(m), mask = isize - 1, tag = slot_tag(h) & ~mask;
    u64 *es = m->es, gmask = isize - GROUP_SZ;
    for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
        Grp grp = grp_load(idx + g);
        u64 hit = grp_match(grp, tag, isize);
        while (hit) {
            u64 j = (u64)__builtin_ctzll(hit) >> GRP_SHIFT;
            u32 x = idx[g + j] ^ tag;
            if (LIKELY(same_entry(m, es, x, pair, k, c, how, true))) {
                if (slot) *slot = g + j;
                return value(m, x, pair);
            }
            u64 low = hit & -hit; // the slot is done
            hit -= (low << (1 << GRP_SHIFT)) - low;
        }
        if (LIKELY(grp_has_empty(grp))) return 0;
    }
}

INLINE u64 *search(Map *m, u64 k, u64 c, u64 h, int how, int pair) { return search_slot(m, k, c, h, how, pair, 0); }

// Of one with its entry in the head.
INLINE u64 *look(Map *m, u64 k, u64 c, int how, int pair) {
    if (!m->count) return 0;
    u64 is = m->one[0];
    Str *a = (Str *)is, *b = (Str *)k;
    bool same = how == SHORT ? a->len == b->len && short_code(a->p, a->len) == c : how == STR ? same_long(a, b) : same_as(m, is, k, how);
    return same ? &m->one[pair] : 0;
}
INLINE u64 *find_slot(Map *m, u64 k, u64 c, int how, int pair, u64 *slot) {
    if (is_large(m)) return search_slot(m, k, c, hash_as(c, how), how, pair, slot);
    return is_one(m) ? look(m, k, c, how, pair) : scan(m, k, c, how, pair);
}
INLINE u64 *find_as(Map *m, u64 k, u64 c, int how, int pair) { return find_slot(m, k, c, how, pair, 0); }

NOINLINE u64 *find_far(Map *m, u64 k) { // a text of more than 16 bytes
    u64 c = long_code(hash_far(((Str *)k)->p, ((Str *)k)->len));
    return find_as(m, k, c, STR, pair_of(m));
}

INLINE u64 *find_text(Map *m, u64 k, int pair, bool large) {
    Str *s = (Str *)k;
    i64 n = s->len;
    if (LIKELY(n < 8)) {
        u64 c = short_code(s->p, n);
        return large ? search(m, k, c, hash_as(c, SHORT), SHORT, pair) : scan(m, k, c, SHORT, pair);
    }
    if (UNLIKELY(n > 16)) return find_far(m, k);
    u64 c = long_code(hash_long(s->p, n));
    return large ? search(m, k, c, hash_as(c, STR), STR, pair) : scan(m, k, c, STR, pair);
}
INLINE u64 *find_str(Map *m, u64 k, int pair) { // which form the map has comes first, for shorter ways
    if (is_large(m)) return find_text(m, k, pair, true);
    if (is_one(m)) return m->count && same_str((Str *)m->one[0], (Str *)k) ? &m->one[pair] : 0; // without a code: often it is the same text
    return find_text(m, k, pair, false);
}

// Those that programs and the functions below call: for a map, for a set, and for the other keys of both.
#define FINDER __attribute__((noinline)) u64 *
#define READS __attribute__((pure)) // it only reads, and never fails: the compiler does not see that (load_over, rt_eq), and that of a program (--release) can use it
FINDER map_find_word(Map *m, u64 k) { return find_as(m, k, k, WORD, 1); }
READS FINDER map_find_str(Map *m, u64 k) { return find_str(m, k, 1); }
FINDER set_find_word(Map *m, u64 k) { return find_as(m, k, k, WORD, 0); }
READS FINDER set_find_str(Map *m, u64 k) { return find_str(m, k, 0); }
FINDER map_find_pair(Map *m, u64 k) { return find_as(m, k, code_pair(k), PAIR, pair_of(m)); }
static READS FINDER find_fields(Map *m, u64 k) {
    int how = fields_of(m);
    return find_as(m, k, code_other(m, k, how), how, pair_of(m));
}
static READS FINDER find_value(Map *m, u64 k) { return find_as(m, k, code_other(m, k, OTHER), OTHER, pair_of(m)); }
READS FINDER map_find_other(Map *m, u64 k) { // (one case for all of them where map_find is in line in programs)
    return m->how == PAIR ? map_find_pair(m, k) : m->how == OTHER ? find_value(m, k) : find_fields(m, k);
}

u64 *map_find(Map *m, u64 k) { // of a map
    u8 how = m->how;
    return LIKELY(how == WORD) ? map_find_word(m, k) : LIKELY(how == STR) ? map_find_str(m, k) : map_find_other(m, k);
}
INLINE u64 *set_find(Map *m, u64 k) {
    u8 how = m->how;
    return LIKELY(how == WORD) ? set_find_word(m, k) : LIKELY(how == STR) ? set_find_str(m, k) : map_find_other(m, k);
}

i64 map_has(Map *m, u64 k) { return (pair_of(m) ? map_find(m, k) : set_find(m, k)) != 0; }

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
    failf("key %s is not in the map", key_text(map_kd(m), k, true));
}

u64 map_at(Map *m, u64 k) {
    u64 *v = map_find(m, k);
    if (UNLIKELY(!v)) map_at_fail(m, k);
    return *v;
}

// --- adding ---

static i64 index_size(i64 n) { // slots for n entries, so that some can come before the next time
    i64 size = 32;
    while (size < n * 2 + n / 4 + 2) size *= 2;
    return size;
}

// put_slot takes the first slot of the hash if it is free, or the first free one, and says whether that had an entry once.
INLINE bool put_slot(u32 *idx, u32 mask, u64 h, i64 i) {
    u64 p = h & mask, gmask = (u64)mask & ~(u64)(GROUP_SZ - 1);
    if (UNLIKELY(idx[p] >> 31))
        for (u64 g = h & gmask, step = 0;; step += GROUP_SZ, g = (g + step) & gmask) {
            u64 av = grp_avail(grp_load(idx + g));
            if (LIKELY(av != 0)) {
                p = g + ((u64)__builtin_ctzll(av) >> GRP_SHIFT);
                break;
            }
        }
    bool was = idx[p];
    idx[p] = (slot_tag(h) & ~mask) | (u32)i;
    return was;
}

// new_index gives an index of this size, which may be the one there is. This can fail, and the map stays as it was.
static u32 *new_index(Map *m, i64 size) {
    if (size > (i64)1 << 31) failc("out of memory");
    return is_large(m) && size == slots_of(m) ? m->idx : rt_alloc(size * 4, ATOMIC);
}
// make_large gives a map these entries (with their Room) and this index, which it fills, in place of what it had.
static void make_large(Map *m, u64 *es, u32 *idx, i64 size) {
    if (is_large(m) && idx == m->idx) memset(idx, 0, size * 4);
    else if (is_large(m)) rt_free(m->idx, slots_of(m) * 4ull);
    m->es = es, m->idx = idx;
    set_more(m, MAP_LARGE, (u64)__builtin_ctzll((u64)size));
    u32 mask = (u32)size - 1;
    int pair = pair_of(m);
    if (!coded(m)) EACH(m, i) put_slot(idx, mask, hash_word(es[i << pair]), i);
    else EACH(m, i) put_slot(idx, mask, code_hash(CODE(es, i, true)), i);
    set_room(m, 0);
}
// make_small gives it these entries, at most 16, and their tags.
static void make_small(Map *m, u64 *es, i64 cap) {
    if (is_large(m)) rt_free(m->idx, slots_of(m) * 4ull);
    set_small(m, es, cap, 0, 0);
    int pair = pair_of(m);
    for (i64 i = 0; i < m->count; i++) *tags_at(m, i) |= tag_of(coded(m) ? CODE(es, i, false) : es[i << pair]) << 8 * (i & 7); // (none is removed)
}

// A map that does not leave its function: its head and its first four entries lie in the frame (compiler/ir/escape.zepto).
typedef struct MapPlace { Map m; u64 words[12]; } MapPlace;
_Static_assert(sizeof(MapPlace) == 16 * 8, "ESC_WORDS of compiler/ir/escape.zepto");
INLINE bool in_its_place(Map *m) { // (the block of a map in the heap can lie right behind its head)
    u64 *w = ((MapPlace *)m)->words;
    return !is_one(m) && !is_large(m) && m->es == (coded(m) ? w + 4 : w) && in_frame(m);
}
// The entries move away or go. In the frame they are cleared: the collector reads the stack, which must keep nothing of them alive.
static void leave_entries(Map *m) {
    if (is_one(m)) return;
    if (!in_its_place(m)) {
        free_entries(m);
        return;
    }
    u64 *w = ((MapPlace *)m)->words;
    for (i64 i = 0, n = block_bytes(m, 4, false) / 8; i < n; i += 4) w[i] = w[i + 1] = w[i + 2] = w[i + 3] = 0; // (nor more: the others were never written)
}
// Gives back what a map in the frame holds (es and tags are 0 then), and the stack keeps nothing of it alive.
__attribute__((noinline)) void map_drop_full(Map *m) {
    if (is_large(m)) rt_free(m->idx, slots_of(m) * 4ull);
    leave_entries(m);
    set_more(m, 0, 0);
    m->es = 0, m->tags = 0;
}
void map_drop(Map *m) { // in line in release programs: most small maps stay empty
    if (m->rest >> 59) map_drop_full(m);
}
Map *map_empty_at(MapPlace *to, Desc *kd, u64 bits) { // often one for every attempt, and most stay empty: as few stores as can be
    Map *m = &to->m;
    m->both = 0, m->es = to->words, m->tags = 0;
    m->rest = (u64)kd | bits;
    return m;
}
// The head of a map that is part of a struct: `at` lies in a block that has just been made, so all else is 0.
void map_empty_in(Map *at, Desc *kd, u64 bits) { at->rest = (u64)kd | bits; }
// The same for a map that exists, in the heap or in a frame: its entries move to `at`, and nobody uses `from` afterwards.
__attribute__((noinline)) void map_put_full(Map *at, Map *from) {
    u64 *es = 0;
    if (in_its_place(from)) { // entries in a frame cannot stay where they are
        es = new_entries(from, 4, false);
        copy_entries(from, es, false, true);
        leave_entries(from);
    }
    *at = *from;
    if (es) at->es = es;
    from->both = 0, from->es = 0, from->tags = 0, set_more(from, 0, 0);
}
void map_put(Map *at, Map *from) {
    if (from->rest >> 59) map_put_full(at, from);
    else at->rest = from->rest; // empty, as most are
}

INLINE i64 end_of(Map *m) { return is_large(m) ? ROOM(m->es)->end : (i64)(m->rest >> 59); } // so many places need no more room
// The first entries of a map that is written out in a program: room for as many as there are. (Its `bits` say whether it has values.)
void map_room(Map *m, i64 n) {
    if (UNLIKELY(!seed[1])) make_seed();
    if (n < 2 || (m->es && n <= 4)) return; // it needs no block
    bool large = n > SMALL;
    u64 *es = new_entries(m, large ? large_room(m, n) : n, large);
    if (!large) make_small(m, es, n);
    else make_large(m, es, new_index(m, index_size(n)), index_size(n));
}
// make_room gives a full map room for at least one more. What needs memory comes before anything changes.
static void make_room(Map *m) {
    i64 n = map_places(m), cap = cap_of(m);
    if (is_large(m)) {
        set_room(m, ROOM(m->es)->dead);
        if (n < end_of(m)) return;
    } else if (n < SMALL) {
        if (cap == 0 && m->es) { // only map_empty_at makes that
            u64 *w = ((MapPlace *)m)->words;
            for (int i = 0; i < 12; i += 4) w[i] = w[i + 1] = w[i + 2] = w[i + 3] = 0;
            m->es = coded(m) ? w + 4 : w, set_more(m, 0, 4);
            return;
        }
        if (cap == 0) {
            set_more(m, MAP_ONE, 1);
            return;
        }
        i64 more = cap < SECOND ? SECOND : cap * 2 < SMALL ? cap * 2 : SMALL;
        u64 *es = new_entries(m, more, false);
        copy_entries(m, es, false, true);
        if (is_one(m)) {
            make_small(m, es, more);
            return;
        }
        u64 *tags = tags_at(m, 0), tags0 = tags[0], tags1 = is_far(m) ? tags[1] : 0;
        leave_entries(m);
        set_small(m, es, more, tags0, tags1);
        return;
    }
    if (n == cap) {
        cap = large_room(m, cap + 1);
        u64 *es = new_entries(m, cap, true), *dead = BITS(es);
        u32 *idx = is_large(m) ? 0 : new_index(m, index_size(n));
        copy_entries(m, es, true, true);
        if (m->gone && !idx) memcpy(dead, BITS(m->es), (n + 63) / 64 * 8);
        if (m->gone && idx) for (i64 i = 0; i < n; i++) *dead |= (u64)!(*tags_at(m, i) >> 8 * (i & 7) & 0xff) << i;
        u32 gone = is_large(m) ? ROOM(m->es)->dead : 0;
        leave_entries(m);
        m->es = es;
        if (idx) make_large(m, es, idx, index_size(n));
        else set_room(m, gone);
        if (n < end_of(m)) return;
    }
    i64 size = index_size(n);
    make_large(m, m->es, new_index(m, size), size);
}

// A map keeps its keys for long. A short piece of a longer text gets its own bytes: `seen.add(line.split(" ")[0])` would
// keep the whole input alive. So does a text in a frame (escape.h).
NOINLINE Str *own_text(Str *s) { return s->len <= PLACE_TEXT ? str_new(s->p, s->len) : text_own(s); }
INLINE void append(Map *m, u64 k, u64 v, u64 c, u64 h, bool large) {
    if (m->how == STR) { // literals and the texts of str_new and of JSON have their bytes behind the head: nothing to do
        Str *s = (Str *)k;
        if (s->p != (u8 *)(s + 1) || in_frame(s)) k = (u64)own_text(s);
    }
    i64 i = map_places(m);
    u64 *es = large ? m->es : map_entries(m);
    int pair = pair_of(m);
    if (large) {
        if (UNLIKELY(put_slot(m->idx, slots_of(m) - 1, h, i))) ROOM(es)->dead--;
        if (coded(m)) CODE(es, i, true) = c;
    } else if (!is_one(m)) {
        *tags_at(m, i) |= tag_of(c) << 8 * (i & 7);
        if (coded(m)) CODE(es, i, false) = c;
    }
    es[i << pair] = k;
    if (pair) es[2 * i + 1] = v;
    m->both++;
}
NOINLINE void add_growing(Map *m, u64 k, u64 v, u64 c) {
    if (UNLIKELY(!seed[1])) make_seed(), c = code_key(m, k, m->how); // the first entry of all maps
    make_room(m);
    if (is_large(m)) append(m, k, v, c, coded(m) ? code_hash(c) : hash_word(c), true);
    else append(m, k, v, c, 0, false);
}
// add appends an entry for a key that is not there; c is its code, h its hash if there is an index, and v its value if entries
// have values.
NOINLINE void add(Map *m, u64 k, u64 v, u64 c, u64 h) {
    i64 n = map_places(m);
    if (UNLIKELY(n == end_of(m))) add_growing(m, k, v, c);
    else if (is_large(m)) append(m, k, v, c, h, true);
    else append(m, k, v, c, h, false);
}

// Setting goes the ways of finding.
INLINE void set_as(Map *m, u64 k, u64 v, u64 c, int how, int pair) {
    bool large = is_large(m);
    u64 h = large ? hash_as(c, how) : 0;
    u64 *at = large ? search(m, k, c, h, how, pair) : is_one(m) ? look(m, k, c, how, pair) : scan(m, k, c, how, pair);
    if (!at) add(m, k, v, c, h);
    else if (pair) *at = v;
}

NOINLINE void set_far(Map *m, u64 k, u64 v) { // a text of more than 16 bytes
    u64 c = long_code(hash_far(((Str *)k)->p, ((Str *)k)->len));
    if (pair_of(m)) set_as(m, k, v, c, STR, 1);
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
SETTER map_set_pair(Map *m, u64 k, u64 v) { set_as(m, k, v, code_pair(k), PAIR, pair_of(m)); }
static SETTER set_fields(Map *m, u64 k, u64 v) {
    int how = fields_of(m);
    set_as(m, k, v, code_other(m, k, how), how, pair_of(m));
}
static SETTER set_value(Map *m, u64 k, u64 v) {
    nans++;
    set_as(m, k, v, code_other(m, k, OTHER), OTHER, pair_of(m));
}
SETTER map_set_other(Map *m, u64 k, u64 v) {
    if (m->how == PAIR) map_set_pair(m, k, v);
    else if (m->how == OTHER) set_value(m, k, v);
    else set_fields(m, k, v);
}

void set_add(Map *s, u64 x);

void map_set(Map *m, u64 k, u64 v) {
    u8 how = m->how;
    if (UNLIKELY(!pair_of(m))) {
        if (m->rest >> 59) { // a set
            set_add(m, k);
            return;
        }
        m->more |= MAP_PAIR;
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
static void squeeze(Map *m, i64 gone) { // (of a large map)
    i64 count = m->count - 1, cap = count + count / 2 + 1, few = cap < SMALL ? cap : SMALL, old = ROOM(m->es)->cap, size = index_size(count);
    bool same = cap >= old / 4, small = !same && count < SMALL;
    u64 *from = m->es, *es = same ? from : new_entries(m, small ? few : cap, !small);
    u32 *idx = small ? 0 : new_index(m, size);
    u64 *dead = BITS(from);
    i64 n = map_places(m);
    dead[gone >> 6] |= (u64)1 << (gone & 63), m->count--, m->gone++;
    copy_entries(m, es, !small, false);
    if (same) memset(es + (count << pair_of(m)), 0, (n - count) * 8 << pair_of(m)), memset(dead, 0, (n + 63) / 64 * 8);
    else free_entries(m);
    m->gone = 0;
    if (small) make_small(m, es, few);
    else make_large(m, es, idx, size);
}

// find_to_cut finds the entry of k and its slot, if there is an index.
NOINLINE u64 *find_to_cut(Map *m, u64 k, u64 *slot) {
    int how = m->how, pair = pair_of(m);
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
    int pair = pair_of(m);
    *v = *at;
    if (is_one(m)) {
        m->one[0] = m->one[1] = 0, m->count = 0;
        return true;
    }
    i64 i = (at - m->es) >> pair, n = map_places(m);
    bool last = i == n - 1;
    if (!is_large(m)) *tags_at(m, i) &= ~(0xffull << 8 * (i & 7));
    else {
        if (!last && n > 16 && m->count - 1 < n / 2) { // when version 0.2.6 did it: a loop that removes and adds keys can see it
            squeeze(m, i);
            return true;
        }
        if (!last) BITS(m->es)[i >> 6] |= (u64)1 << (i & 63);
        m->idx[slot] = 1;
    }
    *entry(m, i) = *at = 0;
    m->both += ((u64)!last << 32) - 1;
    if (is_large(m)) set_room(m, ROOM(m->es)->dead + 1);
    return true;
}

u64 map_pop(Map *m, u64 k) {
    u64 v;
    if (!cut(m, k, &v)) failf("key %s is not in the map", key_text(map_kd(m), k, true));
    return v;
}

u64 map_popOr(Map *m, u64 k, u64 d) {
    u64 v;
    return cut(m, k, &v) ? v : d;
}

void map_clear(Map *m) {
    if (m->es && in_its_place(m)) leave_entries(m); // (blocks of the heap stay: a loop over the map may be running)
    m->count = m->gone = 0, m->es = 0, m->tags = 0, set_more(m, 0, 0);
}

// --- going over all entries ---

// map_next returns the number of the first entry from i on, or -1 at the end. n is the size of the map when the loop began.
__attribute__((noinline)) i64 map_next_live(Map *m, i64 i) {
    i = live_from(m, i);
    return i < map_places(m) ? i : -1;
}
_Noreturn NOINLINE void changed(void) { failc("the map or set changed size during the loop (loop over a copy: list(m))"); }
i64 map_next(Map *m, i64 i, i64 n) { // (short, so that it is inlined into programs)
    if (UNLIKELY(m->count != n)) changed();
    if (UNLIKELY(m->gone)) return map_next_live(m, i);
    return i < n ? i : -1;
}

u64 map_key(Map *m, i64 i) { return *entry(m, i); }
u64 map_val(Map *m, i64 i) { return entry(m, i)[pair_of(m)]; }

INLINE void column(Map *m, u64 *to, i64 at) { // word `at` of every entry
    u64 *e = map_entries(m) + at;
    int pair = pair_of(m);
    if (m->gone) EACH(m, i) *to++ = e[i << pair];
    else if (pair) for (i64 i = 0, n = m->count; i < n; i++) to[i] = e[2 * i];
    else memcpy(to, e, (i64)m->count * 8);
}

List *map_keys(Map *m) {
    if (map_kd(m)->kind == K_BOOL) {
        List *l = list_new(m->count, 1, (int)map_kkind(m));
        u8 *d = l->data;
        EACH(m, i) *d++ = (u8)*entry(m, i);
        return l;
    }
    List *l = list_new(m->count, 8, (int)map_kkind(m));
    if (m->count) column(m, l->data, 0);
    return l;
}

List *map_values(Map *m, i64 esz) {
    List *l = list_new(m->count, esz, (int)map_vkind(m));
    if (esz == 1) { u8 *d = l->data; EACH(m, i) *d++ = (u8)entry(m, i)[pair_of(m)]; }
    else if (m->count) column(m, l->data, pair_of(m));
    return l;
}

List *mapItems(Map *m) {
    List *l = list_new(m->count, 8, SCAN);
    i64 j = 0;
    EACH(m, i) {
        u64 *t = rt_alloc(16, map_kkind(m) && map_vkind(m)), *e = entry(m, i);
        t[0] = e[0], t[1] = e[1];
        ((u64 **)l->data)[j++] = t;
    }
    return l;
}

void map_update(Map *m, Map *o) { // of two sets as well: s |= t
    i64 n = map_places(o); // o may be m, and a nan in it is added once more: go over the entries it has now
    for (i64 i = live(o, 0); i < n; i = live(o, i + 1)) {
        u64 *e = entry(o, i);
        if (pair_of(o)) map_set(m, e[0], e[1]);
        else set_add(m, e[0]);
    }
}

Map *map_copy(Map *m) {
    Map *r = rt_alloc(sizeof(Map), SCAN);
    r->rest = m->rest, set_more(r, 0, 0);
    i64 n = m->count;
    if (n == 0) return r;
    if (n == 1) {
        set_one(r, entry(m, live(m, 0)));
        return r;
    }
    bool large = n > SMALL;
    u64 *es = new_entries(r, n, large);
    copy_entries(m, es, large, false);
    if (!large) {
        r->count = (u32)n;
        make_small(r, es, n);
        return r;
    }
    if (m->gone || !is_large(m)) {
        i64 size = index_size(n);
        u32 *idx = new_index(r, size);
        r->count = (u32)n;
        make_large(r, es, idx, size);
        return r;
    }
    r->idx = rt_alloc(slots_of(m) * 4ull, ATOMIC);
    memcpy(r->idx, m->idx, slots_of(m) * 4ull);
    r->count = (u32)n, r->es = es, r->rest = m->rest, set_room(r, ROOM(m->es)->dead);
    return r;
}

// For values in tables (pack.c): map_pack writes the map as one block of map_packed(m) bytes: the head, the block of the entries,
// without room for more, and the index. Its pointers are right for a block at out. Nothing is allocated.
static i64 packed_slots(Map *m) { return m->count <= SMALL ? 0 : m->gone ? index_size(m->count) : (i64)slots_of(m); }
u64 map_packed(Map *m) { return m->count == 1 ? sizeof(Map) : sizeof(Map) + block_bytes(m, m->count, m->count > SMALL) + packed_slots(m) * 4; }

void map_pack(Map *m, u8 *out) {
    Map *r = (Map *)out;
    i64 n = m->count, size = packed_slots(m);
    bool large = n > SMALL;
    *r = (Map){.rest = m->rest};
    set_more(r, 0, 0);
    if (n == 0) return;
    if (n == 1) {
        set_one(r, entry(m, live(m, 0)));
        return;
    }
    i64 bytes = block_bytes(m, n, large);
    memset(r + 1, 0, bytes);
    u64 *es = (u64 *)(r + 1) + (coded(m) ? n : 0) + (large ? ROOM_WORDS : 0);
    if (large) ROOM(es)->cap = (u32)n, ROOM(es)->bits = (u32)(n << pair_of(m));
    copy_entries(m, es, large, false);
    r->count = (u32)n;
    if (!large) {
        make_small(r, es, n);
        return;
    }
    u32 *idx = (u32 *)((u8 *)(r + 1) + bytes);
    if (m->gone) {
        memset(idx, 0, size * 4);
        make_large(r, es, idx, size);
        return;
    }
    memcpy(idx, m->idx, size * 4);
    r->es = es, r->idx = idx, r->rest = m->rest, set_room(r, ROOM(m->es)->dead);
}

// Gives the entries of a map without removed ones the places that they had among n, where dead has a bit for every removed one.
// If there is no memory for it, nothing has changed.
void map_spread(Map *m, const u64 *dead, i64 n) {
    bool large = n > SMALL;
    int pair = pair_of(m);
    u64 *es = new_entries(m, n, large), *old = map_entries(m);
    i64 size = index_size(n); // (it had an index of this size once)
    u32 *idx = large ? rt_alloc(size * 4, ATOMIC) : 0;
    u64 tags[2] = {0};
    for (i64 i = 0, from = 0; i < n; i++)
        if (!(dead[i >> 6] >> (i & 63) & 1)) {
            u64 *e = &old[from << pair], c = !coded(m) ? *e : is_one(m) ? code_key(m, *e, m->how) : CODE(old, from, is_large(m));
            if (coded(m)) CODE(es, i, large) = c;
            if (!large) tags[i >> 3] |= tag_of(c) << 8 * (i & 7);
            memcpy(&es[i << pair], e, 8 << pair), from++;
        }
    m->gone = (u32)(n - m->count);
    if (!large) {
        set_small(m, es, n, tags[0], tags[1]);
        return;
    }
    memcpy(BITS(es), dead, (n + 63) / 64 * 8);
    set_more(m, 0, 0), m->es = es; // the index there is lies in the block of the packed value
    make_large(m, es, idx, size);
}

i64 eqMap(Map *a, Map *b, Desc *vd) {
    if (a->count != b->count) return 0;
    EACH(a, i) {
        u64 *e = entry(a, i), *v = map_find(b, e[0]);
        if (!v || !rt_eq(vd, e[pair_of(a)], *v)) return 0;
    }
    return 1;
}

// --- sets ---

void set_add(Map *s, u64 x) {
    u8 how = s->how;
    if (UNLIKELY(pair_of(s))) {
        if (s->rest >> 59) { // a set that was filled by map_set
            map_set(s, x, 0);
            return;
        }
        s->more &= (u8)~MAP_PAIR;
    }
    if (LIKELY(how == WORD)) set_add_word(s, x);
    else if (LIKELY(how == STR)) set_add_str(s, x);
    else map_set_other(s, x, 0);
}
void set_remove(Map *s, u64 x) {
    u64 v;
    if (!cut(s, x, &v)) failf("%s is not in the set", key_text(map_kd(s), x, true));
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
    if (!cut(s, k, &v)) failf("%s is not in the set", key_text(map_kd(s), k, true)); // a NaN
    return k;
}

static Map *pick(Map *s, Map *o, bool want) { // the elements of s that are (or are not) in o
    Map *r = map_new(map_kd(s), map_kkind(s), ATOMIC);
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
