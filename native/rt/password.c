// hash_password and check_password of runtime/web.go: PBKDF2 with HMAC-SHA256 and one block of
// output. One round is two blocks of SHA-256 whose second half never changes. ARM64 and most x86-64 processors
// have instructions for SHA-256; the plain version beside them runs everywhere and gives the same bytes.
#include "password.h"
#include "record.h"
#include "sys.h"

enum { ROUNDS = 600000 }; // passwordRounds of runtime/web.go. Hashes keep their number of rounds.

struct PwJob {
    u32 inner[8], outer[8]; // SHA-256 after the first block of the two hashes of HMAC
    u32 u[8], sum[8];       // the last round, and all rounds xored
    u32 want[8];            // check: the key of the hash
    i64 left;               // rounds to do
    bool ok;                // check: the hash is well formed
    u8 salt[16];            // hash: the new salt
};

static const u32 K[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be,
    0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa,
    0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85,
    0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f,
    0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};

static inline u32 ror(u32 x, int n) { return x >> n | x << (32 - n); }

// One block of SHA-256. The block comes as numbers, not as bytes.
static void block(u32 *s, const u32 *in) {
    u32 w[16], a = s[0], b = s[1], c = s[2], d = s[3], e = s[4], f = s[5], g = s[6], h = s[7], t;
    for (int i = 0; i < 16; i++) w[i] = in[i];
#define S0(x) (ror(x, 7) ^ ror(x, 18) ^ x >> 3)
#define S1(x) (ror(x, 17) ^ ror(x, 19) ^ x >> 10)
#define FIRST(i) w[i]
#define NEXT(i) (w[(i) & 15] += S0(w[((i) + 1) & 15]) + w[((i) + 9) & 15] + S1(w[((i) + 14) & 15]))
#define R(a, b, c, d, e, f, g, h, i, x)                                                                                                      \
    t = h + (ror(e, 6) ^ ror(e, 11) ^ ror(e, 25)) + (g ^ (e & (f ^ g))) + K[i] + x(i);                                                       \
    d += t, h = t + (ror(a, 2) ^ ror(a, 13) ^ ror(a, 22)) + ((a & b) | (c & (a | b)))
#define EIGHT(x)                                                                                                                             \
    R(a, b, c, d, e, f, g, h, i, x);                                                                                                         \
    R(h, a, b, c, d, e, f, g, i + 1, x);                                                                                                     \
    R(g, h, a, b, c, d, e, f, i + 2, x);                                                                                                     \
    R(f, g, h, a, b, c, d, e, i + 3, x);                                                                                                     \
    R(e, f, g, h, a, b, c, d, i + 4, x);                                                                                                     \
    R(d, e, f, g, h, a, b, c, i + 5, x);                                                                                                     \
    R(c, d, e, f, g, h, a, b, i + 6, x);                                                                                                     \
    R(b, c, d, e, f, g, h, a, i + 7, x)
    for (int i = 0; i < 16; i += 8) {
        EIGHT(FIRST);
    }
    for (int i = 16; i < 64; i += 8) {
        EIGHT(NEXT);
    }
    s[0] += a, s[1] += b, s[2] += c, s[3] += d, s[4] += e, s[5] += f, s[6] += g, s[7] += h;
}

// The second half of both blocks of a round: the end mark and the length in bits, of 64 + 32 bytes.
static const u32 tail[8] = {0x80000000, 0, 0, 0, 0, 0, 0, 96 * 8};

static void rounds_plain(PwJob *j, i64 n) {
    u32 w[16], t[8];
    for (int i = 0; i < 8; i++) w[i] = j->u[i], w[8 + i] = tail[i];
    while (n-- > 0) {
        for (int i = 0; i < 8; i++) t[i] = j->inner[i];
        block(t, w);
        for (int i = 0; i < 8; i++) w[i] = t[i], t[i] = j->outer[i];
        block(t, w);
        for (int i = 0; i < 8; i++) w[i] = t[i], j->sum[i] ^= t[i];
    }
    for (int i = 0; i < 8; i++) j->u[i] = w[i];
}

// The fast version, and whether this processor has it. Another processor adds its own pair here.
// (ZEPTO_PLAIN_SHA is for the tests.)
#if defined(__aarch64__) && !defined(ZEPTO_PLAIN_SHA)
#include <arm_neon.h>

extern char **rt_envp;

static bool have_fast(void) {
    if (rt_os == 1) return true; // every Apple chip that runs macOS
    char **e = rt_envp;
    if (!e) return false;
    while (*e) e++;
    for (u64 *a = (u64 *)(e + 1); a[0]; a += 2) // the auxiliary vector lies behind the environment
        if (a[0] == 16) return a[1] >> 6 & 1;   // AT_HWCAP, HWCAP_SHA2
    return false;
}

// Four rounds on the state (a, e) with the words m0, which then become the words of 16 rounds later.
#define FOUR(i, m0, m1, m2, m3)                                                                                                              \
    x = vaddq_u32(m0, vld1q_u32(K + (i))), y = a;                                                                                            \
    a = vsha256hq_u32(a, e, x), e = vsha256h2q_u32(e, y, x);                                                                                 \
    if ((i) < 48) m0 = vsha256su1q_u32(vsha256su0q_u32(m0, m1), m2, m3)
#define SIXTEEN(i)                                                                                                                           \
    FOUR(i, m0, m1, m2, m3);                                                                                                                 \
    FOUR(i + 4, m1, m2, m3, m0);                                                                                                             \
    FOUR(i + 8, m2, m3, m0, m1);                                                                                                             \
    FOUR(i + 12, m3, m0, m1, m2)
// The block (a, e, tail) on top of the state (a0, e0); the new state is in (a, e).
#define BLOCK(a0, e0)                                                                                                                        \
    m0 = a, m1 = e, m2 = t2, m3 = t3, a = a0, e = e0;                                                                                        \
    SIXTEEN(0);                                                                                                                              \
    SIXTEEN(16);                                                                                                                             \
    SIXTEEN(32);                                                                                                                             \
    SIXTEEN(48);                                                                                                                             \
    a = vaddq_u32(a, a0), e = vaddq_u32(e, e0)

__attribute__((target("+sha2"))) static void rounds_fast(PwJob *j, i64 n) {
    uint32x4_t ia = vld1q_u32(j->inner), ie = vld1q_u32(j->inner + 4), oa = vld1q_u32(j->outer), oe = vld1q_u32(j->outer + 4);
    uint32x4_t a = vld1q_u32(j->u), e = vld1q_u32(j->u + 4), sa = vld1q_u32(j->sum), se = vld1q_u32(j->sum + 4);
    uint32x4_t t2 = vld1q_u32(tail), t3 = vld1q_u32(tail + 4), m0, m1, m2, m3, x, y;
    while (n-- > 0) {
        BLOCK(ia, ie);
        BLOCK(oa, oe);
        sa = veorq_u32(sa, a), se = veorq_u32(se, e);
    }
    vst1q_u32(j->u, a), vst1q_u32(j->u + 4, e), vst1q_u32(j->sum, sa), vst1q_u32(j->sum + 4, se);
}
#elif defined(__x86_64__) && !defined(ZEPTO_PLAIN_SHA)
#include <immintrin.h>

#ifndef CPUID // the tests answer for another processor here
#define CPUID(leaf, r) __asm__("cpuid" : "=a"(r[0]), "=b"(r[1]), "=c"(r[2]), "=d"(r[3]) : "a"(leaf), "c"(0))
#endif

static bool have_fast(void) { // only registers of SSE are used, which every system for x86-64 keeps
    u32 r[4];
    CPUID(0, r);
    if (r[0] < 7) return false;
    CPUID(1, r);
    if (!(r[2] >> 9 & 1)) return false; // SSSE3, for palignr
    CPUID(7, r);
    return r[1] >> 29 & 1; // SHA
}

// The instructions keep the state as (a b e f) and (c d g h), the first letter in the highest lane.
#define ABEF(s) _mm_set_epi32((int)(s)[0], (int)(s)[1], (int)(s)[4], (int)(s)[5])
#define CDGH(s) _mm_set_epi32((int)(s)[2], (int)(s)[3], (int)(s)[6], (int)(s)[7])
#define LOAD(p) _mm_loadu_si128((const __m128i *)(p))
#define STORE(p, v) _mm_storeu_si128((__m128i *)(p), v)

// Four rounds on the state (a, c) with the words m0, which then become the words of 16 rounds later. Two rounds
// turn c into the new a, and the old a is the new c.
#define FOUR(i, m0, m1, m2, m3)                                                                                                              \
    x = _mm_add_epi32(m0, LOAD(K + (i)));                                                                                                    \
    c = _mm_sha256rnds2_epu32(c, a, x);                                                                                                      \
    a = _mm_sha256rnds2_epu32(a, c, _mm_shuffle_epi32(x, 0x0e));                                                                             \
    if ((i) < 48) m0 = _mm_sha256msg2_epu32(_mm_add_epi32(_mm_sha256msg1_epu32(m0, m1), _mm_alignr_epi8(m3, m2, 4)), m3)
#define SIXTEEN(i)                                                                                                                           \
    FOUR(i, m0, m1, m2, m3);                                                                                                                 \
    FOUR(i + 4, m1, m2, m3, m0);                                                                                                             \
    FOUR(i + 8, m2, m3, m0, m1);                                                                                                             \
    FOUR(i + 12, m3, m0, m1, m2)
// The block (h0, h1, tail) on top of the state (a0, c0); the new state is in (h0, h1), as the words a b c d and e f g h.
#define BLOCK(a0, c0)                                                                                                                        \
    m0 = h0, m1 = h1, m2 = t2, m3 = t3, a = a0, c = c0;                                                                                      \
    SIXTEEN(0);                                                                                                                              \
    SIXTEEN(16);                                                                                                                             \
    SIXTEEN(32);                                                                                                                             \
    SIXTEEN(48);                                                                                                                             \
    a = _mm_shuffle_epi32(_mm_add_epi32(a, a0), 0x1b), c = _mm_shuffle_epi32(_mm_add_epi32(c, c0), 0x1b);                                    \
    h0 = _mm_unpacklo_epi64(a, c), h1 = _mm_unpackhi_epi64(a, c)

__attribute__((target("sha,ssse3"))) static void rounds_fast(PwJob *j, i64 n) {
    __m128i ia = ABEF(j->inner), ic = CDGH(j->inner), oa = ABEF(j->outer), oc = CDGH(j->outer);
    __m128i h0 = LOAD(j->u), h1 = LOAD(j->u + 4), s0 = LOAD(j->sum), s1 = LOAD(j->sum + 4);
    __m128i t2 = LOAD(tail), t3 = LOAD(tail + 4), m0, m1, m2, m3, a, c, x;
    while (n-- > 0) {
        BLOCK(ia, ic);
        BLOCK(oa, oc);
        s0 = _mm_xor_si128(s0, h0), s1 = _mm_xor_si128(s1, h1);
    }
    STORE(j->u, h0), STORE(j->u + 4, h1), STORE(j->sum, s0), STORE(j->sum + 4, s1);
}
#else
static bool have_fast(void) { return false; }
static void rounds_fast(PwJob *j, i64 n) { rounds_plain(j, n); }
#endif

static const u32 START[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};

static void block_bytes(u32 *s, const u8 *p) {
    u32 w[16];
    for (int i = 0; i < 16; i++) w[i] = (u32)p[4 * i] << 24 | (u32)p[4 * i + 1] << 16 | (u32)p[4 * i + 2] << 8 | p[4 * i + 3];
    block(s, w);
}

// Finishes a SHA-256 in s that has already taken `before` bytes (whole blocks) with p[0, n).
static void finish(u32 *s, i64 before, const u8 *p, i64 n) {
    i64 i = 0;
    for (; n - i >= 64; i += 64) block_bytes(s, p + i);
    u8 last[128] = {0};
    i64 r = n - i, len = r < 56 ? 64 : 128;
    u64 bits = (u64)(before + n) * 8;
    memcpy(last, p + i, (size_t)r);
    last[r] = 0x80;
    for (int k = 0; k < 8; k++) last[len - 1 - k] = (u8)(bits >> (8 * k));
    block_bytes(s, last);
    if (len == 128) block_bytes(s, last + 64);
}

// The first round: everything that depends on the password and the salt.
static void start(PwJob *j, Str *p, const u8 *salt, i64 nsalt, i64 rounds) {
    u32 k[16] = {0}, w[16];
    if (p->len > 64) { // HMAC takes the hash of a long key
        for (int i = 0; i < 8; i++) k[i] = START[i];
        finish(k, 0, p->p, p->len);
    } else {
        for (i64 i = 0; i < p->len; i++) k[i / 4] |= (u32)p->p[i] << (24 - 8 * (i % 4));
    }
    for (int i = 0; i < 8; i++) j->inner[i] = j->outer[i] = START[i];
    for (int i = 0; i < 16; i++) w[i] = k[i] ^ 0x36363636;
    block(j->inner, w);
    for (int i = 0; i < 16; i++) w[i] = k[i] ^ 0x5c5c5c5c;
    block(j->outer, w);

    u8 *m = rt_alloc((u64)nsalt + 4, ATOMIC); // the salt and the number of the block of output, 1
    memcpy(m, salt, (size_t)nsalt);
    m[nsalt + 3] = 1;
    for (int i = 0; i < 8; i++) w[i] = j->inner[i], w[8 + i] = tail[i], j->u[i] = j->outer[i];
    finish(w, 64, m, nsalt + 4);
    block(j->u, w);
    for (int i = 0; i < 8; i++) j->sum[i] = j->u[i];
    j->left = rounds - 1;
}

static void random_salt(u8 *p) {
    i64 r;
    do {
        if (rt_os == 0) r = sys_call(278, 0, (i64)p, 16, 0, 0, 0, 0);        // getrandom: 16 bytes come whole
        else r = sys_call(0, 500, (i64)p, 16, 0, 0, 0, 0) == 0 ? 16 : -1; // getentropy
    } while (r == -4);
    if (r != 16) failc("hash_password: the system gives no random numbers");
    if (rec_on == REC_PLAY) rec_salt(p);
}

PwJob *pw_begin_hash(Str *p) {
    PwJob *j = rt_alloc(sizeof(PwJob), ATOMIC);
    random_salt(j->salt);
    start(j, p, j->salt, 16, ROUNDS);
    return j;
}

static int hexval(u8 c) {
    if (c >= '0' && c <= '9') return c - '0';
    c |= 0x20;
    return c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1;
}

// hex.DecodeString into out (n / 2 bytes)
static bool unhex(const u8 *p, i64 n, u8 *out) {
    if (n % 2 != 0) return false;
    for (i64 i = 0; i < n; i += 2) {
        int a = hexval(p[i]), b = hexval(p[i + 1]);
        if (a < 0 || b < 0) return false;
        out[i / 2] = (u8)(a << 4 | b);
    }
    return true;
}

// Only hashes that hash_password could have made are checked: a whole key, a salt, and a number of
// rounds that is neither weak nor so large that one check takes minutes.
PwJob *pw_begin_check(Str *p, Str *hash) {
    PwJob *j = rt_alloc(sizeof(PwJob), ATOMIC);
    i64 at[5] = {0}, parts = 1; // part i lies in [at[i], at[i + 1] - 1)
    for (i64 i = 0; i < hash->len; i++) {
        if (hash->p[i] != '$') continue;
        if (parts == 4) return j;
        at[parts++] = i + 1;
    }
    at[4] = hash->len + 1;
    if (parts != 4 || at[1] != 14 || memcmp(hash->p, "pbkdf2-sha256", 13) != 0) return j;
    i64 i = at[1], end = at[2] - 1, rounds = 0;
    if (i < end && hash->p[i] == '+') i++; // strconv.Atoi takes a sign, and zeros in front
    if (i == end) return j;
    for (; i < end; i++) {
        if (hash->p[i] < '0' || hash->p[i] > '9') return j;
        rounds = rounds * 10 + (hash->p[i] - '0');
        if (rounds > 10000000) return j;
    }
    i64 nsalt = at[3] - 1 - at[2], nkey = at[4] - 1 - at[3];
    if (rounds < 100000 || nsalt < 32 || nkey != 64) return j;
    u8 key[32], *salt = rt_alloc((u64)nsalt / 2, ATOMIC);
    if (!unhex(hash->p + at[2], nsalt, salt) || !unhex(hash->p + at[3], nkey, key)) return j;
    for (int k = 0; k < 32; k++) j->want[k / 4] |= (u32)key[k] << (24 - 8 * (k % 4));
    start(j, p, salt, nsalt / 2, rounds);
    j->ok = true;
    return j;
}

i64 pw_step(PwJob *j, i64 rounds) {
    static u8 fast; // 0 not known, 1 no, 2 yes
    if (!fast) fast = have_fast() ? 2 : 1;
    i64 n = rounds < j->left ? rounds : j->left;
    if (n > 0) {
        if (fast == 2) rounds_fast(j, n);
        else rounds_plain(j, n);
        j->left -= n;
    }
    return j->left == 0;
}

Str *pw_hash_room(void) {
    u8 *q;
    return str_buf(21 + 32 + 1 + 64, &q);
}

Str *pw_hash(PwJob *j, Str *s) {
    static const char hx[] = "0123456789abcdef", head[] = "pbkdf2-sha256$600000$";
    u8 *q = (u8 *)s->p;
    memcpy(q, head, 21);
    for (int i = 0; i < 16; i++) q[21 + 2 * i] = (u8)hx[j->salt[i] >> 4], q[22 + 2 * i] = (u8)hx[j->salt[i] & 15];
    q[53] = '$';
    for (int i = 0; i < 64; i++) q[54 + i] = (u8)hx[j->sum[i / 8] >> (28 - 4 * (i % 8)) & 15];
    return s;
}

i64 pw_check(PwJob *j) {
    u32 diff = 0; // every word is looked at, so that the time says nothing about the key
    for (int i = 0; i < 8; i++) diff |= j->sum[i] ^ j->want[i];
    return j->ok & (diff == 0);
}

// --- what the runs of a request have found out (password.h) ---

PwRun *pw_run;
bool (*pw_may_leave)(void);
void (*pw_leave)(void);

static bool same(Str *a, Str *b) { return a == b || (a && b && a->len == b->len && memcmp(a->p, b->p, (size_t)a->len) == 0); }

void pw_again(PwRun *r) { r->at = 0; }

// The next call that the run before has made too, or 0 if this one is new.
static PwKept *next_kept(void) { return pw_run && pw_run->at < pw_run->n ? &pw_run->kept[pw_run->at] : 0; }

static PwKept *keep(i64 kind, Str *p, Str *hash) {
    if (!pw_run->kept) pw_run->kept = rt_alloc(PW_KEPT * sizeof(PwKept), SCAN);
    PwKept *k = &pw_run->kept[pw_run->n++];
    k->kind = kind, k->p = p, k->hash = hash;
    return k;
}

static void other_way(void) { pw_run->n = pw_run->at = PW_KEPT; } // from here on nothing is known and nothing is kept

static u64 room_for(i64 kind) { return kind == PW_HASH ? (u64)pw_hash_room() : 0; }
static u64 pw_result(PwKept *k, PwJob *j) { return k->kind == PW_HASH ? (u64)pw_hash(j, (Str *)k->result) : (u64)pw_check(j); }

void pw_finish(PwRun *r) {
    PwKept *k = &r->kept[r->n - 1];
    k->result = pw_result(k, r->job);
    r->job = 0;
}

static PwJob *begin(i64 kind, Str *p, Str *hash) { // no hash, such as of an unknown user: the same work, and not ok
    return kind == PW_CHECK && hash ? pw_begin_check(p, hash) : pw_begin_hash(p);
}

static u64 password(i64 kind, Str *p, Str *hash) {
    PwKept *k = next_kept();
    if (k && k->kind == kind && same(k->p, p) && same(k->hash, hash)) return pw_run->at++, k->result;
    if (k) other_way();
    if (pw_run && pw_run->n < PW_KEPT && pw_may_leave()) {
        PwJob *j = begin(kind, p, hash); // the server may allocate nothing when it is done: no frame would catch that there is no memory
        u64 room = room_for(kind);
        keep(kind, p, hash)->result = room, pw_run->job = j; // last, as the route can catch that there was none for one of these
        pw_leave();
        __builtin_unreachable();
    }
    PwJob *j = begin(kind, p, hash);
    PwKept here = {kind, p, hash, room_for(kind)};
    pw_step(j, j->left);
    return pw_result(&here, j);
}

// (A recording gets the result from every run of a route: only the last one counts.)
Str *hash_password_(Str *p) {
    Str *h = rec_run ? rec_known(REC_HASH) : 0;
    if (h) return h;
    h = (Str *)password(PW_HASH, p, 0);
    if (rec_run) rec_text(REC_HASH, h);
    return h;
}

i64 check_password_(Str *p, Str *hash) {
    Str *known = rec_run ? rec_known(REC_CHECK) : 0;
    if (known) return known->p[0] == '1';
    i64 ok = (i64)password(PW_CHECK, p, hash);
    if (rec_run) rec_text(REC_CHECK, ok ? S("1") : S("0"));
    return ok;
}

Str *pw_token(i64 n) {
    PwKept *k = next_kept();
    if (!k) return 0;
    if (k->kind == PW_TOKEN && k->p->len == n) return pw_run->at++, k->p;
    other_way();
    return 0;
}

void pw_keep_token(Str *t) {
    if (pw_run && pw_run->n < PW_KEPT) keep(PW_TOKEN, t, 0), pw_run->at++;
}
