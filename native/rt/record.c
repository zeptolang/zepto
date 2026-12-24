// Recording a run of a program, and playing it back: the values and the log. webplay.h has the server's side.
//
// THE LOG. DIR/000001.zrec, 000002.zrec, ...: a header of 32 bytes in plain (magic, nonce, the process), then frames
// {length u32, check u32, payload}, each at a multiple of 8, encrypted with ChaCha20 (the position in the file is the
// position in the key stream). The key is in DIR.key, next to the folder and not in it. A frame's length is written
// last, so a frame that a kill cut short does not count. Frames are written through a shared mapping: what is written
// survives the end of the process, however it ends, without a system call for each request. The space is written with
// zeros first, so that a full disk is noticed there and not by a fault.
//
// THE STATE. DIR/000001.tables is the data file when log 000001 began: a hard link. The data file only grows until it is
// written anew under another inode, so the link and a length are a copy that costs nothing.
//
// THE LIMIT. When a log is full, the next one begins with the state of that moment, and the oldest go until the folder
// is within ZEPTO_RECORD_MB (64). What main did before serve() is repeated at the beginning of each log.
//
// PASSWORDS. What stands in a field, a query parameter, a header or an environment variable whose name says that it is
// one becomes another text of the same length and the same kinds of characters, with a random key that is never stored:
// the same password gives the same text within one process, and nothing leads back. What hash_password and
// check_password gave is in the log, so that the program goes the same way with it.
#include "record.h"
#include "files.h"
#include "journal.h"
#include "limit.h"
#include "map.h"
#include "strings.h"
#include "sys.h"
#include "table.h"

typedef struct TryFrame {
    struct TryFrame *prev;
    u64 sp;
    u64 x[12];
    f64 d[8];
} TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);

extern i64 rt_argc;
extern char **rt_argv;
i64 now_ms_(void);
Str *env_(Str *name);
void random_bytes(u8 *p, i64 n);
void rt_err_str(Str *s);
void flushOut(void);
List *list_dir(Str *path);
i64 strEq(Str *a, Str *b);
void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
i64 map_next(void *m, i64 i, i64 n);
u64 map_key(void *m, i64 j);
u64 map_val(void *m, i64 j);
Response *fetch_now(Str *url, Str *method, Str *body, void *headers, f64 timeout, bool public);
void rt_write_all(i64 fd, const u8 *p, i64 n); // core.c

i64 rec_on, rec_run;
bool rec_no_compact, rec_opening;

enum {
    K_HEAD = 1, K_ARGS, K_TIME, /* REC_TOKEN 4 */ K_BYTES = 5, /* REC_HASH 6, REC_CHECK 7, REC_STDIN 8 */
    K_ENV = 9, K_FILE, K_ASK, K_GOT, K_SENT, K_STEP, K_IOFAIL, K_IOFAIL_SERVER, K_SHA, K_WROTE, K_GAP, K_NEXT /* the log is full, another one follows */,
    K_MEMORY /* the run found no memory */, K_UNBEGUN /* there was none even to begin it */, K_LEFT /* it was thrown away until its password is hashed */, K_AGAIN,
    K_UNWRITTEN /* the data file could not be written anew, for whatever reason */,
    K_REQ = 32, K_EVERY, K_ANSWER, K_DONE, K_SYNC, K_LOST, K_STOP, K_BASE, K_SERVE, K_LOOP_END, K_FOREIGN, K_EXIT,
};

enum { HELD_PASSWORD = 1, HELD_BODY = 2, HELD_ENV = 4, HELD_ROWS = 8, HELD_MEMORY = 16, HELD_SMALL = 32 };
enum { WIN = 256 << 10, PLAIN = 32, KS = 256 };
static i64 io_calls;
static const char MAGIC[] = "ZREC0006";

// --- small things ---

// Not for secrets: finds damage, and tells whether two texts are the same.
static inline u64 mix(u64 h, u64 v) {
    h = (h ^ v) * 0x9E3779B97F4A7C15ull;
    return h ^ h >> 32;
}

static inline u64 word(const u8 *p) {
    u64 v;
    __builtin_memcpy(&v, p, 8);
    return v;
}

u64 rec_hash(const u8 *p, i64 n) {
    u64 h = 0x243F6A8885A308D3ull ^ (u64)n;
    i64 i = 0;
    if (n >= 64) { // four chains at once: a multiplication waits for the one before it
        u64 a = h, b = h + 1, c = h + 2, d = h + 3;
        for (; i + 32 <= n; i += 32) a = mix(a, word(p + i)), b = mix(b, word(p + i + 8)), c = mix(c, word(p + i + 16)), d = mix(d, word(p + i + 24));
        h = mix(mix(mix(a, b), c), d);
    }
    for (; i + 8 <= n; i += 8) h = mix(h, word(p + i));
    u64 last = 0;
    for (i64 k = 0; i + k < n; k++) last |= (u64)p[i + k] << (8 * k);
    return mix(mix(h, last), 0x13198A2E03707344ull);
}

static u64 hash_str(Str *s) { return rec_hash(s->p, s->len); }

// ChaCha20 (RFC 8439), four blocks at a time: 256 bytes of the key stream from block `counter` on.
typedef u32 V4 __attribute__((vector_size(16)));
static void chacha(const u32 key[8], const u32 nonce[3], u32 counter, u8 out[KS]) {
    V4 s[16], v[16];
    static const u32 c[4] = {0x61707865, 0x3320646e, 0x79622d32, 0x6b206574};
    for (int i = 0; i < 4; i++) s[i] = (V4){c[i], c[i], c[i], c[i]};
    for (int i = 0; i < 8; i++) s[4 + i] = (V4){key[i], key[i], key[i], key[i]};
    s[12] = (V4){counter, counter + 1, counter + 2, counter + 3};
    for (int i = 0; i < 3; i++) s[13 + i] = (V4){nonce[i], nonce[i], nonce[i], nonce[i]};
    for (int i = 0; i < 16; i++) v[i] = s[i];
#define ROT(x, n) ((x) << (n) | (x) >> (32 - (n)))
#define Q(a, b, c, d)                                                                          \
    v[a] += v[b], v[d] = ROT(v[d] ^ v[a], 16), v[c] += v[d], v[b] = ROT(v[b] ^ v[c], 12),      \
    v[a] += v[b], v[d] = ROT(v[d] ^ v[a], 8), v[c] += v[d], v[b] = ROT(v[b] ^ v[c], 7)
    for (int r = 0; r < 10; r++) {
        Q(0, 4, 8, 12), Q(1, 5, 9, 13), Q(2, 6, 10, 14), Q(3, 7, 11, 15);
        Q(0, 5, 10, 15), Q(1, 6, 11, 12), Q(2, 7, 8, 13), Q(3, 4, 9, 14);
    }
#undef Q
#undef ROT
    V4 *o = (V4 *)out;
    for (int i = 0; i < 16; i++) v[i] += s[i];
    for (int i = 0; i < 16; i += 4) { // four words of each block stand together
        V4 a = __builtin_shufflevector(v[i], v[i + 1], 0, 4, 1, 5), b = __builtin_shufflevector(v[i], v[i + 1], 2, 6, 3, 7);
        V4 c4 = __builtin_shufflevector(v[i + 2], v[i + 3], 0, 4, 1, 5), d = __builtin_shufflevector(v[i + 2], v[i + 3], 2, 6, 3, 7);
        o[i / 4] = __builtin_shufflevector(a, c4, 0, 1, 4, 5), o[4 + i / 4] = __builtin_shufflevector(a, c4, 2, 3, 6, 7);
        o[8 + i / 4] = __builtin_shufflevector(b, d, 0, 1, 4, 5), o[12 + i / 4] = __builtin_shufflevector(b, d, 2, 3, 6, 7);
    }
}

typedef struct Cipher {
    u32 key[8], nonce[3];
    i64 at; // where the bytes in ks belong, or -1
    u8 ks[KS] __attribute__((aligned(16)));
} Cipher;

static inline void stream_at(Cipher *c, i64 at) {
    if (c->at == at) return;
    chacha(c->key, c->nonce, (u32)(at / 64), c->ks);
    c->at = at;
}

static void *map_shared(i64 fd, i64 at, i64 n) {
    i64 r = sys_call(222, 197, 0, n, 3, 1, fd, at);
    return r < 0 && r > -4096 ? 0 : (void *)r;
}

static i64 pwrite_all(i64 fd, const u8 *p, i64 n, i64 at) {
    while (n > 0) {
        i64 r = sys_call(68, 154, fd, (i64)p, n, at, 0, 0);
        if (r == -E_INTR) continue;
        if (r <= 0) return r < 0 ? r : -5;
        p += r, n -= r, at += r;
    }
    return 0;
}

static i64 sys_link(const char *from, const char *to) { return sys_call(37, 9, rt_os == 0 ? -100 : (i64)from, rt_os == 0 ? (i64)from : (i64)to, -100, (i64)to, 0, 0); }

typedef struct Meta {
    u64 ino;
    i64 size;
} Meta;
static bool meta_of(Str *path, Meta *m) {
    u64 st[32] = {0};
    const char *p = cpath(path);
    i64 r = rt_os == 0 ? sys_call(79, 0, -100, (i64)p, (i64)st, 0, 0, 0) : sys_call(0, 338, (i64)p, (i64)st, 0, 0, 0, 0);
    if (r != 0) return false;
    m->ino = st[1], m->size = (i64)st[rt_os == 0 ? 6 : 12];
    return true;
}

static Str *numbered(Str *dir, i64 no, const char *ext) {
    u8 *p;
    Str *s = str_buf(6, &p);
    for (int i = 5; i >= 0; i--) p[i] = (u8)('0' + no % 10), no /= 10;
    return rt_cat(rt_cat(dir, S("/")), rt_cat(s, str_c(ext)));
}

static i64 number_of(Str *name) { // 000012.zrec, 000012.tables; or 0
    i64 n = 0;
    if (name->len < 8 || name->p[6] != '.') return 0;
    for (int i = 0; i < 6; i++) {
        if (name->p[i] < '0' || name->p[i] > '9') return 0;
        n = n * 10 + name->p[i] - '0';
    }
    return n;
}

// The runtime's own strings go to the heap, not into the memory of the request that runs, and what the recorder needs for them
// (little) does not fail because the program has used up its limit. Nothing is made between begin() and end().
#define HEAP_BEGIN bool arena_was = rt_arena_on, reserve_was = rt_reserve(true); rt_arena_on = false
#define HEAP_END rt_arena_on = arena_was, rt_reserve(reserve_was)
// Between these two nothing may be made in the heap: there it could fail, and what the player had to tell would be lost. And no return.
#ifdef ZEPTO_RUNTIME_TESTS // rt_alloc ends the program there
extern bool rt_in_route;
extern TryFrame *rt_try_top;
#define NO_HEAP_BEGIN TryFrame *top_was = rt_try_top; bool in_was = rt_in_route; rt_try_top = 0, rt_in_route = true
#define NO_HEAP_END rt_try_top = top_was, rt_in_route = in_was
#else
#define NO_HEAP_BEGIN
#define NO_HEAP_END
#endif

// --- writing ---

static struct {
    i64 fd, no;          // of the log
    Str *dir;
    i64 limit, log_max;  // bytes of the folder, of one log
    u64 process;
    Cipher c;
    u32 mask_key[8];     // never stored
    i64 masked;          // passwords masked so far
    i64 secret_runs[1024]; // runs whose requests held one, at their number modulo 1024: so many wait at most for a hash
    bool secret_env;     // an environment variable held one
    u8 *zeros;
    u8 *map, *hold;      // the window of the file that is written, and an earlier one that holds the start of the frame
    i64 at, pos;         // where the window begins; where the next byte goes
    u8 *head;            // of the frame that is written, or 0
    i64 head_at, hash_at;
    u64 head_ks, hash;
    i64 runs, first;     // runs begun; the first run of this log
    bool serving, full;
    Str *data;           // the data file
    u8 *pro;             // the frames of main, for the logs that follow
    i64 pro_n;
    bool pro_on, pro_big;
    u64 envs[64];        // hashes of names that are in this log
    i64 nenvs;
    u64 seen[4096];      // hashes of file contents that a player of this log knows
    i64 turn;            // the time at which this turn of the loop first asked for it, or 0
    i64 date, told, same; // the second in the last Date header; the time that the log knows, and how often it was given since
} w;
enum { PRO_MAX = 1 << 20 };

static void rec_abort(Str *why) {
    if (!rec_on) return;
    rec_on = 0, rec_run = 0;
    if (w.map) sys_munmap(w.map, WIN);
    if (w.hold) sys_munmap(w.hold, WIN);
    w.map = w.hold = w.head = 0;
    if (w.fd > 0) sys_close(w.fd);
    w.fd = -1;
    static const char a[] = "recording stopped: ", b[] = "; the program goes on without it\n"; // makes nothing: there may be no memory
    rt_write_all(2, (const u8 *)a, sizeof a - 1), rt_write_all(2, why->p, why->len), rt_write_all(2, (const u8 *)b, sizeof b - 1);
}
static void give_up(const char *why) { // the same for a text that stands in the program: where no frame would catch that there is no memory
    i64 n = 0;
    while (why[n]) n++;
    rec_abort(&(Str){n, (const u8 *)why});
}

// The window [at, at + WIN) of the file, filled with zeros.
static bool window(i64 at) {
    if (!w.zeros) w.zeros = sys_mmap(WIN); // never written
    i64 plain = at == 0 ? PLAIN : 0;       // stands already
    i64 r = w.zeros ? pwrite_all(w.fd, w.zeros, WIN - plain, at + plain) : -12;
    u8 *m = r == 0 ? map_shared(w.fd, at, WIN) : 0;
    if (!m) {
        const char *why = r < 0 ? rt_errno_name(-r) : "the file cannot be mapped";
        give_up(*why ? why : "the file cannot be written");
        return false;
    }
    w.map = m, w.at = at;
    return true;
}

// The check is over the encrypted words of the payload, up to `to`, which is in this window.
static void check_to(i64 to) {
    u64 h = w.hash;
    for (const u8 *p = w.map + (w.hash_at - w.at), *e = w.map + (to - w.at); p < e; p += 8) h = mix(h, word(p));
    w.hash = h, w.hash_at = to;
}

static bool next_window(void) {
    if (w.head) {
        check_to(w.at + WIN);
        if (!w.hold) w.hold = w.map;
        else sys_munmap(w.map, WIN);
    } else {
        sys_munmap(w.map, WIN);
    }
    w.map = 0;
    return window(w.at + WIN);
}

static void put(const void *src, i64 n) {
    const u8 *p = src;
    if (w.pro_on && !w.pro_big) {
        if (w.pro_n + n > PRO_MAX) w.pro_big = true;
        else memcpy(w.pro + w.pro_n, p, (size_t)n), w.pro_n += n;
    }
    while (n > 0) {
        if (!w.map || (w.pos == w.at + WIN && !next_window())) return;
        i64 k = w.pos & (KS - 1), m = KS - k;
        stream_at(&w.c, w.pos - k);
        if (m > n) m = n;
        u8 *d = w.map + (w.pos - w.at);
        const u8 *ks = w.c.ks + k;
        i64 i = 0;
        for (; i + 8 <= m; i += 8) {
            u64 v = word(p + i) ^ word(ks + i);
            __builtin_memcpy(d + i, &v, 8);
        }
        for (; i < m; i++) d[i] = p[i] ^ ks[i];
        p += m, n -= m, w.pos += m;
    }
}

static i64 pro_len_at;

static bool begin(int kind) {
    if (rec_on != REC_WRITE || !w.map) return false;
    w.pos = (w.pos + 7) & ~(i64)7;
    if (w.pos == w.at + WIN && !next_window()) return false;
    i64 k = w.pos & (KS - 1);
    stream_at(&w.c, w.pos - k);
    w.head_ks = word(w.c.ks + k);
    w.head = w.map + (w.pos - w.at), w.head_at = w.pos;
    w.pos += 8;
    w.hash = 0xA4093822299F31D0ull ^ (u64)w.pos, w.hash_at = w.pos;
    if (w.pro_on && !w.pro_big) {
        if (w.pro_n + 8 > PRO_MAX) w.pro_big = true;
        else pro_len_at = w.pro_n, w.pro_n += 8;
    }
    u8 b = (u8)kind;
    put(&b, 1);
    return true;
}

static void end(void) {
    if (!w.map || !w.head) return;
    if (w.pro_on && !w.pro_big) {
        i64 n = w.pro_n - pro_len_at - 8;
        memcpy(w.pro + pro_len_at, &n, 8);
    }
    u64 len = (u64)(w.pos - w.head_at - 8);
    check_to((w.pos + 7) & ~(i64)7);
    w.hash = mix(w.hash, len);
    u64 h = (len | (w.hash ^ w.hash >> 29) << 32) ^ w.head_ks;
    __atomic_store_n((u64 *)w.head, h, __ATOMIC_RELEASE); // the length last, also for one who reads the file meanwhile
    w.head = 0;
    if (w.hold) sys_munmap(w.hold, WIN), w.hold = 0;
}

// Numbers are varints, seven bits a byte.
typedef struct Small {
    i64 n;
    u8 b[88];
} Small;
static inline void num(Small *s, u64 v) {
    while (v >= 128) s->b[s->n++] = (u8)(v | 128), v >>= 7;
    s->b[s->n++] = (u8)v;
}
static void put_small(Small *s) { put(s->b, s->n), s->n = 0; }
static void put_str(Str *s) {
    Small b = {0};
    num(&b, (u64)s->len);
    put_small(&b), put(s->p, s->len);
}

static i64 server_ms(void) { // once in a turn of the loop: it is a system call
    if (!w.turn) {
        i64 was = rec_run;
        rec_run = 0;
        w.turn = now_ms_();
        rec_run = was;
    }
    w.same = 0;
    return w.told = w.told > w.turn ? w.told : w.turn;
}

static void event(int kind, u64 a, bool with_a) {
    if (!begin(kind)) return;
    Small b = {0};
    if (with_a) num(&b, a), put_small(&b);
    end();
}

// --- passwords ---

static u8 low(u8 c) { return c >= 'A' && c <= 'Z' ? c + 32 : c; }

static bool begins(const u8 *p, i64 n, const char *what) { // `what` in small letters
    for (i64 k = 0; what[k]; k++)
        if (k >= n || low(p[k]) != (u8)what[k]) return false;
    return true;
}

static int hex_of(u8 c) { return c >= '0' && c <= '9' ? c - '0' : low(c) >= 'a' && low(c) <= 'f' ? low(c) - 'a' + 10 : -1; }

// Where the next part of a name begins that may be a password's, from i on, or n. A letter written as \u0070 or %70 is
// one too: nobody writes a name so, unless to hide it.
static i64 next_secret(const u8 *p, i64 n, i64 i) {
    const u64 ones = 0x0101010101010101ull, tops = ones << 7;
    for (; i < n; i++) {
        while (i + 8 <= n) { // to the next p, P, % or backslash, eight at a time
            u64 v = word(p + i), a = (v | ones * 32) ^ ones * 'p', b = v ^ ones * '%', c = v ^ ones * 0x5C;
            u64 hit = (((a - ones) & ~a) | ((b - ones) & ~b) | ((c - ones) & ~c)) & tops;
            i += hit ? __builtin_ctzll(hit) >> 3 : 8;
            if (hit) break;
        }
        if (i >= n) break;
        const u8 *q = p + i;
        i64 m = n - i;
        if (low(*q) == 'p') {
            u8 c = m > 1 ? low(q[1]) : 0;
            if (c == 'a' ? (begins(q, m, "pass") && (m == 4 || low(q[4]) < 'a' || low(q[4]) > 'z')) || begins(q, m, "passw") || begins(q, m, "passphrase") || begins(q, m, "passcode") : c == 'w' ? begins(q, m, "pwd") : c == 'i' && begins(q, m, "pin")) return i;
        } else if (*q == '%' || *q == 0x5C) {
            i64 at = *q == '%' ? 1 : begins(q + 1, m - 1, "u00") ? 4 : m;
            if (at + 1 < m && hex_of(q[at]) >= 4 && hex_of(q[at]) <= 7 && hex_of(q[at + 1]) >= 0) {
                int c = low((u8)(hex_of(q[at]) * 16 + hex_of(q[at + 1])));
                if (c >= 'a' && c <= 'z') return i;
            }
        }
    }
    return n;
}

static bool secret_name(const u8 *p, i64 n) {
    if (n > 200) return false;
    for (i64 i = 0; (i = next_secret(p, n, i)) < n; i++) {
        if (begins(p + i, n - i, "pin")) {
            if (n == 3) return true;
        } else if (begins(p + i, n - i, "pass") && (n - i == 4 || low(p[i + 4]) < 'a' || low(p[i + 4]) > 'z')) {
            if (i + 4 == n && (i == 0 || (p[i] == 'P' && p[i - 1] == '_'))) return true; // pass, SMTP_PASS, but not boarding_pass
        } else {
            return true;
        }
    }
    return false;
}

static bool ends_secret(const u8 *p, i64 n) { // DB_PASSWORD, but not PASSWORD_MIN_LENGTH
    static const char words[][12] = {"password", "passwords", "passwd", "passw", "pwd", "pwds", "passphrase", "passcode", "pin", "pass"};
    for (u64 i = 0; i < sizeof words / sizeof *words; i++) {
        i64 k = 0;
        while (words[i][k]) k++;
        if (n >= k && begins(p + n - k, k, words[i])) return true;
    }
    for (i64 i = 0; i < n; i++)
        if (p[i] == 0x5C || p[i] == '%') return true; // escapes: not looked at closely
    return false;
}

// Another character of the same kind. before: the byte in front of it, which says what may follow in UTF-8.
static u8 alike(u8 c, u8 before, u8 r) {
    static const char other[] = "!*-._~:,@$"; // plain in every place where a password may stand (a query with ; is refused)
    if (c >= 'a' && c <= 'z') return (u8)('a' + r % 26);
    if (c >= 'A' && c <= 'Z') return (u8)('A' + r % 26);
    if (c >= '0' && c <= '9') return (u8)('0' + r % 10);
    if (c > ' ' && c < 127) return (u8)other[r % 10];
    if (c >= 0x80 && c < 0xC0 && before != 0xE0 && before != 0xED && before != 0xF0 && before != 0xF4) return (u8)(0x80 | (r & 63));
    return c;
}

// The same for the character that \u1234 stands for: it takes as many bytes as that one did.
static u64 alike_unit(u64 v, u64 r) {
    if (v < 0x80) return alike((u8)v, 0, (u8)r);
    if (v >= 0xD800 && v < 0xDC00) return v; // the first half of a pair: the second one changes
    if (v >= 0xDC00 && v < 0xE000) return 0xDC00 | (r & 1023);
    if (v < 0x1000 || (v >= 0xD000 && v < 0xD800)) return (v & ~63ull) | (r & 63);
    return (v & 0xF000) | (r & 4095);
}

static i64 hex_at(const u8 *p, i64 n, i64 i, i64 digits) { // or -1
    i64 v = 0;
    for (i64 k = i; k < i + digits; k++) {
        if (k >= n || hex_of(p[k]) < 0) return -1;
        v = v * 16 + hex_of(p[k]);
    }
    return v;
}
static void put_hex(u8 *p, i64 digits, u64 v) { // with small letters, or with large ones if some stand there
    u8 a = 'a';
    for (i64 k = 0; k < digits; k++)
        if (p[k] >= 'A' && p[k] <= 'F') a = 'A';
    for (i64 k = digits; k-- > 0; v >>= 4) p[k] = (u8)((v & 15) < 10 ? '0' + (v & 15) : a + (v & 15) - 10);
}

// A text of the same length with the same kinds of characters, so that the rules of the program for passwords say the
// same. style '"': JSON, where \u1234 becomes another one and \n stays; '&': form or query, where %XX does and + stays.
static void mask(u8 *p, i64 n, u8 style) {
    w.masked++;
    u64 h = rec_hash(p, n);
    u32 nonce[3] = {(u32)h, (u32)(h >> 32), (u32)n};
    u8 r[KS] __attribute__((aligned(16)));
    i64 no_hex = -1; // the character that makes an escape a wrong one: it must not become right
    u8 before = 0;
    for (i64 i = 0, k = KS, block = 0; i < n; i++, k++) {
        if (k >= KS) chacha(w.mask_key, nonce, (u32)block, r), block += 4, k = 0;
        u8 c = p[i];
        bool u = style == '"' && c == '\\' && i + 1 < n && p[i + 1] == 'u';
        if (u || (style == '&' && c == '%')) {
            i64 at = i + 1 + u, digits = u ? 4 : 2, v = hex_at(p, n, at, digits);
            if (v >= 0) {
                put_hex(p + at, digits, u ? alike_unit((u64)v, r[k] | (u64)r[k ^ 1] << 8) : alike((u8)v, before, r[k]));
                before = u ? 0 : (u8)v, i = at + digits - 1;
                continue;
            }
            for (no_hex = at; no_hex < n && hex_of(p[no_hex]) >= 0; no_hex++) {}
            before = 0, i = at - 1;
            continue;
        }
        if (style == '"' && c == '\\') { // \n and \" stay
            before = 0, i++;
            continue;
        }
        if (style == '&' && c == '+') {
            before = 0;
            continue;
        }
        p[i] = alike(c, before, r[k]);
        if (i == no_hex && hex_of(p[i]) >= 0) p[i] += 'g' - 'a';
        before = c;
    }
}

static void mask_query(u8 *p, i64 n) { // a=b&password=c
    for (i64 i = 0; i < n;) {
        i64 e = i, eq = -1;
        for (; e < n && p[e] != '&'; e++)
            if (p[e] == '=' && eq < 0) eq = e;
        if (eq >= 0 && secret_name(p + i, eq - i)) mask(p + eq + 1, e - eq - 1, '&');
        i = e + 1;
    }
}

static i64 string_end(const u8 *p, i64 n, i64 i) { // from behind the quote to the closing one
    while (i < n && p[i] != '"') i += p[i] == '\\' ? 2 : 1;
    return i < n ? i : n;
}

static void mask_json(u8 *p, i64 n) {
    for (i64 i = 0; i < n; i++) {
        if (p[i] != '"') continue;
        i64 e = string_end(p, n, i + 1), k = e + 1;
        while (k < n && (p[k] == ' ' || p[k] == '\n' || p[k] == '\t' || p[k] == '\r')) k++;
        if (k < n && p[k] == ':' && secret_name(p + i + 1, e - i - 1)) {
            // everything that is text or digits in the value, also in a list or an object
            i64 depth = 0;
            for (k++; k < n; k++) {
                if (p[k] == '"') {
                    i64 f = string_end(p, n, k + 1);
                    mask(p + k + 1, f - k - 1, '"');
                    k = f;
                } else if (p[k] >= '1' && p[k] <= '9') {
                    i64 f = k;
                    while (f < n && p[f] >= '0' && p[f] <= '9') f++;
                    if (!ends_secret(p + i + 1, e - i - 1)) { // "password_min_length": 8
                        k = f - 1;
                        continue;
                    }
                    mask(p + k, f - k, '"');
                    if (p[k] == '0') p[k] = '1'; // no number begins with 0
                    k = f - 1;
                } else if (p[k] == '[' || p[k] == '{') {
                    depth++;
                } else if (p[k] == ']' || p[k] == '}') {
                    if (--depth <= 0) break;
                } else if (p[k] == ',' && depth == 0) {
                    break;
                }
            }
            if (depth < 0) k--;
            i = k;
            continue;
        }
        i = e;
    }
}

static i64 find_in(const u8 *p, i64 n, i64 from, const char *what) {
    i64 m = 0;
    while (what[m]) m++;
    for (i64 i = from; i + m <= n; i++)
        if (memcmp(p + i, what, (size_t)m) == 0) return i;
    return -1;
}

static void mask_multipart(u8 *p, i64 n) {
    for (i64 at = 0; (at = find_in(p, n, at, "name=")) >= 0;) {
        i64 a = at + 5, e = a;
        bool field = at > 0 && (p[at - 1] == ' ' || p[at - 1] == ';' || p[at - 1] == '\t'); // not filename=
        if (a < n && p[a] == '"') e = string_end(p, n, ++a);
        while (e < n && e >= a && p[a - 1] != '"' && p[e] != ';' && p[e] != '\r') e++;
        bool secret = field && secret_name(p + a, e - a);
        at = e;
        if (!secret) continue;
        i64 from = find_in(p, n, e, "\r\n\r\n");
        if (from < 0) return;
        i64 to = find_in(p, n, from + 4, "\r\n--");
        if (to < 0) to = n;
        mask(p + from + 4, to - from - 4, ' ');
        at = to;
    }
}

static void mask_head(u8 *p, i64 n) {
    i64 i = 0;
    while (i < n && p[i] != '\n' && p[i] != '?') i++;
    if (i < n && p[i] == '?') {
        i64 e = i + 1;
        while (e < n && p[e] != ' ' && p[e] != '\n') e++;
        mask_query(p + i + 1, e - i - 1);
    }
    while (i < n && p[i] != '\n') i++;
    for (i++; i < n;) {
        i64 e = i, colon = -1;
        for (; e < n && p[e] != '\n'; e++)
            if (p[e] == ':' && colon < 0) colon = e;
        if (colon > 0 && secret_name(p + i, colon - i)) {
            i64 a = colon + 1, b = e;
            while (a < b && (p[a] == ' ' || p[a] == '\t')) a++;
            while (b > a && (p[b - 1] == ' ' || p[b - 1] == '\t' || p[b - 1] == '\r')) b--;
            mask(p + a, b - a, ' ');
        }
        i = e + 1;
    }
}

static void mask_body(u8 *p, i64 n) {
    i64 i = 0;
    while (i < n && (p[i] == ' ' || p[i] == '\n' || p[i] == '\r' || p[i] == '\t')) i++;
    if (i == n) return;
    if (p[i] == '{' || p[i] == '[') mask_json(p, n);
    else if (n - i > 2 && p[i] == '-' && p[i + 1] == '-') mask_multipart(p, n);
    else mask_query(p, n);
}

// --- logs and their states ---

static bool copy_path(const char *from, const char *to, i64 max) { // makes nothing in the heap
    i64 a = sys_open(from, oflags(L_CLOEXEC, D_CLOEXEC), 0);
    if (a < 0) return false;
    i64 b = sys_open(to, oflags(L_CREAT | L_TRUNC | L_WRONLY | L_CLOEXEC, D_CREAT | D_TRUNC | D_WRONLY | D_CLOEXEC), 0600);
    u8 *buf = b < 0 ? 0 : sys_mmap(1 << 20);
    bool ok = buf != 0;
    for (i64 at = 0; ok && (max < 0 || at < max);) {
        i64 k = max < 0 || max - at > 1 << 20 ? 1 << 20 : max - at;
        i64 r = sys_read(a, buf, k);
        if (r == -E_INTR) continue;
        if (r == 0) break;
        ok = r > 0 && pwrite_all(b, buf, r, at) == 0;
        at += r;
    }
    if (buf) sys_munmap(buf, 1 << 20);
    sys_close(a);
    if (b >= 0) sys_close(b);
    return ok;
}
static bool copy_file(Str *from, Str *to, i64 max) { return copy_path(cpath(from), cpath(to), max); }

// Deletes the oldest logs until the folder is within the limit. A state that is still the data file itself costs nothing.
static bool in_use(i64 no);
static __attribute__((noinline)) void prune_now(void) {
    List *l = list_dir(w.dir);
    Meta live = {0, 0}, m;
    if (w.data) meta_of(w.data, &live);
    i64 total = 0;
    u64 last = 0;
    i64 *size = rt_alloc(8 * (l->len + 1), ATOMIC);
    for (i64 i = 0; i < l->len; i++) {
        Str *name = (Str *)list_get(l, i);
        if (!number_of(name) || !meta_of(rt_cat(rt_cat(w.dir, S("/")), name), &m)) continue;
        size[i] = m.size;
        if (str_endswith(name, S(".tables")) && (m.ino == live.ino || m.ino == last)) size[i] = 0; // names are sorted: links to one file stand together
        else if (str_endswith(name, S(".tables"))) last = m.ino;
        total += size[i];
    }
    for (i64 i = 0; i < l->len && total > w.limit - w.log_max; i++) { // room for the log that has just begun
        Str *name = (Str *)list_get(l, i);
        i64 no = number_of(name);
        if (!no || no == w.no || in_use(no)) continue;
        // Both files of a log go together, and its state after it: a kill between the two must not leave a log that has none.
        i64 r;
        bool two = i + 1 < l->len && number_of((Str *)list_get(l, i + 1)) == no;
        if (two && (r = sys_unlink(cpath(numbered(w.dir, no, ".zrec")))) < 0 && r != -2) { // (names are sorted: the state comes first)
            i++; // -2, ENOENT: another process that records into the folder was faster
            continue;
        }
        if (two) total -= size[i + 1];
        if ((r = sys_unlink(cpath(rt_cat(rt_cat(w.dir, S("/")), name)))) == 0 || r == -2) total -= size[i];
        i += two;
    }
}

static __attribute__((noinline)) Str *prune_try(void) {
    TryFrame f;
    Str *e = rt_try_enter(&f);
    if (e) return e;
    prune_now();
    rt_try_leave(&f);
    return 0;
}
static void prune(void) {
    HEAP_BEGIN;
    Str *e = prune_try();
    if (e) rec_abort(e); // a folder that cannot be listed any more: nothing would keep its size within the limit
    HEAP_END;
}

static void put_nonce(u8 *plain) {
    memcpy(plain, MAGIC, 8);
    random_bytes(plain + 8, 12);
    memset(plain + 20, 0, 4);
    memcpy(plain + 24, &w.process, 8);
}

// The log that a process writes is locked: another one that records into the same folder does not delete it.
static i64 lock(i64 fd) { return sys_call(32, 131, fd, 6, 0, 0, 0, 0); } // LOCK_EX | LOCK_NB
static bool in_use(i64 no) {
    i64 fd = sys_open(cpath(numbered(w.dir, no, ".zrec")), oflags(L_CLOEXEC, D_CLOEXEC), 0);
    if (fd < 0) return false;
    i64 r = lock(fd);
    sys_close(fd);
    return r == -(rt_os == 0 ? 11 : 35); // EWOULDBLOCK; a disk that knows no locks keeps nothing from being deleted
}
// The highest number in the folder: the order of the numbers is that of the time, also with several processes.
static __attribute__((noinline)) i64 highest_now(Str *dir) {
    List *l = list_dir(dir);
    i64 top = 0;
    for (i64 i = 0; i < l->len; i++) {
        i64 no = number_of((Str *)list_get(l, i));
        if (no > top) top = no;
    }
    return top;
}
static __attribute__((noinline)) i64 highest(Str *dir) {
    TryFrame f;
    if (rt_try_enter(&f)) return 0;
    i64 top = highest_now(dir);
    rt_try_leave(&f);
    return top;
}

static void close_log(void) {
    if (!w.map) return;
    sys_munmap(w.map, WIN);
    w.map = 0;
    sys_call(46, 201, w.fd, w.pos, 0, 0, 0, 0); // ftruncate
    sys_close(w.fd);
    w.fd = -1;
}

static bool new_log(void) {
    u8 plain[PLAIN];
    put_nonce(plain);
    HEAP_BEGIN;
    i64 no = highest(w.dir), before = w.no; // before: the last log of this process, or 0. A player sees by it that none is missing.
    rt_reserve(true);                       // an error that highest() caught has ended it
    Str *limit = rt_limit_text();
    HEAP_END;
    if (before > no) no = before;
    i64 fd;
    do fd = sys_open(cpath(numbered(w.dir, ++no, ".zrec")), oflags(L_CREAT | L_RDWR | L_CLOEXEC | 0x80, D_CREAT | D_RDWR | D_CLOEXEC | 0x800), 0600); // O_EXCL
    while (fd == -17); // EEXIST
    for (int i = 0; fd >= 0 && i < 1000 && lock(fd) < 0; i++) {} // another process may be looking at it just now
    i64 r = fd < 0 ? fd : pwrite_all(fd, plain, PLAIN, 0);
    if (r < 0) {
        if (fd >= 0) sys_close(fd);
        return rec_abort(rt_sprintf("%s: %s", numbered(w.dir, no, ".zrec"), rt_errno_text(-r))), false;
    }
    if (w.map) { // only now, when it exists, the log before it says that another one follows: a kill -9 in between leaves no riddle
        event(K_NEXT, 0, false);
        if (!rec_on) return sys_close(fd), false;
        close_log();
    }
    w.fd = fd, w.no = no;
    memcpy(w.c.nonce, plain + 8, 12), w.c.at = -1;
    if (!window(0)) return false;
    w.pos = PLAIN, w.head = 0;
    w.nenvs = 0, w.first = w.runs;
    memset(w.seen, 0, sizeof w.seen);
    if (!begin(K_HEAD)) return false;
    Small b = {0};
    num(&b, 1), num(&b, (u64)w.no), num(&b, (u64)w.runs), num(&b, (u64)server_ms()), num(&b, (u64)rt_os), num(&b, (u64)before), num(&b, rt_limit), num(&b, rt_limit_one);
    put_small(&b), put_str(limit);
    end();
    w.told = 0;
    return true;
}

// The state that this log begins with. lines: the counter of the running process (journal.c), or -1 for one that starts.
static bool base(i64 size, i64 lines) {
    Str *to = numbered(w.dir, w.no, ".tables");
    Meta m;
    bool there = meta_of(w.data, &m);
    if (there) {
        if (size < 0) size = m.size;
        i64 r = sys_link(cpath(w.data), cpath(to));
        if (r < 0 && lines >= 0 && size > 32 << 20)
            return give_up("the folder is not on the disk of the data, and copying the state again would hold up the service"), false;
        if (r < 0 && !copy_file(w.data, to, size)) return rec_abort(rt_sprintf("%s cannot be written", to)), false;
    }
    if (!begin(K_BASE)) return false;
    Small b = {0};
    num(&b, there), num(&b, there ? (u64)size : 0), num(&b, (u64)(lines + 1));
    put_small(&b);
    end();
    return true;
}

// A variable for the recorder itself: no event of the program.
static Str *env_now(Str *name) {
    i64 was = rec_run;
    rec_run = 0;
    Str *v = env_(name);
    rec_run = was;
    return v;
}

static bool hex_key(Str *path, u8 key[32]) {
    Meta m;
    if (!meta_of(path, &m)) {
        random_bytes(key, 32);
        u8 t[65];
        for (int i = 0; i < 64; i++) t[i] = (u8)"0123456789abcdef"[key[i / 2] >> (i % 2 ? 0 : 4) & 15];
        t[64] = '\n';
        i64 fd = sys_open(cpath(path), oflags(L_CREAT | L_WRONLY | L_CLOEXEC | 0x80, D_CREAT | D_WRONLY | D_CLOEXEC | 0x800), 0600);
        if (fd < 0) return false;
        i64 r = pwrite_all(fd, t, 65, 0);
        sys_close(fd);
        return r == 0;
    }
    i64 fd = sys_open(cpath(path), oflags(L_CLOEXEC, D_CLOEXEC), 0);
    u8 t[64];
    if (fd < 0) return false;
    i64 r = sys_read(fd, t, 64);
    sys_close(fd);
    for (int i = 0; i < 64 && r == 64; i++) {
        int v = t[i] >= '0' && t[i] <= '9' ? t[i] - '0' : t[i] >= 'a' && t[i] <= 'f' ? t[i] - 'a' + 10 : -1;
        if (v < 0) return false;
        key[i / 2] = (u8)(i % 2 ? key[i / 2] | v : v << 4);
    }
    return r == 64;
}

static void play_start(Str *log);
static bool env_secret(Str *name, Str *v);
static void play_end(void);

// The run that is running began in an earlier log than this one.
static bool foreign(void) { return rec_run > 1 && rec_run - 1 < w.first; }

static Str *trimmed(Str *dir) {
    while (dir->len > 1 && dir->p[dir->len - 1] == '/') dir = str_new(dir->p, dir->len - 1);
    return dir;
}

// Makes the folder and the key: 0, or what went wrong.
static __attribute__((noinline)) void open_folder_now(Str *dir, Str *keyfile) {
    make_dirs(dir, 0700);
    if (!hex_key(keyfile, (u8 *)w.c.key)) failf("%s: no key can be read from it or written to it", keyfile);
}
static __attribute__((noinline)) Str *open_folder(Str *dir, Str *keyfile) {
    TryFrame f;
    Str *e = rt_try_enter(&f);
    if (e) return e;
    open_folder_now(dir, keyfile);
    rt_try_leave(&f);
    return 0;
}

void rec_start(void) {
    Str *log = env_(S("ZEPTO_REPLAY")), *dir = env_(S("ZEPTO_RECORD"));
    if (log) {
        play_start(log);
        return;
    }
    if (!dir) return;
    dir = w.dir = trimmed(dir);
    Str *mb = env_(S("ZEPTO_RECORD_MB"));
    i64 limit = 0;
    for (i64 i = 0; mb && i < mb->len && mb->p[i] >= '0' && mb->p[i] <= '9' && limit < 1 << 20; i++) limit = limit * 10 + mb->p[i] - '0';
    if (limit < 4) limit = 64;
    w.limit = limit << 20;
    w.log_max = w.limit / 8 > 16 << 20 ? 16 << 20 : w.limit / 8;
    Str *keyfile = rt_cat(dir, S(".key")), *e = open_folder(dir, keyfile);
    if (e) {
        rec_on = REC_WRITE;
        rec_abort(e);
        return;
    }
    u64 ignore[4] = {1, 0, 0, 0}; // SIGXFSZ, as in journal.c
    if (rt_os == 0) sys_call(134, 0, 25, (i64)ignore, 0, 8, 0, 0);
    else sys_call(0, 46, 25, (i64)ignore, 0, 0, 0, 0);
    random_bytes((u8 *)w.mask_key, 32), random_bytes((u8 *)&w.process, 8);
    w.pro = sys_mmap(PRO_MAX);
    rec_on = REC_WRITE;
    rt_limit_look(); // each log says how much memory the service may have
    if (!w.pro || !new_log()) return;
    prune();
    if (!rec_on) return;
    rt_err_str(rt_sprintf("recording to %s (encrypted; the key is in %s)\n", dir, keyfile));
    w.pro_on = true;
    if (begin(K_ARGS)) {
        Small b = {0};
        num(&b, (u64)(rt_argc > 1 ? rt_argc - 1 : 0)), put_small(&b);
        for (i64 i = 1; i < rt_argc; i++) put_str(str_c(rt_argv[i]));
        end();
    }
    if (rec_on) rec_run = 1;
}

static __attribute__((noinline)) void next_log(void) {
    if (!new_log()) return;
    for (i64 at = 0; at < w.pro_n;) { // what main did
        i64 n;
        memcpy(&n, w.pro + at, 8);
        if (!begin(w.pro[at + 8])) break;
        put(w.pro + at + 9, n - 1);
        end();
        at += 8 + n;
    }
    Str *path;
    i64 size, *lines;
    journal_peek(&path, &size, &lines);
    if (path) base(size, *lines);
    event(K_SERVE, 0, false);
    if (rec_on) prune();
}
static __attribute__((noinline)) Str *try_next_log(void) {
    TryFrame f;
    Str *e = rt_try_enter(&f);
    if (e) return e;
    next_log();
    rt_try_leave(&f);
    return 0;
}

void rec_turn(bool busy) {
    w.turn = 0;
    if (w.pos <= w.log_max || (busy && w.pos <= 2 * w.log_max) || w.pro_big || !w.serving) {
        if (w.pro_big && w.pos > w.limit) give_up("the folder is full, and what the program did before serve() is too long to begin a new log with");
        return;
    }
    HEAP_BEGIN;
    Str *e = try_next_log();
    if (e) rec_abort(e); // there is no memory, not even for this: the service goes on
    HEAP_END;
}

bool rec_fault(u64 addr) {
    u8 *m = w.map && addr - (u64)w.map < WIN ? w.map : w.hold && addr - (u64)w.hold < WIN ? w.hold : 0;
    if (!m) return false;
    // The file was cut by someone, or the disk failed: writing goes on into memory, and the recording ends at the next frame.
    i64 r = sys_call(222, 197, (i64)m, WIN, 3, rt_os == 0 ? 0x32 : 0x1012, -1, 0);
    w.log_max = 0, w.full = true;
    return r == (i64)m;
}

// --- playing back: reading ---

typedef struct Ev {
    const u8 *p; // behind the kind
    i64 n;
    i64 run; // as rec_run; 0: of the server
    i64 ms;  // the time that it tells, or 0
    i64 next; // the next event of the same run, or 0
    int kind;
    bool used;
} Ev;

static struct {
    bool loose; // for programs that are not the recorded one
    bool clock; // loose, but with the recorded clock: does the program do what was recorded?
    Ev *ev;
    i64 nev, at;   // the event of the schedule that is played
    i64 nruns, first;
    i64 *head, *ans;  // by run: the first event that is not used; the answer. (rec_run counts from 1.)
    u8 *answered, *finished; // finished: its end is in the recording
    u8 *held;      // by run, bits of HELD_: what the recording does not have of its request
    bool rows_off; // the data file cannot be the recorded one any more
    bool held_env; // a password stood in the environment
    bool short_of; // a run has run out of memory
    bool small;    // the playback did, where this machine has less than the service had
    i64 *made;     // tokens that were made up, by run
    i64 *again;    // by run: the event at which its last attempt begins (K_AGAIN), or 0
    u8 *left;      // by run: 1 it waits for its password to be hashed, 2 too many did, so the server answered
    u64 all, one;  // the limits for memory: what the service had, or this machine has if that is less
    u64 most;      // for a run that is known to have had enough
    u64 had;       // what the service might take
    Str *all_words, *most_words;
    i64 ms, reads, same, date;
    i64 out;       // the report
    u8 *want;      // by run: the kind of event that it waits for
    i64 envs[256], nenvs;
    struct { i64 e, call; } iofail[16]; // of the server's own calls of the data file, for the step that is played next
    i64 niofail;
    i64 end;       // no event stands behind this one
    Str *dir, *data;
    i64 log, bases, base_size, base_lines;
    i64 everys[64];
    i64 *nos;      // the numbers of the logs of this process
    bool base_there, ended, stopped;
    i64 show[64], nshow;
    bool show_all;
    struct Kept { u64 hash; const u8 *p; i64 n; } *kept;
    i64 nkept;
    u64 last_hash;
    i64 sent_n; u64 sent;
    i64 damaged; // the place in the last log that was read, or 0
    bool full;   // the log that was read last says that another one follows
    Str *hole;   // why the playback ends before the last log
} pl;

typedef struct In {
    const u8 *p, *e;
} In;
static u64 rnum(In *in) {
    u64 v = 0;
    for (int s = 0; in->p < in->e && s < 64; s += 7) {
        u8 b = *in->p++;
        v |= (u64)(b & 127) << s;
        if (b < 128) break;
    }
    return v;
}
static Str *rstr(In *in) {
    i64 n = (i64)rnum(in);
    if (n < 0 || n > in->e - in->p) n = in->e - in->p;
    in->p += n;
    return str_new(in->p - n, n);
}
static In in_of(Ev *e) { return (In){e->p, e->p + e->n}; }

static _Noreturn void play_die(Str *s) {
    flushOut();
    rt_err_str(rt_sprintf("zepto replay: %s\n", s));
    sys_exit(4);
}

// What the player says: JSON, a line each. It goes through places of its own and not through the heap, for a playback gives the
// program the memory that the service had, and nothing that the player says may come out of that.
static struct {
    i64 n;
    bool some;
    u8 b[1 << 14];
} line;
static void line_out(void) {
    for (i64 at = 0; at < line.n;) {
        i64 r = sys_write(pl.out, line.b + at, line.n - at);
        if (r == -E_INTR) continue;
        if (r <= 0) break;
        at += r;
    }
    line.n = 0;
}
static void line_add(const u8 *p, i64 n) {
    while (n > 0) {
        if (line.n == sizeof line.b) line_out();
        i64 k = (i64)sizeof line.b - line.n;
        if (k > n) k = n;
        memcpy(line.b + line.n, p, (u64)k);
        line.n += k, p += k, n -= k;
    }
}
static void line_c(const char *s) {
    i64 n = 0;
    while (s[n]) n++;
    line_add((const u8 *)s, n);
}
static void key(const char *k) { line_c(line.some ? ", \"" : "{\""), line_c(k), line_c("\": "), line.some = true; }
static void say(void) { line_c("}\n"), line_out(), line.some = false; } // the end of the line
enum { DIGITS = 24 };
static int digits(u8 *t, i64 v) { // at the end of t; gives where they begin
    int i = DIGITS;
    u64 n = v < 0 ? 0 - (u64)v : (u64)v;
    do t[--i] = (u8)('0' + n % 10);
    while (n /= 10);
    if (v < 0) t[--i] = '-';
    return i;
}
static void say_num(const char *k, i64 v) {
    u8 t[DIGITS];
    int i = digits(t, v);
    key(k), line_add(t + i, DIGITS - i);
}
static void say_part(const u8 *p, i64 n) { // of a text, between its quotes
    enum { PART = 2000 };
    static u8 room[6 * PART + 64]; // the most that a part becomes, so json_add_str never asks for more
    while (n > 0) {
        i64 m = n;
        if (m > PART) { // not in the middle of a character
            for (m = PART; m > PART - 3 && (p[m] & 0xC0) == 0x80;) m--;
            if ((p[m] & 0xC0) == 0x80) m = PART; // four bytes that only go on: no character reaches over this place
        }
        Buf b = {0};
        b.p = room, b.cap = sizeof room;
        Str part = {m, p};
        json_add_str(&b, &part);
        line_add(b.p + 1, b.n - 2); // without its quotes
        p += m, n -= m;
    }
}
static void say_bytes(const char *k, const u8 *p, i64 n) { key(k), line_c("\""), say_part(p, n), line_c("\""); }
static void say_str(const char *k, Str *s) { say_bytes(k, s->p, s->len); }
static void say_hash(const char *k, u64 h) {
    u8 t[16];
    for (int i = 0; i < 16; i++) t[i] = (u8)"0123456789abcdef"[h >> (60 - 4 * i) & 15];
    say_bytes(k, t, 16);
}

static u8 *read_whole(Str *path, i64 *n) {
    Meta m;
    if (!meta_of(path, &m)) return 0;
    i64 fd = sys_open(cpath(path), oflags(L_CLOEXEC, D_CLOEXEC), 0);
    if (fd < 0) return 0;
    u8 *p = sys_mmap((u64)m.size + 16); // zeros behind it
    i64 at = 0;
    while (p && at < m.size) {
        i64 r = sys_read(fd, p + at, m.size - at < 1 << 28 ? m.size - at : 1 << 28);
        if (r <= 0) break;
        at += r;
    }
    sys_close(fd);
    *n = at;
    return p;
}

static void add_event(int kind, const u8 *p, i64 n, i64 run) {
    if (pl.ev) pl.ev[pl.nev] = (Ev){p, n, run, 0, 0, kind, false};
    pl.nev++;
}

// Reads the frames of one log. follows: an earlier log of the same process stands before it, so its beginning is left out.
static i64 whole_end;
// The number of the log that the same process wrote before this one, 0: none, -1: the head cannot be read.
static i64 log_before(const u8 *f, i64 n) {
    i64 len = PLAIN + 8 < n ? (i64)(u32)word(f + PLAIN) : 0;
    if (len == 0 || PLAIN + 8 + len > n || f[PLAIN + 8] != K_HEAD) return -1;
    In in = {f + PLAIN + 9, f + PLAIN + 8 + len};
    for (int i = 0; i < 5; i++) rnum(&in);
    return (i64)rnum(&in);
}

// A log in which nothing stands but its head: the service was killed when it had just begun it, or goes on while the log was copied.
static bool only_begun(const u8 *f, i64 n) {
    if (n > WIN || (n >= PLAIN + 8 && word(f + PLAIN))) return false;
    for (i64 i = PLAIN + 128; i < n; i++) { // (the first record gets its length last)
        if (f[i]) return false;
    }
    return true;
}

// Does the log end by saying that another one follows? If not, and there is one, it has lost its end.
static bool has_next(const u8 *f, i64 n) {
    int kind = 0;
    for (i64 at = PLAIN; at + 8 <= n; at = (at + 7) & ~(i64)7) {
        i64 len = (i64)(u32)word(f + at);
        if (len == 0 || at + 8 + len > n) break;
        kind = f[at + 8];
        at += 8 + len;
    }
    return kind == K_NEXT;
}

static void read_log(const u8 *f, i64 n, bool follows) {
    static i64 cur;
    pl.full = false;
    bool skip = follows;
    if (!follows) cur = 1;
    i64 at = PLAIN;
    for (;;) {
        at = (at + 7) & ~(i64)7;
        if (at + 8 > n) break;
        u64 h = word(f + at);
        i64 len = (i64)(u32)h;
        if (h == 0 || len == 0 || at + 8 + len > n) break;
        int kind = f[at + 8];
        In in = {f + at + 9, f + at + 8 + len};
        const u8 *p = in.p;
        at += 8 + len;
        if (skip && kind != K_BASE) {
            if (kind == K_SERVE) skip = false, cur = 0;
            continue;
        }
        i64 run = cur;
        if (kind == K_REQ || kind == K_EVERY || kind == K_GOT || kind == K_STEP || kind == K_DONE || kind == K_FOREIGN || kind == K_AGAIN || kind == K_LEFT || kind == K_UNBEGUN || kind == K_MEMORY) run = cur = (i64)rnum(&in) + 1;
        else if (kind == K_ANSWER) run = (i64)rnum(&in) + 1;
        else if (kind == K_EXIT) run = 1;
        else if (kind == K_LOOP_END) run = 0, cur = 1;
        else if (kind == K_SERVE) run = 0, cur = 0;
        else if (kind > 31 || kind == K_HEAD || kind == K_ARGS || kind == K_IOFAIL_SERVER) run = 0;
        if (kind == K_HEAD) {
            rnum(&in), rnum(&in);
            pl.first = (i64)rnum(&in);
            rnum(&in), rnum(&in), rnum(&in);
            u64 all = rnum(&in), one = rnum(&in);
            if (all && one) pl.all = pl.had = all, pl.one = one, pl.all_words = rstr(&in);
            continue;
        }
        if (kind == K_NEXT) {
            pl.full = true;
            continue;
        }
        if (kind == K_BASE && !follows) {
            pl.base_there = rnum(&in) != 0, pl.base_size = (i64)rnum(&in), pl.base_lines = (i64)rnum(&in) - 1;
            continue;
        }
        bool of_server = kind == K_REQ || kind == K_EVERY || kind == K_LEFT || kind == K_AGAIN || kind == K_UNBEGUN; // never main
        if (run < of_server * 2 || run > pl.first + pl.nev + 2) play_die(S("the recording holds a run that cannot be"));
        if (run > pl.nruns) pl.nruns = run;
        add_event(kind, p, f + at - p, run);
    }
    whole_end = at;
}

// Decrypts the frames in place, up to the last whole one; what follows becomes zero.
// Gives the place of a record that is damaged, or 0. (A record that a crash cut off has no length yet.)
static i64 decrypt(u8 *f, i64 n, Cipher *c) {
    i64 at = PLAIN, damaged = 0;
    while (at + 8 <= n) {
        i64 k = at & (KS - 1);
        stream_at(c, at - k);
        u64 raw = word(f + at), h = raw ^ word(c->ks + k);
        i64 len = (i64)(u32)h, pad = (len + 7) & ~(i64)7;
        if (raw == 0) break;
        damaged = at;
        if (len == 0 || len > n - at - 8) break;
        u64 sum = 0xA4093822299F31D0ull ^ (u64)(at + 8);
        for (i64 i = 0; i < pad; i += 8) sum = mix(sum, word(f + at + 8 + i)); // zeros stand behind the file
        sum = mix(sum, (u64)len);
        if ((u32)(h >> 32) != (u32)(sum ^ sum >> 29)) break;
        damaged = 0;
        memcpy(f + at, &h, 8);
        for (i64 i = at + 8, e = at + 8 + len; i < e;) {
            i64 o = i & (KS - 1), m = KS - o < e - i ? KS - o : e - i;
            stream_at(c, i - o);
            for (i64 j = 0; j < m; j++) f[i + j] ^= c->ks[o + j];
            i += m;
        }
        at += 8 + pad;
    }
    if (at < n) memset(f + at, 0, (size_t)(n - at));
    return damaged;
}

static void keep(const u8 *p, i64 n) {
    u64 h = rec_hash(p, n) | 1;
    i64 i = (i64)(h % 65536);
    while (pl.kept[i].hash && pl.kept[i].hash != h) i = (i + 1) % 65536;
    if (pl.kept[i].hash || pl.nkept > 60000) return; // known, or too many
    pl.kept[i] = (struct Kept){h, p, n}, pl.nkept++;
}

static bool shown(i64 rec) { // with everything there is to say about it; and with copies of the data file, unless all are
    for (i64 i = 0; i < pl.nshow; i++)
        if (pl.show[i] == rec - 1) return true;
    return pl.show_all;
}

static void limits(void);
static void play_start(Str *log) {
    rec_on = REC_PLAY;
    Str *mode = env_(S("ZEPTO_REPLAY_MODE")), *out = env_(S("ZEPTO_REPLAY_OUT")), *k = env_(S("ZEPTO_REPLAY_KEY")), *show = env_(S("ZEPTO_REPLAY_SHOW"));
    pl.clock = mode && strEq(mode, S("check"));
    pl.loose = pl.clock || (mode && strEq(mode, S("loose")));
    pl.show_all = show && strEq(show, S("all"));
    for (i64 i = 0; show && !pl.show_all && i < show->len && pl.nshow < 64;) {
        i64 v = 0;
        while (i < show->len && show->p[i] != ',') v = v * 10 + (show->p[i++] - '0');
        pl.show[pl.nshow++] = v, i++;
    }
    Str *map = env_(S("ZEPTO_REPLAY_EVERYS")); // by the number of an `every` in the recorded program: its number in this one
    for (i64 i = 0; i < 64; i++) pl.everys[i] = i;
    for (i64 i = 0, k = 0; map && i < map->len && k < 64; i++, k++) {
        bool none = map->p[i] == '-';
        i64 v = 0;
        for (i += none; i < map->len && map->p[i] != ','; i++) v = v * 10 + (map->p[i] - '0');
        pl.everys[k] = none ? -1 : v;
    }
    pl.out = !out ? 2 : sys_open(cpath(out), oflags(L_CREAT | L_TRUNC | L_WRONLY | L_CLOEXEC, D_CREAT | D_TRUNC | D_WRONLY | D_CLOEXEC), 0600);
    if (pl.out < 0) play_die(rt_sprintf("%s cannot be written", out));
    // log is DIR/000007.zrec
    i64 slash = str_rfind(log, S("/"));
    pl.log = number_of(slash < 0 ? log : str_new(log->p + slash + 1, log->len - slash - 1));
    if (!pl.log) play_die(rt_sprintf("%s: a log is called 000001.zrec", log));
    pl.dir = slash < 0 ? S(".") : str_new(log->p, slash);
    static Cipher c;
    if (!k) k = rt_cat(pl.dir, S(".key"));
    Meta m;
    if (!meta_of(k, &m) || !hex_key(k, (u8 *)c.key)) play_die(rt_sprintf("%s: there is no key; without it the recording cannot be read", k));
    enum { MAX_LOGS = 4096 };
    u8 **files = sys_mmap(8 * MAX_LOGS);
    i64 *sizes = sys_mmap(8 * MAX_LOGS), nfiles = 0;
    u64 process = 0;
    pl.nos = sys_mmap(8 * MAX_LOGS);
    i64 top = highest(pl.dir), lost = 0;
    bool cut = false, begun = false; // the last log of this process is only begun
    if (top < pl.log) top = pl.log;
    for (i64 no = pl.log; nfiles < MAX_LOGS && no <= top; no++) { // this log, and those that the same process wrote after it
        Str *path = numbered(pl.dir, no, ".zrec");
        i64 n = 0;
        u8 *f = read_whole(path, &n);
        if (!f || n < PLAIN || memcmp(f, MAGIC, 8) != 0) {
            if (nfiles == 0) play_die(rt_sprintf("%s: this is no recording", path));
            continue; // of whom, nobody knows: the next log of this process tells whether it was one of its own
        }
        if (nfiles == 0) process = word(f + 24);
        if (nfiles == 0 && only_begun(f, n)) play_die(rt_sprintf("%s: nothing is in this log: the program was killed when it had just begun it", path));
        if (word(f + 24) != process) { // another process recorded into the folder at the same time
            sys_munmap(f, (u64)n + 16);
            continue;
        }
        if (nfiles && (begun = only_begun(f, n))) continue;
        memcpy(c.nonce, f + 8, 12), c.at = -1;
        i64 damaged = decrypt(f, n, &c);
        if (nfiles && (log_before(f, n) != pl.nos[nfiles - 1] || !has_next(files[nfiles - 1], sizes[nfiles - 1]))) { // a hole: what is behind it does not follow from what is known
            lost = no, cut = log_before(f, n) == pl.nos[nfiles - 1];
            break;
        }
        files[nfiles] = f, sizes[nfiles] = n, pl.nos[nfiles++] = no;
        if ((pl.damaged = damaged)) { // what later logs say does not follow from what is known: they are played by themselves
            break;
        }
    }
    for (int pass = 0; pass < 2; pass++) { // counted first, then read
        pl.nev = 1; // 0: no event
        for (i64 i = 0; i < nfiles; i++) read_log(files[i], sizes[i], i > 0);
        if (pass == 0 && pl.nev == 1 && log_before(files[0], sizes[0]) < 0) play_die(rt_sprintf("%s: nothing can be read with the key in %s", log, k));
        if (pass == 0) pl.ev = sys_mmap((u64)(pl.nev + 1) * sizeof(Ev));
    }
    if (lost && cut) pl.hole = rt_sprintf("the end of log %d is missing; log %d by itself, given instead of the folder, plays what is behind it", pl.nos[nfiles - 1], lost);
    else if (lost) pl.hole = rt_sprintf("a log between %d and %d is missing or cannot be read; log %d by itself, given instead of the folder, plays what is behind it", pl.nos[nfiles - 1], lost, lost);
    else if (pl.full && !begun && !pl.damaged) pl.hole = rt_sprintf("the log that followed %d is missing or cannot be read", pl.nos[nfiles - 1]);
    i64 nr = pl.nruns + 2;
    pl.head = sys_mmap(8 * (u64)nr), pl.ans = sys_mmap(8 * (u64)nr), pl.made = sys_mmap(8 * (u64)nr), pl.again = sys_mmap(8 * (u64)nr), pl.left = sys_mmap((u64)nr), pl.answered = sys_mmap((u64)nr), pl.finished = sys_mmap((u64)nr), pl.held = sys_mmap((u64)nr), pl.want = sys_mmap((u64)nr);
    pl.kept = sys_mmap(65536 * sizeof(struct Kept));
    i64 *last = sys_mmap(8 * (u64)nr);
    for (i64 i = 1; i < pl.nev; i++) {
        Ev *e = &pl.ev[i];
        In in = in_of(e);
        if (e->kind == K_TIME) e->ms = (i64)rnum(&in);
        if (e->kind == K_REQ || e->kind == K_EVERY || e->kind == K_GOT || e->kind == K_STEP || e->kind == K_AGAIN) rnum(&in), e->ms = (i64)rnum(&in);
        if (e->kind == K_ANSWER) {
            pl.ans[e->run] = i;
            continue;
        }
        if (e->kind == K_DONE || e->kind == K_EXIT || e->kind == K_UNBEGUN) pl.finished[e->run] = 1;
        if (e->kind == K_LEFT || e->kind == K_AGAIN) { // what it did before does not count (password.h). Its variables of the environment are known all the same.
            for (i64 k = pl.head[e->run]; k; k = pl.ev[k].next) pl.ev[k].used = true;
            pl.head[e->run] = last[e->run] = 0;
            if (e->kind == K_AGAIN) pl.again[e->run] = i, pl.left[e->run] = 0;
            else rnum(&in), pl.left[e->run] = rnum(&in) ? 2 : 1;
        }
        if (e->kind == K_ENV) {
            Str *name = rstr(&in);
            if (in.p < in.e && env_secret(name, rstr(&in))) pl.held_env = true;
            if (pl.nenvs < 256) pl.envs[pl.nenvs++] = i;
        }
        if (e->kind == K_REQ) {
            rnum(&in);
            u64 flags = rnum(&in), a = rnum(&in), n = rnum(&in);
            if (a > (u64)(in.e - in.p) || n > (u64)(in.e - in.p) - a) play_die(S("the recording holds a request that cannot be"));
            if (flags & REC_MASKED) pl.held[e->run] |= HELD_PASSWORD;
            if (flags & REC_UNKEPT) pl.held[e->run] |= HELD_BODY;
        }
        if (e->kind == K_FILE) {
            rnum(&in), rnum(&in), rnum(&in), rstr(&in);
            if (rnum(&in) == 1) {
                i64 n = (i64)rnum(&in);
                if (n <= in.e - in.p) keep(in.p, n);
            }
        }
        if (!e->run || e->kind == K_REQ || e->kind == K_EVERY || e->kind == K_LEFT || e->kind == K_AGAIN || (e->kind == K_FOREIGN && e->run - 1 >= pl.first)) continue;
        if (last[e->run]) pl.ev[last[e->run]].next = i;
        else pl.head[e->run] = i;
        last[e->run] = i;
    }
    pl.end = pl.nev;
    rt_limit_look();
    pl.most = pl.all && pl.all < rt_limit / 2 ? 2 * pl.all : rt_limit;
    pl.most_words = rt_sprintf("%s in this playback", rt_size_text(pl.most));
    if (!pl.all || rt_limit < pl.all) pl.all = rt_limit, pl.all_words = pl.most_words;
    if (!pl.one || rt_limit_one < pl.one) pl.one = rt_limit_one;
    rec_run = 1, limits();
    say_num("begins", pl.first), say_num("log", pl.log);
    say();
}

// fmt: only %d, %s and %c, as in rt_sprintf. The text is not made first: without memory for it the run would fail in another way, or
// only its connection would be dropped, and nobody would hear of the difference.
static _Noreturn void play_differs(i64 rec, const char *fmt, ...) {
    NO_HEAP_BEGIN;
    say_num("differs", rec - 1), say_num("held", pl.held ? pl.held[rec] | (pl.held_env ? HELD_ENV : 0) | (pl.rows_off ? HELD_ROWS : 0) | (pl.short_of ? HELD_MEMORY : 0) | (pl.small ? HELD_SMALL : 0) : 0);
    key("what"), line_c("\"");
    va_list ap;
    va_start(ap, fmt);
    for (const char *f = fmt, *to; *f; f = to) {
        for (to = f; *to && *to != '%';) to++;
        say_part((const u8 *)f, to - f);
        if (!*to) break;
        if (*++to == 'd') {
            u8 t[DIGITS];
            int i = digits(t, va_arg(ap, i64));
            line_add(t + i, DIGITS - i);
        } else if (*to == 's') {
            Str *s = va_arg(ap, Str *);
            say_part(s->p, s->len);
        } else {
            line_c(va_arg(ap, const char *)); // %c: a word of the player
        }
        to++;
    }
    va_end(ap);
    line_c("\""), say();
    NO_HEAP_END;
    flushOut();
    sys_exit(3);
}

// (Not inlined: clang makes a table of these texts, which needs no relocations only if one place reads it.)
static __attribute__((noinline)) const char *kind_name(int k) {
    switch (k) {
    case K_TIME: return "asked for the time";
    case REC_TOKEN: return "asked for a random token";
    case K_BYTES: return "wrote the data file anew";
    case REC_HASH: return "hashed a password";
    case REC_CHECK: return "checked a password";
    case K_SHA: return "used sha256 on another text";
    case REC_STDIN: return "read its input";
    case K_ENV: return "asked for an environment variable";
    case K_FILE: return "used a file";
    case K_ASK: return "called fetch";
    case K_GOT: return "waited for the answer of fetch";
    case K_SENT: return "called send";
    case K_STEP: return "waited in send or sleep";
    case K_IOFAIL: return "could not write the data file";
    case K_WROTE: return "stored rows";
    case K_GAP: return "used a text that is too large for a recording";
    case K_MEMORY: return "ran out of memory";
    case K_UNWRITTEN: return "could not write the data file anew";
    case K_DONE: return "ended";
    }
    return "went on";
}

static Ev *peek(void) {
    i64 i = rec_run ? pl.head[rec_run] : 0;
    return i ? &pl.ev[i] : 0;
}

// The recording ended while this run went on: what it asks for now was never written down. One thread: nothing else came
// after it either. So the playback ends here, and nothing is made up.
extern void (*rt_tx_undo)(void); // web.c
static _Noreturn void cut(Str *why) {
    say_num("cut", rec_run - 1);
    if (why) say_str("what", why);
    say();
    if (rt_tx_undo) rt_tx_undo();
    pl.at = pl.end, pl.ended = true;
    rec_finish(), sys_exit(0);
}

static bool turns_to(int k) { // does an event of this kind say what the server went on with?
    return k == K_REQ || k == K_EVERY || k == K_GOT || k == K_STEP || k == K_AGAIN || k == K_SYNC || k == K_LOST || k == K_STOP || k == K_SERVE || k == K_LOOP_END;
}

// Another program may ask for more than the recorded one. That is the end of the recording only if nothing else went on after
// it. Otherwise the recorded run had come to its next pause without asking for this: a stream that was open to the last, while
// others came and went, or main before serve.
static bool beyond(void) {
    if (pl.finished[rec_run]) return false;
    for (i64 i = pl.at + 1; i < pl.end; i++)
        if (turns_to(pl.ev[i].kind)) return false;
    for (i64 i = pl.head[rec_run]; i; i = pl.ev[i].next) {
        int k = pl.ev[i].kind;
        if (!pl.ev[i].used && k != K_BYTES && k != K_UNWRITTEN && k != K_ENV && k != K_IOFAIL && (k != K_TIME || pl.clock)) return false; // (those are not used up)
    }
    return true;
}
static void cut_loose(void) {
    if (!beyond()) return;
    if (rec_run == 1) cut(0);
    say_num("cut", rec_run - 1);
    say();
    if (rt_tx_undo) rt_tx_undo();
    for (;;) play_yield(); // it never goes on
}

// MEMORY. Where a run is told that there is no more depends on when a collection runs and on what others hold. A recording
// has only that it happened, and between which of the values that the run asked for. Played back, a run fails at about the same
// place, because it gets the limits that it had then; if it does not, then at the next value that it asks for, or before its
// changes are stored. For a run that ends with the error (500, everything undone) this is exact. A run that had enough gets
// twice as much, for others hold more or less here; not one that the recording leaves in the middle, which may take without end.
static Ev *short_of_memory(void) { // the event, if this run has still to fail so; else 0
    if (!rec_run) return 0;
    Ev *e = peek();
    if (!pl.loose) return e && e->kind == K_MEMORY ? e : 0;
    for (; e; e = e->next ? &pl.ev[e->next] : 0)
        if (!e->used && e->kind == K_MEMORY) return e;
    return 0;
}

static bool compacting; // the data file is written anew: no memory for that is no error of the run
static void limits(void) {
    bool enough = !pl.loose && (compacting || (!short_of_memory() && (!rec_run || peek() || pl.finished[rec_run])));
    rt_limit = enough ? pl.most : pl.all, rt_limit_one = enough ? pl.most : pl.one, rt_limit_grow = rt_limit - rt_limit / 8;
    rt_limit_words = enough ? pl.most_words : pl.all_words;
}

static void used_up(Ev *e) { // not in loose mode
    if (e->kind == K_MEMORY) { // it may have failed a few calls for the clock earlier or later than then: they count on from there
        In in = in_of(e);
        rnum(&in);
        pl.same = (i64)rnum(&in);
    }
    pl.head[rec_run] = e->next;
    limits();
}

static bool told; // the run did not run out of memory by itself: the recording says so
static _Noreturn void no_memory(Ev *e) { // fail() asks rec_memory for the rest
    In in = in_of(e);
    told = true;
    rnum(&in), rnum(&in);
    fail(rstr(&in));
}

void rec_room(void) {
    if (rec_on != REC_PLAY || pl.loose) return;
    Ev *e = short_of_memory();
    if (e) no_memory(e);
}

static void fact(const char *what, i64 is, const char *k1, Str *s1, const char *k2, Str *s2, const char *k3, Str *s3);
Str *rec_memory(Str *why, Str **trace) {
    if (compacting && (rec_on == REC_WRITE || pl.loose)) return why;
    if (rec_on == REC_WRITE) {
        if (!begin(K_MEMORY)) return why;
        Small b = {0};
        num(&b, (u64)rec_run - 1), num(&b, (u64)w.same), put_small(&b);
        put_str(why);
        if (trace) put_str(*trace);
        end();
        return why;
    }
    if (rec_on != REC_PLAY) return why;
    Ev *e = compacting ? 0 : short_of_memory();
    if (!e) {
        if (pl.loose) return why;
        if (!peek() && !pl.finished[rec_run]) cut(0);
        if (pl.had <= pl.most) play_differs(rec_run, "the playback ran out of memory here; when it was recorded there was enough");
        pl.small = true, rt_reserve(true);
        play_differs(rec_run, "the playback ran out of memory here: it may take %s on this machine, and the service %s", rt_size_text(pl.most),
                     pl.had >= (u64)1 << 60 ? S("had no limit") : rt_sprintf("might take %s", rt_size_text(pl.had)));
    }
    if (pl.loose) e->used = true, limits();
    else used_up(e), pl.short_of = true;
    In in = in_of(e);
    rnum(&in), rnum(&in);
    why = rstr(&in);
    if (trace && in.p < in.e) *trace = rstr(&in);
    if (!pl.loose && shown(rec_run)) fact("memory", told, "why", why, 0, 0, 0, 0);
    told = false;
    return why;
}

// The server had no memory to begin a route: 500, and none of its code ran.
void rec_unbegun(i64 rec, Str *why) {
    if (rec_on == REC_WRITE && begin(K_UNBEGUN)) {
        Small b = {0};
        num(&b, (u64)rec - 1), put_small(&b), put_str(why);
        end();
    }
}
Str *play_unbegun(i64 rec) {
    Ev *e = rec > 0 && pl.head[rec] ? &pl.ev[pl.head[rec]] : 0;
    if (!e || e->kind != K_UNBEGUN) return 0;
    In in = in_of(e);
    rnum(&in);
    Str *why = rstr(&in);
    rec_run = rec;
    rec_failed(rt_cat(why, S(" (the route had not begun)")));
    rec_run = 0;
    return why;
}

static Ev *next_of(int kind) { // loose mode; 0: none
    for (i64 i = pl.head[rec_run]; i; i = pl.ev[i].next)
        if (!pl.ev[i].used && pl.ev[i].kind == kind) return pl.ev[i].used = true, &pl.ev[i];
    return 0;
}

// The next event of the run, which must be of this kind; in loose mode the next of the kind, if there is one. 0: none.
// (Every run ends with an event of its own.)
static Ev *take(int kind) {
    if (!rec_run) return 0;
    if (!pl.loose) {
        Ev *e = peek();
        if (e && e->kind == K_MEMORY && kind != K_DONE) no_memory(e);
        while (e && e->kind == K_MEMORY) used_up(e), e = peek(); // (a program that raises the error again leaves more than one)
        if (e && e->kind == kind) return used_up(e), e;
        if (!e) {
            if (kind != K_DONE && !pl.finished[rec_run]) cut(0);
            return 0;
        }
        if (e->kind == K_GAP) {
            In in = in_of(e);
            cut(rstr(&in));
        }
        play_differs(rec_run, "the program %c here; when it was recorded it %c", kind_name(kind), kind_name(e->kind));
    }
    while (pl.head[rec_run] && pl.ev[pl.head[rec_run]].used) pl.head[rec_run] = pl.ev[pl.head[rec_run]].next;
    for (i64 i = pl.head[rec_run]; i; i = pl.ev[i].next)
        if (!pl.ev[i].used && pl.ev[i].kind == kind) return pl.ev[i].used = true, &pl.ev[i];
    if (kind != K_DONE) cut_loose();
    return 0;
}

static void missing(Str *what) { // loose mode: the program asks for something that the recorded one never asked for
    say_num("missing", rec_run - 1), say_str("what", what);
    say();
}

// --- values ---

static bool turns(Ev *e) { // is this the call at which the clock had gone on?
    if (e && e->kind == K_TIME) {
        In in = in_of(e);
        rnum(&in);
        if (pl.same >= (i64)rnum(&in)) return pl.same = 0, true;
    }
    return pl.same++, false;
}

void rec_time(i64 *s, i64 *ns) {
    if (rec_on == REC_WRITE) {
        i64 ms = *s * 1000 + *ns / 1000000;
        if (ms == w.told) {
            w.same++;
            return;
        }
        w.told = ms;
        if (!begin(K_TIME)) return;
        Small b = {0};
        num(&b, (u64)ms), num(&b, (u64)w.same); // so many calls before this one still got the time before
        put_small(&b), end();
        w.same = 0;
        return;
    }
    if (rec_on != REC_PLAY) return;
    if (pl.loose) {
        // The clock stands still between two events of the schedule, for both programs, however often they look at it.
        // A loop that waits for it to go on gets that after a while.
        if (++pl.reads > 10000) pl.ms++;
        if (rec_run == 1 || pl.clock) {
            Ev *e = 0;
            for (i64 i = pl.head[rec_run]; i && !e; i = pl.ev[i].next) {
                if (pl.ev[i].used) continue;
                if (pl.ev[i].kind == K_STEP || pl.ev[i].kind == K_GOT) break; // what comes behind its next pause is still to come
                if (pl.ev[i].kind == K_TIME) e = &pl.ev[i];
            }
            if (turns(e)) e->used = true, pl.ms = e->ms;
        }
    } else {
        Ev *e = peek();
        if (e && e->kind == K_MEMORY) { // a loop that waits for the clock and fills the memory
            In in = in_of(e);
            rnum(&in);
            if (pl.same >= (i64)rnum(&in)) no_memory(e);
        }
        if (turns(e)) used_up(e), pl.ms = e->ms;
    }
    *s = pl.ms / 1000, *ns = pl.ms % 1000 * 1000000;
}

void rec_text(int kind, Str *s) {
    if (!begin(kind)) return;
    put_str(s);
    end();
}

extern Str *rt_route_trace; // core.c: the lines "    at file:line" of the failure

// {"what": run, "is": value, "k1": "s1", ...}
static void fact(const char *what, i64 is, const char *k1, Str *s1, const char *k2, Str *s2, const char *k3, Str *s3) {
    say_num(what, rec_run - 1), say_num("is", is);
    if (k1) say_str(k1, s1);
    if (k2) say_str(k2, s2);
    if (k3) say_str(k3, s3);
    say();
}

Str *rec_known(int kind) {
    if (rec_on != REC_PLAY) return 0;
    Ev *e = take(kind);
    if (!e) return 0;
    In in = in_of(e);
    Str *s = rstr(&in);
    if (kind == REC_CHECK && shown(rec_run)) fact("checked", s->p[0] == '1', 0, 0, 0, 0, 0, 0);
    return s;
}

void rec_failed(Str *why) {
    if (rec_on == REC_PLAY) fact("failed", 0, "why", why, "trace", rt_route_trace ? rt_route_trace : S(""), 0, 0);
}

void rec_wrote(const u8 *row, i64 n) {
    u64 h = rec_hash(row, n);
    if (rec_on == REC_WRITE) {
        if (begin(K_WROTE)) put(&h, 7), end();
        return;
    }
    if (rec_on != REC_PLAY) return;
    Ev *e = pl.loose ? next_of(K_WROTE) : take(K_WROTE);
    u64 was = 0;
    if (e) memcpy(&was, e->p, 7);
    bool same = e ? was == h << 8 >> 8 : pl.loose && beyond();
    if (rec_run > 1) {
        say_num("wrote", rec_run - 1), say_hash("hash", h), say_num("same", same);
        if (pl.loose || shown(rec_run)) say_bytes("line", row, n - 1);
        say();
    }
    if (same || pl.loose) return;
    if (!pl.rows_off && !(pl.held[rec_run] & HELD_PASSWORD)) play_differs(rec_run, "the program stores other rows");
    pl.rows_off = true; // it stores the password, or something made of it; rows that come later may hold it too
}

// A run that an earlier log began: a player that begins with this log does not have it, so it gets what the run stores.
// (One that begins with the earlier log runs it, and passes over this.)
void rec_stored(const u8 *row, i64 n) {
    if (rec_on != REC_WRITE || !foreign() || !begin(K_FOREIGN)) return;
    Small b = {0};
    num(&b, (u64)rec_run - 1), num(&b, (u64)io_calls), put_small(&b);
    if (n <= w.limit / 2) put(row, n); // nothing: the playback ends there
    end();
}

void rec_salt(u8 *p) {
    u64 h = mix((u64)rec_run, (u64)pl.made[rec_run]++);
    for (i64 i = 0; i < 16; i += 8) h = mix(h, 0x13198A2E03707344ull + (u64)i), memcpy(p + i, &h, 8);
}

Str *rec_token(i64 n) {
    if (rec_on != REC_PLAY || n < 0) return 0;
    Str *s = rec_known(REC_TOKEN);
    if (s && shown(rec_run)) fact("made", 0, "text", s, 0, 0, 0, 0);
    if (s && s->len == n) return s;
    // Made up, but the same in every playback: for another program.
    u8 *q;
    Str *out = str_buf(n, &q);
    u64 h = mix((u64)rec_run, (u64)pl.made[rec_run]++);
    for (i64 i = 0; i < n; i++) {
        h = mix(h, 0x452821E638D01377ull + (u64)i);
        q[i] = s && i < s->len ? s->p[i] : (u8)"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"[h % 62];
    }
    return out;
}

// A password may also go into sha256: then the masked one would give another text than the program stored. So runs that
// saw a password keep what sha256 gave them.
Str *rec_sha(Str *s, Str *sum) {
    if (rec_on == REC_WRITE) {
        if (!sum || (w.secret_runs[rec_run % 1024] != rec_run && !w.secret_env) || !begin(K_SHA)) return 0;
        Small b = {0};
        num(&b, (u64)s->len), put_small(&b), put_str(sum);
        end();
        return 0;
    }
    if (rec_on != REC_PLAY || sum) return 0;
    for (i64 i = pl.head[rec_run]; i; i = pl.ev[i].next) {
        Ev *e = &pl.ev[i];
        In in = in_of(e);
        if (!e->used && e->kind == K_SHA && (i64)rnum(&in) == s->len) {
            if (pl.loose) e->used = true;
            else used_up(e);
            return rstr(&in);
        }
        if (!pl.loose) break;
    }
    return 0;
}

void rec_bytes(u8 *p, i64 n) {
    if (rec_on == REC_WRITE) {
        if (begin(K_BYTES)) put(p, n), end();
    } else if (rec_on == REC_PLAY && !pl.loose) {
        Ev *e = take(K_BYTES);
        if (e && e->n == n) memcpy(p, e->p, (size_t)n);
    }
}

bool rec_compact(void) {
    if (!rec_run) return false;
    compacting = true;
    if (rec_on != REC_PLAY) return false;
    limits();
    if (pl.loose) return false;
    i64 i = pl.head[rec_run];
    if (i && pl.ev[i].kind == K_BYTES) i = pl.ev[i].next;
    while (i && pl.ev[i].kind == K_IOFAIL) i = pl.ev[i].next;
    if (!i || pl.ev[i].kind != K_UNWRITTEN) return false;
    In in = in_of(&pl.ev[i]);
    io_calls = (i64)rnum(&in);
    pl.head[rec_run] = pl.ev[i].next, compacting = false, limits();
    return true;
}
void rec_compacted(Str *e) {
    if (!compacting) return;
    compacting = false;
    if (rec_on == REC_WRITE && e && begin(K_UNWRITTEN)) {
        Small b = {0};
        num(&b, (u64)io_calls), put_small(&b);
        end();
    }
    if (rec_on != REC_PLAY) return;
    if (e && !pl.loose && peek()) play_die(rt_sprintf("the data file of the playback cannot be written anew: %s", e));
    limits();
}

// --- the environment ---

static bool flag(Str *v) { // REQUIRE_PASSWORD=1, PASSWORD_LOGIN=true
    static const char words[][6] = {"true", "false", "yes", "no", "on", "off"};
    for (u64 i = 0; i < sizeof words / sizeof *words; i++) {
        i64 k = 0;
        while (words[i][k]) k++;
        if (v->len == k && begins(v->p, k, words[i])) return true;
    }
    return v->len < 2;
}
static bool number(Str *v) { // PASSWORD_MIN_LENGTH=12
    for (i64 i = 0; i < v->len; i++)
        if ((v->p[i] < '0' || v->p[i] > '9') && v->p[i] != '.') return false;
    return true;
}

static bool about_secret(const u8 *p, i64 n) { // DB_PASSWORD_FILE, PASSWORD_POLICY: not the password itself
    static const char words[][8] = {"_file", "_path", "_dir", "_policy", "_url", "_hint"};
    for (u64 i = 0; i < sizeof words / sizeof *words; i++) {
        i64 k = 0;
        while (words[i][k]) k++;
        if (n >= k && begins(p + n - k, k, words[i])) return true;
    }
    return false;
}

static bool env_secret(Str *name, Str *v) {
    return secret_name(name->p, name->len) && !flag(v) && !about_secret(name->p, name->len) && (ends_secret(name->p, name->len) || !number(v));
}
void rec_env_put(Str *name, Str *v) {
    if (rec_on != REC_WRITE) return;
    u64 h = hash_str(name);
    for (i64 i = 0; i < w.nenvs; i++)
        if (w.envs[i] == h) return;
    if (w.nenvs < 64) w.envs[w.nenvs++] = h;
    if (v && env_secret(name, v)) {
        u8 *q; // (str_new shares texts of one character)
        HEAP_BEGIN;
        Str *m = str_buf(v->len, &q);
        HEAP_END;
        memcpy(q, v->p, (size_t)v->len);
        mask(q, v->len, ' '), w.secret_env = true;
        v = m;
    }
    if (!begin(K_ENV)) return;
    put_str(name);
    if (v) put_str(v);
    end();
}

bool rec_env(Str *name, Str **v) {
    if (rec_on != REC_PLAY) return false;
    Ev *e = pl.loose ? 0 : peek();
    *v = 0;
    if (e && e->kind == K_ENV) { // asked for the first time, or for the first time in this log
        In in = in_of(e);
        if (strEq(rstr(&in), name)) {
            e->used = true, used_up(e);
            if (in.p < in.e) *v = rstr(&in);
            return true;
        }
    }
    for (i64 i = 0; i < pl.nenvs; i++) {
        Ev *k = &pl.ev[pl.envs[i]];
        In in = in_of(k);
        if (!strEq(rstr(&in), name)) continue;
        bool old = k->run > 1 && k->run - 1 < pl.first; // of a run that is not played, because it began in an earlier log
        if (!pl.loose && !k->used && !old) continue;
        if (in.p < in.e) *v = rstr(&in);
        return true;
    }
    if (!pl.loose && e) take(K_ENV), play_differs(rec_run, "the program asked for the environment variable %s, which it had not asked for when it was recorded", name);
    if (pl.loose) cut_loose();
    else if (!pl.finished[rec_run]) cut(0);
    missing(rt_sprintf("the environment variable %s", name));
    return true;
}

List *rec_args(void) {
    List *l = list_new(0, 8, SCAN);
    for (i64 i = 1; i < pl.nev; i++)
        if (pl.ev[i].kind == K_ARGS) {
            In in = in_of(&pl.ev[i]);
            for (i64 n = (i64)rnum(&in); n > 0 && in.p < in.e; n--) list_push(l, (u64)rstr(&in));
            return l;
        }
    cut(0); // killed before it had written them down
}

// --- files: nothing outside is touched when a recording is played back ---

static bool seen_before(u64 h) { // and from now on it is
    i64 i = (i64)(h % 4096), k = 0;
    for (; k < 64 && w.seen[i] && w.seen[i] != h; k++) i = (i + 1) % 4096;
    bool there = w.seen[i] == h;
    w.seen[i] = h;
    return there;
}

// {op, errno, result, path, 0 no text | 1 the text | 2 its hash: a text of before}
void rec_file_put(int op, Str *path, i64 e, Str *text, u64 result) {
    if (rec_on != REC_WRITE) return;
    u64 h = text ? hash_str(text) | 1 : 0;
    // What the program writes it makes again when it is played back; what it reads has to be here, once.
    bool there = text && !e && !(foreign() && (op == REC_WRITE_FILE || op == REC_APPEND)) && seen_before(h); // a player never has the text of a run that is not in this log
    bool in_log = text && !there && op != REC_WRITE_FILE && op != REC_APPEND;
    if (in_log && text->len > w.limit / 2) { // the playback ends here
        HEAP_BEGIN;
        Str *why = rt_sprintf("the file %s (%d bytes) was too large for the recording", path, text->len);
        HEAP_END;
        if (begin(K_GAP)) put_str(why), end();
        return;
    }
    if (!begin(K_FILE)) return;
    Small b = {0};
    num(&b, (u64)op), num(&b, (u64)e), num(&b, result), put_small(&b);
    put_str(path);
    num(&b, !text ? 0 : in_log ? 1 : 2), put_small(&b);
    if (in_log) put_str(text);
    else if (text) put(&h, 8);
    end();
}

static struct Own { u64 path; Str *text; } own_files[1024];
static struct Own *own_file(Str *path) {
    u64 h = hash_str(path) | 1;
    for (i64 i = 0, k = (i64)(h % 1024); i < 1024; i++, k = (k + 1) % 1024) {
        if (!own_files[k].path) own_files[k].path = h;
        if (own_files[k].path == h) return &own_files[k];
    }
    return 0;
}
static Str *own_copy(Str *a, Str *b) { // outside of the heap
    i64 n = (a ? a->len : 0) + (b ? b->len : 0);
    Str *s = n > 4 << 20 && b ? 0 : sys_mmap((u64)(n + 1) + sizeof(Str));
    if (!s) return 0;
    u8 *q = (u8 *)(s + 1);
    if (a) memcpy(q, a->p, (size_t)a->len);
    if (b) memcpy(q + (a ? a->len : 0), b->p, (size_t)b->len);
    s->p = q, s->len = n;
    return s;
}

bool rec_file(int op, Str *path, Str *text, u64 *result) {
    if (rec_on != REC_PLAY) return false;
    Ev *e = 0;
    In in;
    if (!pl.loose) {
        e = take(K_FILE);
        if (e) {
            in = in_of(e);
            i64 was = (i64)rnum(&in);
            rnum(&in), rnum(&in);
            Str *p = rstr(&in);
            if (was != op || !strEq(p, path)) play_differs(rec_run, "the program used the file %s; when it was recorded it was %s, or it did something else with it", path, p);
        }
    } else {
        for (i64 i = pl.head[rec_run]; i && !e; i = pl.ev[i].next) {
            if (pl.ev[i].kind == K_GAP) {
                in = in_of(&pl.ev[i]);
                cut(rstr(&in));
            }
            if (pl.ev[i].used || pl.ev[i].kind != K_FILE) continue;
            in = in_of(&pl.ev[i]);
            i64 was = (i64)rnum(&in);
            rnum(&in), rnum(&in);
            if (was == op && strEq(rstr(&in), path)) e = &pl.ev[i], e->used = true;
        }
        if (!e) cut_loose();
    }
    if (text && pl.nkept < 60000) { // a later read may give it back
        u8 *p = sys_mmap((u64)text->len + 1);
        if (p) memcpy(p, text->p, (size_t)text->len), keep(p, text->len);
    }
    // Another program, or a password that is another one here, writes other texts: a read gives the last one.
    bool own = pl.loose || pl.held[rec_run] || pl.held_env;
    struct Own *o = own_file(path);
    bool failed = false;
    if (e) in = in_of(e), rnum(&in), failed = rnum(&in) != 0;
    if (failed) o = 0;
    if (o && op == REC_REMOVE) o->text = 0;
    if (o && op == REC_WRITE_FILE) o->text = own_copy(text, 0);
    if (o && op == REC_APPEND) o->text = o->text || !e ? own_copy(o->text, text) : 0;
    *result = 0;
    if ((!e || pl.loose) && o && o->text && (op == REC_READ || op == REC_EXISTS)) { // (what others did to the file in between is not seen)
        *result = op == REC_READ ? (u64)str_new(o->text->p, o->text->len) : 1;
        return true;
    }
    if (!e) {
        missing(rt_sprintf("the file %s", path));
        if (op == REC_READ || op == REC_LIST) rec_path_fail(path, E_NOENT);
        return true;
    }
    in = in_of(e);
    rnum(&in);
    i64 err = (i64)rnum(&in);
    *result = rnum(&in);
    rstr(&in);
    i64 how = (i64)rnum(&in);
    if (err) rec_path_fail(how == 1 ? rstr(&in) : path, err); // for make_dir the path that failed, which may be a part of this one
    if (op == REC_READ || op == REC_LIST) {
        if (how == 1) *result = (u64)rstr(&in);
        else if (how == 2) {
            u64 h = word(in.p);
            i64 i = (i64)(h % 65536);
            while (pl.kept[i].hash && pl.kept[i].hash != h) i = (i + 1) % 65536;
            if (!pl.kept[i].hash && o && o->text) return *result = (u64)str_new(o->text->p, o->text->len), true;
            if (!pl.kept[i].hash && pl.loose) {
                missing(rt_sprintf("the text of the file %s", path));
                return *result = (u64)S(""), true;
            }
            if (!pl.kept[i].hash) play_differs(rec_run, "the program read the file %s: its text was written before the recording begins, or by a run that went another way", path);
            *result = (u64)str_new(pl.kept[i].p, pl.kept[i].n);
        } else *result = (u64)S("");
    } else if (text && how == 2 && !own && word(in.p) != (rec_hash(text->p, text->len) | 1)) {
        play_differs(rec_run, "the program wrote another text to the file %s", path);
    }
    return true;
}

// Of rec_io: calls since the run began or went on. A failure is kept with this number; calls that succeed leave nothing.

// --- fetch ---

static Ev *wait_for(int kind) {
    Ev *e = 0;
    if (!pl.loose) {
        e = peek();
        if (e && e->kind != kind) take(kind); // says what differs
    } else {
        for (i64 i = pl.head[rec_run]; i && !e; i = pl.ev[i].next)
            if (!pl.ev[i].used && pl.ev[i].kind == kind) e = &pl.ev[i];
        Ev *m = e ? 0 : short_of_memory();
        if (m) no_memory(m);
        if (!e && kind == K_GOT) return 0;
    }
    if (rec_run > 1) {
        i64 run = rec_run;
        pl.want[run] = (u8)kind;
        while (!e || e - pl.ev > pl.at) play_yield(); // for ever, if the recording ends before
        pl.want[run] = 0;
    } else if (!e) {
        rec_finish(), sys_exit(0);
    } else {
        pl.ms = e->ms, pl.same = 0;
    }
    if (pl.loose) e->used = true;
    else used_up(e);
    io_calls = 0;
    return e;
}

// Another program may store something where the recorded one did not, or in another order: then the recording says nothing of a
// sync that this run waits for. Is that so? It had answered, or gone on, before the next one.
bool play_unsynced(i64 rec, bool answer) {
    if (!pl.loose || rec <= 0) return false;
    i64 sync = pl.at + 1, own = answer ? pl.ans[rec] : 0;
    while (sync < pl.end && pl.ev[sync].kind != K_SYNC && pl.ev[sync].kind != K_LOST) sync++;
    for (i64 i = answer ? 0 : pl.head[rec]; i && !own; i = pl.ev[i].next)
        if (!pl.ev[i].used && pl.ev[i].kind != K_BYTES && pl.ev[i].kind != K_UNWRITTEN && pl.ev[i].kind != K_ENV && pl.ev[i].kind != K_TIME && pl.ev[i].kind != K_IOFAIL) own = i;
    return own && own < sync;
}

bool play_ready(i64 rec) { return rec >= 0 && pl.want[rec] == pl.ev[pl.at].kind; }

static Str *bare_url(Str *url) { // without what stands behind ? and before @: keys are often there
    i64 q = str_find(url, S("?"));
    if (q >= 0) url = str_new(url->p, q);
    i64 at = str_find(url, S("@")), s = str_find(url, S("://"));
    return at > s && s >= 0 ? rt_cat(str_new(url->p, s + 3), str_new(url->p + at + 1, url->len - at - 1)) : url;
}

static u64 hash_ask(Str *url, Str *method, Str *body) { return mix(mix(hash_str(url), hash_str(method)), hash_str(body)); }

static bool same_ask(Ev *e, Str *url, Str *method) { // but perhaps another body or query
    In in = {e->p + 8, e->p + e->n};
    return strEq(rstr(&in), method) && strEq(bare_url(rstr(&in)), bare_url(url));
}

static Response *play_fetch(Str *url, Str *method, Str *body) {
    bool held = pl.held[rec_run] || pl.held_env; // the program may pass on what is masked here
    Str *what = rt_sprintf("fetch %s %s", method, bare_url(url));
    u64 h = hash_ask(url, method, body);
    Ev *e = 0;
    if (!pl.loose) {
        e = take(K_ASK);
    } else { // the same question first, then none
        for (i64 i = pl.head[rec_run]; i && !e; i = pl.ev[i].next)
            if (!pl.ev[i].used && pl.ev[i].kind == K_ASK && word(pl.ev[i].p) == h) e = &pl.ev[i], e->used = true;
        for (i64 i = held ? pl.head[rec_run] : 0; i && !e; i = pl.ev[i].next)
            if (!pl.ev[i].used && pl.ev[i].kind == K_ASK && same_ask(&pl.ev[i], url, method)) e = &pl.ev[i], e->used = true;
        if (!e) {
            cut_loose();
            missing(what);
            fail(rt_cat(what, S(": this answer is not in the recording")));
        }
    }
    In in = {e->p + 8, e->p + e->n};
    Str *m = rstr(&in), *u = rstr(&in);
    if (!pl.loose && word(e->p) != h && !(held && same_ask(e, url, method))) rt_reserve(true), play_differs(rec_run, "the program asks for %s; when it was recorded it was fetch %s %s, or another body", what, m, bare_url(u));
    // The answers of a run come in the order of its questions.
    if (pl.loose)
        for (i64 i = pl.head[rec_run]; i && &pl.ev[i] < e; i = pl.ev[i].next)
            if (pl.ev[i].kind == K_GOT) pl.ev[i].used = true;
    e = wait_for(K_GOT);
    if (!e) {
        if (rec_run > 1 && !pl.finished[rec_run])
            for (;;) play_yield(); // it still waited when the recording ended
        missing(what);
        fail(rt_cat(what, S(": this answer is not in the recording")));
    }
    in = in_of(e);
    rnum(&in), rnum(&in);
    bool ok = rnum(&in);
    if (!ok || shown(rec_run)) {
        In told = in;
        i64 status = ok ? (i64)rnum(&told) : 0;
        Str *type = rstr(&told);
        fact("fetched", status, "url", bare_url(url), ok ? "type" : "error", type, ok ? "body" : 0, ok ? rstr(&told) : 0);
    }
    if (!ok) fail(rstr(&in));
    static const Desc str_desc = {K_STR, 0};
    Response *r = rt_alloc(sizeof(Response), SCAN);
    r->status = (i64)rnum(&in), r->type = rstr(&in), r->body = rstr(&in);
    r->headers = map_new((Desc *)&str_desc, SCAN, SCAN);
    while (in.p < in.e) {
        Str *k = rstr(&in);
        map_set(r->headers, (u64)k, (u64)rstr(&in));
    }
    return r;
}

static bool begin_got(i64 run, bool ok) {
    io_calls = 0;
    if (rec_on != REC_WRITE) return false;
    i64 ms = server_ms();
    if (!begin(K_GOT)) return false;
    Small b = {0};
    num(&b, (u64)run - 1), num(&b, (u64)ms), num(&b, ok), put_small(&b);
    return true;
}

static __attribute__((noinline)) Str *try_fetch(Response **r, Str *url, Str *method, Str *body, void *headers, f64 timeout, bool public) {
    TryFrame f;
    Str *e = rt_try_enter(&f);
    if (e) return e;
    *r = fetch_now(url, method, body, headers, timeout, public);
    rt_try_leave(&f);
    return 0;
}

Response *rec_fetch(Str *url, Str *method, Str *body, void *headers, f64 timeout, bool public) {
    if (rec_on == REC_PLAY) return play_fetch(url, method, body);
    i64 run = rec_run;
    if (begin(K_ASK)) {
        u64 h = hash_ask(url, method, body);
        put(&h, 8), put_str(method), put_str(url);
        end();
    }
    rec_run = 0; // the clock of TLS, and other runs meanwhile
    Response *r = 0;
    Str *e = try_fetch(&r, url, method, body, headers, timeout, public);
    rec_run = rec_on ? run : 0;
    if (e) {
        if (begin_got(run, false)) put_str(e), end();
        fail(e);
    }
    if (begin_got(run, true)) {
        Small b = {0};
        num(&b, (u64)r->status), put_small(&b);
        put_str(r->type), put_str(r->body);
        i64 n = map_len(r->headers);
        for (i64 i = map_next(r->headers, 0, n); i >= 0; i = map_next(r->headers, i + 1, n)) put_str((Str *)map_key(r->headers, i)), put_str((Str *)map_val(r->headers, i));
        end();
    }
    return r;
}

// --- the data file ---

i64 rec_io(i64 r) {
    if (!rec_on) return r;
    io_calls++;
    if (rec_on == REC_WRITE) {
        if (r < 0 && begin(rec_run ? K_IOFAIL : K_IOFAIL_SERVER)) {
            Small b = {0};
            num(&b, (u64)-r), num(&b, (u64)io_calls), put_small(&b);
            end();
        }
        return r;
    }
    if (rec_on != REC_PLAY || pl.loose) return r;
    if (!rec_run) {
        for (i64 i = 0; i < pl.niofail; i++)
            if (pl.iofail[i].call == io_calls) r = -pl.iofail[i].e;
        return r;
    }
    Ev *e = peek();
    if (!e || e->kind != K_IOFAIL) return r;
    In in = in_of(e);
    i64 failed = -(i64)rnum(&in);
    if ((i64)rnum(&in) != io_calls) return r;
    used_up(e);
    return failed;
}

Str *rec_serve(Str *data) {
    rec_opening = true;
    if (rec_on == REC_WRITE) {
        w.pro_on = false; // opening the data belongs to this start alone
        HEAP_BEGIN;
        w.data = rt_cat(data, S("/tables.jsonl"));
        base(-1, -1);
        HEAP_END;
        return data;
    }
    if (rec_on != REC_PLAY) return data;
    Str *to = env_now(S("ZEPTO_REPLAY_DATA"));
    if (!to) play_die(S("ZEPTO_REPLAY_DATA must name an empty folder: the recorded state is put there, and never where the program keeps its data"));
    Str *file = rt_cat(to, S("/tables.jsonl"));
    Meta m;
    if (meta_of(file, &m)) play_die(rt_sprintf("%s is there already", file));
    make_dirs(to, 0700);
    pl.data = file;
    if (pl.base_there && !copy_file(numbered(pl.dir, pl.log, ".tables"), file, pl.base_size))
        play_die(rt_sprintf("%s: the state that the recording begins with cannot be copied to %s", numbered(pl.dir, pl.log, ".tables"), file));
    rec_no_compact = pl.base_lines >= 0;
    return to;
}

void rec_opened(void) {
    rec_opening = false;
    if (rec_on == REC_WRITE) w.pro_on = true;
    if (rec_on != REC_PLAY || !rec_no_compact) return;
    rec_no_compact = false;
    Str *path;
    i64 size, *lines;
    journal_peek(&path, &size, &lines);
    *lines = pl.base_lines;
}

void rec_loop(void) {
    if (rec_on == REC_WRITE) w.pro_on = false, w.runs = 1, w.first = 1, w.serving = true;
    event(K_SERVE, 0, false);
    rec_run = 0;
    if (rec_on == REC_PLAY) limits();
}

void rec_loop_end(void) {
    event(K_LOOP_END, 0, false);
    if (rec_on == REC_WRITE) w.serving = false;
    if (rec_on == REC_PLAY) play_end();
    if (rec_on) rec_run = 1;
    if (rec_on == REC_PLAY) limits();
}

// --- requests ---

i64 rec_req(u64 conn, const u8 *head, i64 nhead, const u8 *body, i64 nbody, i64 flags) {
    if (rec_on != REC_WRITE) return 0;
    if (w.full) return give_up("the file cannot be written any more"), 0;
    i64 run = w.runs++, ms = server_ms();
    if (nbody > w.limit / 2) nbody = 0, flags |= REC_UNKEPT;
    // Only what holds a password is copied, and never into the heap: the program would run into its limit earlier than without us.
    i64 masked = w.masked, n = nhead + nbody;
    u8 few[2048], *t = 0;
    if (next_secret(head, nhead, 0) < nhead || (nbody && next_secret(body, nbody, 0) < nbody)) {
        if (n > 1 << 20) rt_limit_look();
        if (nbody && n > (i64)sizeof few && rt_held + (u64)n > rt_limit + rt_limit / 8) nbody = 0, n = nhead, flags |= REC_UNKEPT;
        t = n <= (i64)sizeof few ? few : sys_mmap((u64)n);
        if (!t) return give_up("there is no memory for a request"), 0;
        memcpy(t, head, (size_t)nhead);
        if (nbody) memcpy(t + nhead, body, (size_t)nbody);
        if (next_secret(t, nhead, 0) < nhead) mask_head(t, nhead);
        if (nbody && next_secret(t + nhead, nbody, 0) < nbody) mask_body(t + nhead, nbody);
        head = t, body = t + nhead;
    }
    if (w.masked != masked) w.secret_runs[(run + 1) % 1024] = run + 1, flags |= REC_MASKED;
    bool ok = begin(K_REQ);
    if (ok) {
        Small b = {0};
        num(&b, (u64)run), num(&b, (u64)ms), num(&b, conn), num(&b, (u64)flags), num(&b, (u64)nhead), num(&b, (u64)nbody), put_small(&b);
        put(head, nhead), put(body, nbody);
        end();
    }
    if (t && t != few) sys_munmap(t, (u64)n);
    return ok ? run + 1 : 0;
}

i64 rec_every(i64 i) {
    if (rec_on != REC_WRITE) return 0;
    i64 run = w.runs++, ms = server_ms();
    if (!begin(K_EVERY)) return 0;
    Small b = {0};
    num(&b, (u64)run), num(&b, (u64)ms), num(&b, (u64)i), put_small(&b);
    end();
    return run + 1;
}

void rec_enter(i64 now) {
    if (rec_on) rec_run = now, io_calls = 0;
    if (rec_on == REC_PLAY) limits();
}

void rec_leave(void) { // the calls of the server are counted from here: data_sync comes next
    rec_run = io_calls = 0;
    if (rec_on == REC_PLAY) limits();
}

// A route is thrown away until its password is hashed, and runs again from its start (password.h).
void rec_left(bool full) {
    if (!begin(K_LEFT)) return;
    Small b = {0};
    num(&b, (u64)rec_run - 1), num(&b, full), put_small(&b);
    end();
}
void rec_again(void) {
    io_calls = 0;
    if (rec_on != REC_WRITE) return;
    i64 ms = server_ms();
    if (!begin(K_AGAIN)) return;
    Small b = {0};
    num(&b, (u64)rec_run - 1), num(&b, (u64)ms), put_small(&b);
    end();
}

// The tables as they are now, for the tool: what: ".before-" or ".after-" a run. As with a line, nothing of it is made in the heap.
// A route that begins again has no frame yet, and its memory is not for this.
static void copy_tables(const char *what, i64 run) {
    static char from[4096], to[sizeof from + 8 + DIGITS]; // a longer path cannot be opened
    if (!pl.data || pl.show_all || pl.data->len >= (i64)sizeof from) return;
    NO_HEAP_BEGIN;
    i64 n = pl.data->len;
    memcpy(from, pl.data->p, (size_t)n), from[n] = 0;
    memcpy(to, from, (size_t)n);
    while (*what) to[n++] = *what++;
    u8 t[DIGITS];
    int i = digits(t, run - 1);
    memcpy(to + n, t + i, (size_t)(DIGITS - i)), to[n + DIGITS - i] = 0;
    copy_path(from, to, -1);
    NO_HEAP_END;
}

bool play_again(void) {
    i64 run = rec_run;
    if (pl.left[run] == 2) return false;
    if (!pl.left[run] && !pl.again[run]) return true;
    pl.want[run] = K_AGAIN;
    while (pl.left[run] || pl.at < pl.again[run]) play_yield(); // for ever, if the recording ends while it waits
    pl.want[run] = 0;
    if (shown(run)) copy_tables(".before-", run);
    return true;
}

void rec_done(i64 rec, Str *why, bool every) {
    if (rec_on == REC_WRITE && begin(K_DONE)) {
        Small b = {0};
        num(&b, (u64)rec - 1), num(&b, why != 0), put_small(&b);
        end();
    }
    if (rec_on == REC_PLAY) {
        if (why && every) rec_failed(why);
        if (!pl.loose && rec > 1) take(K_DONE);
        if (every || pl.sent_n) {
            say_num("done", rec - 1), say_num("ok", why == 0);
            say();
        }
    }
    rec_run = 0;
    if (rec_on == REC_PLAY) limits();
}

void rec_date(i64 *s) {
    if (rec_on == REC_WRITE) w.date = *s;
    if (rec_on == REC_PLAY) *s = pl.date ? pl.date : pl.ms / 1000;
}

void rec_answering(i64 rec) {
    if (rec_on != REC_PLAY) return;
    pl.date = 0;
    if (rec <= 0 || rec > pl.nruns || !pl.ans[rec]) return;
    In in = in_of(&pl.ev[pl.ans[rec]]);
    rnum(&in), rnum(&in);
    pl.date = (i64)rnum(&in);
}

void rec_answer(i64 rec, i64 status, Str *wire) {
    if (rec <= 0) return;
    if (rec_on == REC_WRITE) {
        if (!begin(K_ANSWER)) return;
        Small b = {0};
        num(&b, (u64)rec - 1), num(&b, (u64)status), num(&b, (u64)w.date), num(&b, (u64)wire->len);
        put_small(&b);
        u64 h = hash_str(wire);
        put(&h, 8);
        end();
        return;
    }
    if (rec_on != REC_PLAY) return;
    NO_HEAP_BEGIN;
    u64 h = hash_str(wire), was = 0;
    i64 was_status = 0, was_len = 0;
    if (pl.ans[rec]) {
        In in = in_of(&pl.ev[pl.ans[rec]]);
        rnum(&in), was_status = (i64)rnum(&in), rnum(&in), was_len = (i64)rnum(&in);
        was = word(in.p);
    }
    pl.answered[rec] = 1;
    say_num("answer", rec - 1), say_num("status", status), say_hash("hash", h);
    say_num("sent", pl.ans[rec] != 0), say_num("same", !pl.ans[rec] || (was == h && was_status == status));
    bool want = shown(rec);
    if (want) say_str("text", wire);
    say();
    if (want) copy_tables(".after-", rec);
    if (!pl.loose && pl.ans[rec] && was != h)
        was_status != status ? play_differs(rec, "the answer has the status %d; when it was recorded it was %d", status, was_status)
                             : play_differs(rec, "the answer has the same status but another text (%d bytes, recorded %d)", wire->len, was_len);
    NO_HEAP_END;
}

// --- streams ---

void rec_sent(Str *payload) {
    u64 h = hash_str(payload);
    if (rec_on == REC_WRITE) {
        if (begin(K_SENT)) put(&h, 8), end();
        return;
    }
    if (rec_on != REC_PLAY) return;
    Ev *e = pl.loose ? next_of(K_SENT) : take(K_SENT);
    bool same = e ? word(e->p) == h : pl.loose && beyond();
    if (e && !same && !pl.loose) play_differs(rec_run, "the stream sends another text");
    pl.sent_n++;
    say_num("sent", rec_run - 1), say_hash("hash", h), say_num("same", same);
    if (shown(rec_run)) say_str("text", payload);
    say();
}

void rec_step(i64 flags) {
    io_calls = 0;
    if (rec_on != REC_WRITE || !rec_run) return;
    i64 ms = server_ms();
    if (!begin(K_STEP)) return;
    Small b = {0};
    num(&b, (u64)rec_run - 1), num(&b, (u64)ms), num(&b, (u64)flags), put_small(&b);
    end();
}

i64 play_step(Str *payload) {
    if (payload) rec_sent(payload);
    Ev *e = wait_for(K_STEP);
    In in = in_of(e);
    rnum(&in), rnum(&in);
    return (i64)rnum(&in);
}

// Why the playback ends before the recording does, or goes on without something.
static void gap(Str *why, bool on) {
    say_num("gap", on ? 2 : 1), say_str("what", why);
    say();
}

void rec_sync(bool lost) { event(lost ? K_LOST : K_SYNC, 0, false); }
void rec_stop(void) { event(K_STOP, 0, false); }

// --- playing back: the schedule ---

void (*play_yield)(void);

static bool same_as_base(Str *base_file, i64 size) {
    i64 n = 0, k = 0;
    u8 *a = read_whole(pl.data, &n), *b = read_whole(base_file, &k);
    bool same = a && b && n == size && k >= size && memcmp(a, b, (size_t)size) == 0;
    if (a) sys_munmap(a, (u64)n + 16);
    if (b) sys_munmap(b, (u64)k + 16);
    return same;
}

void play_next(PlayStep *s) {
    *s = (PlayStep){0}, pl.niofail = 0;
    for (;;) {
        if (++pl.at >= pl.end) {
            pl.at = pl.end, pl.ended = true, s->kind = PLAY_END;
            return;
        }
        Ev *e = &pl.ev[pl.at];
        In in = in_of(e);
        bool known = e->run - 1 >= pl.first;
        switch (e->kind) {
        case K_REQ:
        case K_EVERY:
        case K_GOT:
        case K_STEP:
        case K_AGAIN:
            pl.ms = e->ms, pl.reads = 0, pl.same = 0, pl.sent_n = 0;
            if (!known) continue;
            rnum(&in), rnum(&in);
            s->run = e->run;
            s->kind = e->kind == K_REQ ? PLAY_REQ : e->kind == K_EVERY ? PLAY_EVERY : PLAY_RESUME;
            if (e->kind == K_EVERY) {
                s->index = (i64)rnum(&in);
                say_num("every", e->run - 1), say_num("index", s->index), say_num("ms", e->ms);
                say();
                if (s->index >= 0 && s->index < 64) s->index = pl.everys[s->index];
            }
            if (e->kind == K_REQ) {
                rnum(&in), s->flags = (i64)rnum(&in), s->nhead = (i64)rnum(&in), s->nbody = (i64)rnum(&in);
                s->head = in.p, s->body = in.p + s->nhead;
            }
            return;
        case K_ANSWER:
            if (known && !pl.loose && !pl.answered[e->run]) play_differs(e->run, "there is no answer; when it was recorded there was one here");
            continue;
        case K_IOFAIL_SERVER:
            if (pl.niofail < 16) pl.iofail[pl.niofail].e = (i64)rnum(&in), pl.iofail[pl.niofail++].call = (i64)rnum(&in);
            continue;
        case K_SYNC: s->kind = PLAY_SYNC; return;
        case K_LOST: s->kind = PLAY_SYNC, s->lost = true; return;
        case K_STOP: s->kind = PLAY_STOP; return;
        case K_LOOP_END: s->kind = PLAY_LOOP_END; return;
        case K_BASE: { // the next log of the same process: its state must be what the playback has made
            i64 there = (i64)rnum(&in), size = (i64)rnum(&in);
            pl.bases++;
            if (there && !pl.loose && !pl.rows_off && !same_as_base(numbered(pl.dir, pl.nos[pl.bases], ".tables"), size))
                rt_reserve(true), play_differs(1, "the data file is not the one that %s begins with", numbered(pl.dir, pl.nos[pl.bases], ".zrec"));
            continue;
        }
        case K_FOREIGN: {
            if (known) continue;
            rnum(&in);
            i64 calls = (i64)rnum(&in);
            Str *err = 0;
            if (in.e > in.p) {
                rec_run = e->run, pl.head[e->run] = e->next, io_calls = calls; // its next events belong to a file that is written anew
                err = journal_take(in.p, in.e - in.p);
                rec_run = 0;
                if (!err) continue;
                if (pl.loose) { // tables of another shape
                    gap(rt_sprintf("a request that had begun before this recording stored a row that the program cannot take: %s", err), true);
                    continue;
                }
            }
            gap(err ? err : S("a request that had begun before this recording stored a row that was too large for it"), false);
            pl.at = pl.end - 1;
            continue;
        }
        }
    }
}

void play_req_info(i64 rec, Str *method, Str *path, Str *route) {
    say_num("request", rec - 1), say_num("ms", pl.ms), say_str("method", method), say_str("path", path);
    if (route) say_str("route", route);
    say();
    if (!shown(rec)) return;
    Ev *e = &pl.ev[pl.at];
    In in = in_of(e);
    rnum(&in), rnum(&in), rnum(&in);
    i64 flags = (i64)rnum(&in), nhead = (i64)rnum(&in), nbody = (i64)rnum(&in);
    say_num("shown", rec - 1), say_num("flags", flags), say_bytes("head", in.p, nhead), say_bytes("body", in.p + nhead, nbody);
    say();
    copy_tables(".before-", rec);
}

void (*rt_journal_compact)(void);

static void play_end(void) {
    if (!pl.loose) return;
    // The tables as a file with one line for each row: that is easy to compare.
    Str *path;
    i64 size, *lines;
    journal_peek(&path, &size, &lines);
    if (!path) return;
    *lines = (i64)1 << 60;
    rt_journal_compact();
}

void rec_finish(void) {
    if (rec_on == REC_WRITE) {
        event(K_EXIT, 0, false);
        close_log();
        rec_on = 0;
    }
    if (rec_on != REC_PLAY || pl.stopped) return;
    pl.stopped = true;
    if (pl.ended) play_end();
    if (pl.hole) gap(pl.hole, false);
    i64 left = 0;
    for (i64 r = pl.first + 1; r <= pl.nruns; r++) left += pl.ans[r] != 0 && !pl.answered[r] && r > 1;
    say_num("end", pl.nruns - 1), say_num("first", pl.first), say_num("unanswered", left), say_num("logs", pl.bases + 1), say_num("stopped", !pl.ended);
    if (pl.damaged) say_num("damaged", pl.damaged);
    say();
}

// --- what a run saw: the tool links the program that it plays back to these instead of the functions of table.c ---

static void saw(TableDecl *t, i64 id) {
    if (rec_on != REC_PLAY || pl.show_all || !shown(rec_run)) return;
    say_num("saw", rec_run - 1), say_str("table", t->name), say_num("id", id);
    say();
}
Row rec_table_get(TableDecl *t, i64 id) {
    Row r = table_get(t, id);
    if (r) saw(t, id);
    return r;
}
Row rec_table_find(TableDecl *t, i64 n, const u64 *conds) {
    Row r = table_find(t, n, conds);
    if (r) saw(t, (i64)r[0]);
    return r;
}
List *rec_table_all(TableDecl *t, i64 n, const u64 *conds) {
    List *l = table_all(t, n, conds);
    for (i64 i = 0; i < l->len; i++) saw(t, (i64)((Row)list_get(l, i))[0]);
    return l;
}
i64 rec_table_count(TableDecl *t, i64 n, const u64 *conds) {
    if (rec_on == REC_PLAY && n > 0 && shown(rec_run)) rec_table_all(t, n, conds);
    return table_count(t, n, conds);
}
List *rec_table_list(TableDecl *t) {
    List *l = table_list(t);
    for (i64 i = 0; i < l->len; i++) saw(t, (i64)((Row)list_get(l, i))[0]);
    return l;
}
Row rec_table_next(TableDecl *t, i64 *pos) {
    Row r = table_next(t, pos);
    if (r) saw(t, (i64)r[0]);
    return r;
}
List *rec_table_part(TableDecl *t, i64 n, const u64 *conds, i64 *at) {
    List *l = table_part(t, n, conds, at);
    for (i64 i = 0; l && i < l->len; i++) saw(t, (i64)((Row)list_get(l, i))[0]);
    return l;
}
List *rec_table_slice(TableDecl *t, i64 a, i64 ka, i64 b, i64 kb, i64 step) {
    List *l = table_list(t);
    for (i64 i = 0; i < l->len; i++) saw(t, (i64)((Row)list_get(l, i))[0]);
    return listSlice(l, a, ka, b, kb, step);
}
