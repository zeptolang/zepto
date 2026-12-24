// JSON: the parser, whose errors name the line and the column, the conversion into the type that is
// asked for, and the writer. Errors and texts are those of version 0.2.7 and before; BIG_DIGITS is newer.
// No type has a function of its own: the conversion and the writer walk its description (Desc).
#include "desc.h"
#include "json.h"
#include "map.h"
#include "rt.h"
#include "simd.h"
#include "strings.h"

List *list_new(i64 len, i64 esz, int kind);
void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
i64 map_has(void *m, u64 k);
void *setFrom(List *l, Desc *kd, i64 kkind);
i64 map_next(void *m, i64 i, i64 n);
u64 map_key(void *m, i64 j);
u64 map_val(void *m, i64 j);
Str *showInt(i64 v);
i64 strEq(Str *a, Str *b);
u64 value_copy(Desc *d, u64 v);

enum { DEPTH = 10000, FAST_DEPTH = 512 }; // how deep JSON may be nested, in requests and in the data file
enum { BIG_DIGITS = 10000 }; // of a `big` in a request: work with a number grows with the square of its length

// --- shared fast helpers & read-only byte/numeric tables (zero pointer relocations) ---

static const char digits2[201] =
    "0001020304050607080910111213141516171819"
    "2021222324252627282930313233343536373839"
    "4041424344454647484950515253545556575859"
    "6061626364656667686970717273747576777879"
    "8081828384858687888990919293949596979899";

static const f64 pow10_f64[23] = {
    1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,  1e8,  1e9,  1e10, 1e11,
    1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22
};

static const u64 u64_pow10[20] = {
    1ULL,
    10ULL,
    100ULL,
    1000ULL,
    10000ULL,
    100000ULL,
    1000000ULL,
    10000000ULL,
    100000000ULL,
    1000000000ULL,
    10000000000ULL,
    100000000000ULL,
    1000000000000ULL,
    10000000000000ULL,
    100000000000000ULL,
    1000000000000000ULL,
    10000000000000000ULL,
    100000000000000000ULL,
    1000000000000000000ULL,
    10000000000000000000ULL
};

// Exact slice of float.c's pow10tab for p in [-4, 24] (covers all finite floats in [1e-4, 1e16)).
#define POW10_SHORT_MIN (-4)
#define POW10_SHORT_MAX 24
static const u64 pow10_short[29][2] = {
    {0xd1b71758e219652cULL, 0x2c3c9eecbfb15b57ULL}, // p = -4
    {0x83126e978d4fdf3cULL, 0x9ba5e353f7ced916ULL}, // p = -3
    {0xa3d70a3d70a3d70bULL, 0xc28f5c28f5c28f5cULL}, // p = -2
    {0xcccccccccccccccdULL, 0x3333333333333333ULL}, // p = -1
    {0x8000000000000000ULL, 0x0000000000000000ULL}, // p =  0
    {0xa000000000000000ULL, 0x0000000000000000ULL}, // p =  1
    {0xc800000000000000ULL, 0x0000000000000000ULL}, // p =  2
    {0xfa00000000000000ULL, 0x0000000000000000ULL}, // p =  3
    {0x9c40000000000000ULL, 0x0000000000000000ULL}, // p =  4
    {0xc350000000000000ULL, 0x0000000000000000ULL}, // p =  5
    {0xf424000000000000ULL, 0x0000000000000000ULL}, // p =  6
    {0x9896800000000000ULL, 0x0000000000000000ULL}, // p =  7
    {0xbebc200000000000ULL, 0x0000000000000000ULL}, // p =  8
    {0xee6b280000000000ULL, 0x0000000000000000ULL}, // p =  9
    {0x9502f90000000000ULL, 0x0000000000000000ULL}, // p = 10
    {0xba43b74000000000ULL, 0x0000000000000000ULL}, // p = 11
    {0xe8d4a51000000000ULL, 0x0000000000000000ULL}, // p = 12
    {0x9184e72a00000000ULL, 0x0000000000000000ULL}, // p = 13
    {0xb5e620f480000000ULL, 0x0000000000000000ULL}, // p = 14
    {0xe35fa931a0000000ULL, 0x0000000000000000ULL}, // p = 15
    {0x8e1bc9bf04000000ULL, 0x0000000000000000ULL}, // p = 16
    {0xb1a2bc2ec5000000ULL, 0x0000000000000000ULL}, // p = 17
    {0xde0b6b3a76400000ULL, 0x0000000000000000ULL}, // p = 18
    {0x8ac7230489e80000ULL, 0x0000000000000000ULL}, // p = 19
    {0xad78ebc5ac620000ULL, 0x0000000000000000ULL}, // p = 20
    {0xd8d726b7177a8000ULL, 0x0000000000000000ULL}, // p = 21
    {0x878678326eac9000ULL, 0x0000000000000000ULL}, // p = 22
    {0xa968163f0a57b400ULL, 0x0000000000000000ULL}, // p = 23
    {0xd3c21bcecceda100ULL, 0x0000000000000000ULL}, // p = 24
};

static inline bool bytes_eq(const u8 *a, const u8 *b, i64 n) {
    while (n >= 8) {
        u64 x, y;
        __builtin_memcpy(&x, a, 8);
        __builtin_memcpy(&y, b, 8);
        if (x != y) return false;
        a += 8, b += 8, n -= 8;
    }
    if (n >= 4) {
        u32 x, y;
        __builtin_memcpy(&x, a, 4);
        __builtin_memcpy(&y, b, 4);
        if (x != y) return false;
        a += 4, b += 4, n -= 4;
    }
    while (n > 0) {
        if (*a++ != *b++) return false;
        n--;
    }
    return true;
}

static inline void copy_small(u8 *dst, const u8 *src, i64 n) {
    if (n <= 16) {
        if (n >= 8) {
            u64 a, b;
            __builtin_memcpy(&a, src, 8);
            __builtin_memcpy(&b, src + n - 8, 8);
            __builtin_memcpy(dst, &a, 8);
            __builtin_memcpy(dst + n - 8, &b, 8);
        } else if (n >= 4) {
            u32 a, b;
            __builtin_memcpy(&a, src, 4);
            __builtin_memcpy(&b, src + n - 4, 4);
            __builtin_memcpy(dst, &a, 4);
            __builtin_memcpy(dst + n - 4, &b, 4);
        } else if (n >= 2) {
            dst[0] = src[0];
            dst[1] = src[1];
            if (n == 3) dst[2] = src[2];
        } else if (n == 1) {
            dst[0] = src[0];
        }
        return;
    }
    memcpy(dst, src, (size_t)n);
}

static inline Str *jstr_new(const u8 *src, i64 len) {
    Str *s = rt_alloc(sizeof(Str) + (u64)len, ATOMIC);
    u8 *dst = (u8 *)(s + 1);
    s->len = len;
    s->p = dst;
    copy_small(dst, src, len);
    return s;
}

// Non-zero iff any of the 8 bytes in w is < 0x20, '"', or '\\' (valid for arbitrary UTF-8).
static inline u64 swar_str_stop(u64 w) {
    u64 ctrl = (w - 0x2020202020202020ULL) & ~w & 0x8080808080808080ULL;
    u64 q = w ^ 0x2222222222222222ULL;
    u64 has_q = (q - 0x0101010101010101ULL) & ~q & 0x8080808080808080ULL;
    u64 s = w ^ 0x5C5C5C5C5C5C5C5CULL;
    u64 has_s = (s - 0x0101010101010101ULL) & ~s & 0x8080808080808080ULL;
    return ctrl | has_q | has_s;
}

// Non-zero iff any of the 8 bytes in w is < 0x20, >= 0x80, '"', or '\\'.
static inline u64 swar_ascii_stop(u64 w) {
    u64 range = (w | (w - 0x2020202020202020ULL)) & 0x8080808080808080ULL;
    u64 q = w ^ 0x2222222222222222ULL;
    u64 has_q = (q - 0x0101010101010101ULL) & ~q & 0x8080808080808080ULL;
    u64 s = w ^ 0x5C5C5C5C5C5C5C5CULL;
    u64 has_s = (s - 0x0101010101010101ULL) & ~s & 0x8080808080808080ULL;
    return range | has_q | has_s;
}

// --- the tree ---

static _Noreturn void pfail(Parser *p, const char *what, Str *more) {
    i64 line = 1, last = -1;
    for (i64 k = 0; k < p->i; k++)
        if (p->s[k] == '\n') line++, last = k;
    if (more) failf("JSON: line %d, column %d: %c%s", line, p->i - last, what, more);
    failf("JSON: line %d, column %d: %c", line, p->i - last, what);
}

static inline void space(Parser *p) {
    const u8 *s = p->s;
    i64 i = p->i, n = p->n;
    if (i < n && s[i] > ' ') return;
    if (i < n && s[i] == ' ') {
        i++;
        if (i < n && s[i] > ' ') {
            p->i = i;
            return;
        }
    }
    while (i < n && (s[i] == ' ' || s[i] == '\t' || s[i] == '\r' || s[i] == '\n')) i++;
    p->i = i;
}

static u8 peek(Parser *p) {
    space(p);
    if (p->i < p->n) return p->s[p->i];
    pfail(p, "the text ends too early", 0);
}

static Str *sub(Parser *p, i64 a, i64 b) { return jstr_new(p->s + a, b - a); }

static void push(JNode *n, JNode *c, Str *key) {
    if (n->n == n->cap) {
        i64 cap = n->cap ? n->cap * 2 : 4;
        JNode **l = rt_alloc((u64)cap * 8, SCAN);
        if (n->n) memcpy(l, n->list, (size_t)n->n * 8);
        n->list = l;
        if (n->kind == '{') {
            Str **k = rt_alloc((u64)cap * 8, SCAN);
            if (n->n) memcpy(k, n->keys, (size_t)n->n * 8);
            n->keys = k;
        }
        n->cap = cap;
    }
    n->list[n->n] = c;
    if (n->kind == '{') n->keys[n->n] = key;
    n->n++;
}

// The grammar of a JSON number, as json.Valid checks it: -?(0|[1-9]\d*)(\.\d+)?([eE][+-]?\d+)?
static bool valid_number(const u8 *s, i64 n) {
    i64 i = 0;
#define DIG(k) ((k) < n && s[k] >= '0' && s[k] <= '9')
    if (i < n && s[i] == '-') i++;
    if (!DIG(i)) return false;
    if (s[i] == '0') i++;
    else
        while (DIG(i)) i++;
    if (i < n && s[i] == '.') {
        i++;
        if (!DIG(i)) return false;
        while (DIG(i)) i++;
    }
    if (i < n && (s[i] == 'e' || s[i] == 'E')) {
        i++;
        if (i < n && (s[i] == '+' || s[i] == '-')) i++;
        if (!DIG(i)) return false;
        while (DIG(i)) i++;
    }
#undef DIG
    return i == n;
}

static inline i64 hexval(u8 c) {
    if (c >= '0' && c <= '9') return c - '0';
    if ((c | 0x20) >= 'a' && (c | 0x20) <= 'f') return (c | 0x20) - 'a' + 10;
    return -1;
}

static i32 hex4(Parser *p) {
    if (p->i + 4 <= p->n) {
        i32 v = 0;
        bool ok = true;
        for (i64 k = 0; k < 4; k++) {
            i64 h = hexval(p->s[p->i + k]);
            if (h < 0) ok = false;
            v = v * 16 + (i32)h;
        }
        if (ok) {
            p->i += 4;
            return v;
        }
    }
    pfail(p, "bad \\u escape", 0);
}

static inline bool surrogate(i32 r) { return r >= 0xD800 && r < 0xE000; }

static inline i64 put_rune(u8 *b, i32 r) { // utf8.AppendRune for a valid rune
    if (r < 0x80) return b[0] = (u8)r, 1;
    if (r < 0x800) return b[0] = (u8)(0xC0 | r >> 6), b[1] = (u8)(0x80 | (r & 0x3F)), 2;
    if (r < 0x10000) return b[0] = (u8)(0xE0 | r >> 12), b[1] = (u8)(0x80 | (r >> 6 & 0x3F)), b[2] = (u8)(0x80 | (r & 0x3F)), 3;
    b[0] = (u8)(0xF0 | r >> 18), b[1] = (u8)(0x80 | (r >> 12 & 0x3F)), b[2] = (u8)(0x80 | (r >> 6 & 0x3F)), b[3] = (u8)(0x80 | (r & 0x3F));
    return 4;
}

static Str *pstr(Parser *p) {
    p->i++;
    i64 start = p->i;
    const u8 *s = p->s;
    i64 i = start, n = p->n;
    while (i + 8 <= n) {
        u64 w;
        __builtin_memcpy(&w, s + i, 8);
        if (swar_str_stop(w)) break;
        i += 8;
    }
    while (i < n && s[i] != '"' && s[i] != '\\' && s[i] >= ' ') i++;
    p->i = i;
    if (i < n && s[i] == '"') {
        p->i = i + 1;
        return jstr_new(s + start, i - start);
    }
    Buf b = {0};
    buf_add(&b, s + start, i - start);
    for (;;) {
        if (p->i >= p->n) pfail(p, "a string is not closed", 0);
        u8 c = p->s[p->i];
        if (c < ' ') pfail(p, "a control character in a string must be escaped", 0);
        p->i++;
        if (c == '"') return buf_done(&b);
        if (c != '\\') {
            i64 run = p->i - 1;
            while (p->i < p->n && p->s[p->i] != '"' && p->s[p->i] != '\\' && p->s[p->i] >= ' ') p->i++;
            buf_add(&b, p->s + run, p->i - run);
            continue;
        }
        if (p->i >= p->n) pfail(p, "a string is not closed", 0);
        c = p->s[p->i++];
        const char *from = "\"\\/bfnrt", *to = "\"\\/\b\f\n\r\t";
        i64 j = 0;
        while (from[j] && from[j] != c) j++;
        if (from[j]) {
            buf_add(&b, (const u8 *)to + j, 1);
        } else if (c == 'u') {
            i32 r = hex4(p);
            if (surrogate(r)) {
                if (p->i + 2 <= p->n && p->s[p->i] == '\\' && p->s[p->i + 1] == 'u') {
                    p->i += 2;
                    i32 r2 = hex4(p);
                    // utf16.DecodeRune: U+FFFD unless r is the first half and r2 the second
                    if (r >= 0xD800 && r < 0xDC00 && r2 >= 0xDC00 && r2 < 0xE000) r = ((r - 0xD800) << 10 | (r2 - 0xDC00)) + 0x10000;
                    else r = 0xFFFD;
                }
                if (surrogate(r) || r == 0xFFFD) pfail(p, "half a character in a \\u escape", 0);
            }
            u8 e[4];
            buf_add(&b, e, put_rune(e, r));
        } else {
            p->i--;
            pfail(p, "unknown escape in a string", 0);
        }
    }
}

static i64 rune_width(const u8 *s, i64 n) { // the width of the first rune, as utf8.DecodeRuneInString
    u8 c = s[0];
    if (c < 0x80) return 1;
    i64 need = c < 0xC2 ? 0 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : c < 0xF5 ? 4 : 0;
    if (need == 0 || n < need) return 1;
    u8 lo = c == 0xE0 ? 0xA0 : c == 0xF0 ? 0x90 : 0x80, hi = c == 0xED ? 0x9F : c == 0xF4 ? 0x8F : 0xBF;
    if (s[1] < lo || s[1] > hi) return 1;
    for (i64 k = 2; k < need; k++)
        if (s[k] < 0x80 || s[k] > 0xBF) return 1;
    return need;
}

static Str *lit_word(int w) {
    static const char words[3][6] = {"true", "false", "null"};
    static Str cache[3]; // initialized lazily so the image has zero relocations
    if (!cache[w].p) {
        cache[w].len = w == 1 ? 5 : 4;
        cache[w].p = (const u8 *)words[w];
    }
    return &cache[w];
}

static void pfill(Parser *p, JNode *n);

static JNode *pvalue(Parser *p, JNode *parent, Str *at) {
    JNode *n = rt_alloc(sizeof(JNode), SCAN);
    n->parent = parent, n->at = at, n->request = parent && parent->request;
    pfill(p, n);
    return n;
}

static void pfill(Parser *p, JNode *n) {
    u8 c = peek(p);
    if (++p->depth > DEPTH) pfail(p, "nested too deeply", 0);
    if (c == '{' || c == '[') {
        n->kind = c;
        p->i++;
        u8 end = c + 2;
        if (peek(p) == end) {
            p->i++;
            p->depth--;
            return;
        }
        for (;;) {
            Str *k = 0;
            if (c == '{') {
                if (peek(p) != '"') pfail(p, "expected a key in double quotes", 0);
                k = pstr(p);
                if (peek(p) != ':') pfail(p, "expected `:`", 0);
                p->i++;
            }
            push(n, pvalue(p, n, 0), k);
            u8 d = peek(p);
            if (d != ',' && d != end) pfail(p, end == '}' ? "expected `,` or `}`" : "expected `,` or `]`", 0);
            p->i++;
            if (d == end) {
                p->depth--;
                return;
            }
        }
    } else if (c == '"') {
        n->kind = '"';
        n->text = pstr(p);
    } else if (c == '-' || (c >= '0' && c <= '9')) {
        i64 start = p->i;
        bool f = false;
        while (p->i < p->n) {
            u8 d = p->s[p->i];
            if (!(d == '+' || d == '-' || d == '.' || d == 'e' || d == 'E' || (d >= '0' && d <= '9'))) break;
            f = f || d == '.' || d == 'e' || d == 'E';
            p->i++;
        }
        n->kind = f ? 'f' : 'i';
        n->text = sub(p, start, p->i);
        if (!valid_number(p->s + start, p->i - start)) {
            p->i = start;
            pfail(p, "bad number ", n->text);
        }
    } else {
        static const char words[3][6] = {"true", "false", "null"};
        for (int w = 0; w < 3; w++) {
            i64 len = w == 1 ? 5 : 4;
            if (p->n - p->i >= len && memcmp(p->s + p->i, words[w], (size_t)len) == 0) {
                p->i += len;
                n->kind = w == 2 ? 'n' : 'b';
                n->text = lit_word(w);
                p->depth--;
                return;
            }
        }
        pfail(p, "unexpected ", quote(sub(p, p->i, p->i + rune_width(p->s + p->i, p->n - p->i))));
    }
    p->depth--;
}

// --- conversion into the type that is asked for ---

static Str *node_at(JNode *m) {
    if (m->at) return m->at;
    JNode *par = m->parent;
    if (!par) return S("");
    for (i64 i = 0; i < par->n; i++) {
        if (par->list[i] == m) {
            if (par->kind == '{') return rt_cat(S("."), par->keys[i]);
            return rt_sprintf("[%d]", i);
        }
    }
    return S("");
}

static Str *path(JNode *n) { // of at most DEPTH parts, each perhaps long: put together at once
    i64 k = 0;
    for (JNode *m = n; m; m = m->parent) k++;
    Str **parts = rt_alloc((u64)k * 8, SCAN);
    for (JNode *m = n; m; m = m->parent) parts[--k] = node_at(m);
    Buf b = {0};
    for (JNode *m = n; m; m = m->parent) buf_str(&b, parts[k++]);
    return buf_done(&b);
}

static _Noreturn void bad(JNode *n, Str *want) {
    Str *p = path(n);
    if (p->len == 0) p = S("the value");
    if (n->form) failf("JSON: %s should be %s, but it is %s", p, want, quote(n->text));
    const char *have = "";
    switch (n->kind) {
    case 'n': have = "null"; break;
    case 'b': have = "a bool"; break;
    case 'i': have = "an int"; break;
    case 'f': have = "a float"; break;
    case '"': have = "a string"; break;
    case '[': have = "a list"; break;
    case '{': have = "an object"; break;
    }
    failf("JSON: %s should be %s, but it is %c", p, want, have);
}

static int atoi_bytes(const u8 *p, i64 len, i64 *out);
static int atoi_(Str *s, i64 *out);
static bool rt_float_text(Str *t, f64 *f);

// retype turns the text of a form field into the kind of value that is asked for, where it can.
static void retype(JNode *n, i64 kind) {
    if (!n->form || n->kind != '"') return;
    Str *t = n->text;
    i64 v;
    f64 f;
    switch (kind) {
    case 'i':
        if (atoi_(t, &v) && !(t->len && t->p[0] == '+')) n->kind = 'i';
        break;
    case 'f':
        if (rt_float_text(t, &f) && str_strip(t)->len == t->len && f == f && f - f == f - f) n->kind = 'f', n->text = formatFloat(f, 'g', -1);
        break;
    case 'b':
        if ((t->len == 2 && memcmp(t->p, "on", 2) == 0) || (t->len == 4 && memcmp(t->p, "true", 4) == 0)) n->kind = 'b', n->text = S("true");
        else if (t->len == 5 && memcmp(t->p, "false", 5) == 0) n->kind = 'b';
        break;
    case '[': {
        JNode *one = rt_alloc(sizeof(JNode), SCAN);
        *one = *n;
        one->parent = n, one->at = S("[0]");
        n->kind = '[', n->text = S(""), n->form = false, n->n = 0, n->cap = 0;
        push(n, one, 0);
        break;
    }
    }
}

static void want(JNode *n, i64 kind, const char *what) {
    retype(n, kind);
    if (n->kind != kind) bad(n, str_c(what));
}

static JNode *field(JNode *n, Str *name) {
    i64 len = name->len;
    const u8 *np = name->p;
    for (i64 i = n->n - 1; i >= 0; i--) {
        Str *k = n->keys[i];
        if (k->len == len && bytes_eq(k->p, np, len)) return n->list[i];
    }
    return 0;
}

static _Noreturn void missing(JNode *n, Str *name) { failf("JSON: %s.%s is missing", path(n), name); }

static void tuple(JNode *n, i64 k) {
    if (n->kind != '[' || n->n != k) bad(n, rt_sprintf("a list of %d values", k));
}

// strconv.Atoi for the text of a JSON int or a key: 1 and *out, or 0 if it does not fit or is no number
static int atoi_bytes(const u8 *p, i64 len, i64 *out) {
    i64 i = 0;
    bool neg = false;
    if (len > 0 && (p[0] == '+' || p[0] == '-')) neg = p[0] == '-', i = 1;
    if (i == len) return 0;
    u64 v = 0;
    for (; i < len; i++) {
        u8 c = p[i];
        if (c < '0' || c > '9') return 0;
        if (v > ((u64)1 << 63) / 10) return 0;
        v = v * 10 + (u64)(c - '0');
        if (v > ((u64)1 << 63)) return 0;
    }
    if (!neg && v == ((u64)1 << 63)) return 0;
    *out = neg ? (i64)(0 - v) : (i64)v;
    return 1;
}

static int atoi_(Str *s, i64 *out) { return atoi_bytes(s->p, s->len, out); }

static inline bool scalar(Desc *d) { return d->kind == K_INT || d->kind == K_FLOAT || d->kind == K_BOOL; }
static inline bool boxed(Desc *d) { return scalar(d) || d->kind == K_OPT; }

// The variant descriptions of desc.h, with what the compiler adds after the types for JSON: the
// names of the fields ("" when they have none) and the single object of a variant without values.
static inline Str *variant_field(Variant *v, i64 i) { return (Str *)v->args[v->n + i]; }
static inline u64 variant_single(Variant *v) { return (u64)v->args[2 * v->n]; }
static inline bool enum_builtin(Desc *d) { return (i64)d->args[1 + d->n] == 1; }

// A struct: {K_STRUCT, n, name, (field name, field description) * n, default * n}: a default is a
// function of the program that returns the default value of the field (as a word), or 0.
typedef u64 (*Default)(void);
static inline Default struct_default(Desc *d, i64 i) { return (Default)d->args[1 + 2 * d->n + i]; }
// ... check * n: 0, or a function of the program that returns the message of the first rule of the
// field that its value breaks, or 0.
typedef Str *(*Check)(u64);
static inline Check struct_check(Desc *d, i64 i) { return (Check)d->args[1 + 3 * d->n + i]; }

// broken: a value that does not follow a rule such as str(1..200)
static _Noreturn void broken(JNode *n, Str *m) { failf("JSON: %s %s", path(n), m); }

static u64 conv(JNode *n, Desc *d) {
    switch (d->kind) {
    case K_INT: {
        retype(n, 'i');
        if (n->kind != 'i') bad(n, S("an int")); // also 5.0 and 1e3: as in Python, they are floats
        i64 v;
        if (!atoi_(n->text, &v)) bad(n, S("an int of at most 64 bits"));
        if (n->request && (v > ((i64)1 << 53) - 1 || v < -(((i64)1 << 53) - 1))) {
            Str *p = path(n);
            failf("JSON: %s is too large: whole numbers in requests must be between -2^53 and 2^53", p->len ? p : S("the value"));
        }
        return (u64)v;
    }
    case K_BIG:
        want(n, 'i', "an int");
        if (n->request && n->text->len - (n->text->p[0] == '-') > BIG_DIGITS) {
            Str *p = path(n);
            failf("JSON: %s is too large: whole numbers in requests may have at most %d digits", p->len ? p : S("the value"), (i64)BIG_DIGITS);
        }
        return (u64)bigLit(n->text);
    case K_FLOAT: {
        retype(n, 'f');
        if (n->kind != 'i' && n->kind != 'f') bad(n, S("a number"));
        f64 f;
        if (rt_parse_float(n->text->p, n->text->len, &f) != 0) {
            Str *p = path(n);
            failf("JSON: %s is too large for a float", p->len ? p : S("the value"));
        }
        return float_bits(f);
    }
    case K_BOOL:
        want(n, 'b', "a bool");
        return n->text->len == 4;
    case K_STR:
        want(n, '"', "a string");
        return (u64)n->text;
    case K_LIST:
    case K_SET: {
        want(n, '[', "a list");
        Desc *e = d->args[0];
        List *l = list_new(n->n, e->kind == K_BOOL ? 1 : 8, scalar(e) ? ATOMIC : SCAN);
        for (i64 i = 0; i < n->n; i++) list_set(l, i, conv(n->list[i], e));
        if (d->kind == K_SET) return (u64)setFrom(l, e, scalar(e) ? ATOMIC : SCAN);
        return (u64)l;
    }
    case K_OPT: {
        if (n->kind == 'n' || (n->form && n->kind == '"' && n->text->len == 0)) return 0; // an empty field of a form
        u64 v = conv(n, d->args[0]);
        return boxed(d->args[0]) ? (u64)rt_box(v) : v;
    }
    case K_MAP: {
        want(n, '{', "an object");
        Desc *kd = d->args[0], *vd = d->args[1];
        void *m = map_new(kd, scalar(kd) ? ATOMIC : SCAN, scalar(vd) ? ATOMIC : SCAN);
        for (i64 i = 0; i < n->n; i++) {
            u64 k = (u64)n->keys[i];
            if (kd->kind == K_INT) {
                i64 v;
                if (!atoi_(n->keys[i], &v)) failf("JSON: the key %s should be an int", quote(n->keys[i]));
                k = (u64)v;
            }
            map_set(m, k, conv(n->list[i], vd));
        }
        return (u64)m;
    }
    case K_TUPLE: {
        tuple(n, d->n);
        bool all = true;
        for (i64 i = 0; i < d->n; i++) all = all && scalar(d->args[i]);
        u64 *t = rt_alloc(8 * (u64)d->n, all ? ATOMIC : SCAN);
        for (i64 i = 0; i < d->n; i++) t[i] = conv(n->list[i], d->args[i]);
        return (u64)t;
    }
    case K_STRUCT: {
        want(n, '{', "an object");
        bool all = true;
        for (i64 i = 0; i < d->n; i++) all = all && scalar(d->args[2 + 2 * i]);
        u64 *x = rt_alloc(8 * (u64)(d->n > 0 ? d->n : 1), all ? ATOMIC : SCAN);
        for (i64 i = 0; i < d->n; i++) {
            Str *name = (Str *)d->args[1 + 2 * i];
            JNode *c = field(n, name);
            if (c) {
                x[i] = conv(c, d->args[2 + 2 * i]);
                Str *m = struct_check(d, i) ? struct_check(d, i)(x[i]) : 0;
                if (m) broken(c, m);
            } else if (struct_default(d, i)) x[i] = value_copy(d->args[2 + 2 * i], struct_default(d, i)()); // a value of its own (0.2.4)
            else missing(n, name);
        }
        return (u64)x;
    }
    case K_ENUM: {
        if (enum_builtin(d)) { // Json: JNull, JBool, JInt, JFloat, JStr, JList, JMap
            static const char kinds[] = "nbif\"[{";
            i64 k = 0;
            while (kinds[k] != n->kind) k++;
            Variant *v = (Variant *)d->args[1 + k];
            if (v->n == 0) return variant_single(v);
            u64 *x = rt_alloc(16, SCAN);
            x[0] = (u64)k;
            x[1] = conv(n, v->args[0]);
            return (u64)x;
        }
        Str *tag = S("");
        JNode *c = 0;
        if (n->kind == '"') tag = n->text;
        else if (n->kind == '{' && n->n == 1) tag = n->keys[0], c = n->list[0];
        for (i64 k = 0; k < d->n; k++) {
            Variant *v = (Variant *)d->args[1 + k];
            if (!strEq(v->name, tag)) continue;
            if (v->n == 0) return variant_single(v);
            if (!c) break;
            bool named = variant_field(v, 0)->len > 0;
            if (named) want(c, '{', "an object");
            else tuple(c, v->n);
            u64 *x = rt_alloc(8 * (u64)(1 + v->n), SCAN);
            x[0] = (u64)k;
            for (i64 i = 0; i < v->n; i++) {
                if (named) {
                    JNode *f = field(c, variant_field(v, i));
                    if (!f) missing(c, variant_field(v, i));
                    x[1 + i] = conv(f, v->args[i]);
                } else {
                    x[1 + i] = conv(c->list[i], v->args[i]);
                }
            }
            return (u64)x;
        }
        Buf b = {0};
        buf_c(&b, "one of ");
        for (i64 k = 0; k < d->n; k++) {
            if (k > 0) buf_c(&b, ", ");
            buf_str(&b, ((Variant *)d->args[1 + k])->name);
        }
        bad(n, buf_done(&b));
    }
    }
    failc("JSON: a value of this type has no JSON form");
}

// --- direct streaming typed parser for json_parse (falls back to pvalue+conv on any error/edge case) ---

typedef struct {
    u64 *slot;
    Desc *d;
    Default fn;
} DefItem;

typedef struct {
    const u8 *p;
    const u8 *end;
    i64 depth;
    DefItem *defs;
    i64 ndefs, capdefs;
    DefItem defs_inline[8];
    u8 kbuf[128];
} FastParser;

static void fp_defer_default(FastParser *fp, u64 *slot, Desc *d, Default fn) {
    if (fp->ndefs == fp->capdefs) {
        i64 ncap = fp->capdefs ? fp->capdefs * 2 : 16;
        DefItem *arr = rt_alloc((u64)ncap * sizeof(DefItem), SCAN);
        if (fp->ndefs > 0) memcpy(arr, fp->defs, (size_t)fp->ndefs * sizeof(DefItem));
        fp->defs = arr;
        fp->capdefs = ncap;
    }
    fp->defs[fp->ndefs].slot = slot;
    fp->defs[fp->ndefs].d = d;
    fp->defs[fp->ndefs].fn = fn;
    fp->ndefs++;
}

static inline void fp_space(FastParser *fp) {
    const u8 *p = fp->p, *end = fp->end;
    if (p < end && *p > ' ') return;
    if (p < end && *p == ' ') {
        p++;
        if (p < end && *p > ' ') {
            fp->p = p;
            return;
        }
    }
    while (p < end && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) p++;
    fp->p = p;
}

static inline bool fp_hex4(const u8 **pp, const u8 *end, i32 *out) {
    const u8 *p = *pp;
    if (end - p < 4) return false;
    i64 h0 = hexval(p[0]), h1 = hexval(p[1]), h2 = hexval(p[2]), h3 = hexval(p[3]);
    if ((h0 | h1 | h2 | h3) < 0) return false;
    *out = (i32)((h0 << 12) | (h1 << 8) | (h2 << 4) | h3);
    *pp = p + 4;
    return true;
}

static bool fp_unescape_into(FastParser *fp, const u8 *start, const u8 *cur, Buf *b) {
    const u8 *p = cur, *end = fp->end;
    buf_add(b, start, p - start);
    for (;;) {
        if (p >= end) return false;
        u8 c = *p;
        if (c < ' ') return false;
        p++;
        if (c == '"') {
            fp->p = p;
            return true;
        }
        if (c != '\\') {
            const u8 *run = p - 1;
            while (p < end && *p != '"' && *p != '\\' && *p >= ' ') p++;
            buf_add(b, run, p - run);
            continue;
        }
        if (p >= end) return false;
        c = *p++;
        u8 rep;
        switch (c) {
        case '"': rep = '"'; break;
        case '\\': rep = '\\'; break;
        case '/': rep = '/'; break;
        case 'b': rep = '\b'; break;
        case 'f': rep = '\f'; break;
        case 'n': rep = '\n'; break;
        case 'r': rep = '\r'; break;
        case 't': rep = '\t'; break;
        case 'u': {
            i32 r;
            if (!fp_hex4(&p, end, &r)) return false;
            if (surrogate(r)) {
                if (end - p >= 2 && p[0] == '\\' && p[1] == 'u') {
                    p += 2;
                    i32 r2;
                    if (!fp_hex4(&p, end, &r2)) return false;
                    if (r >= 0xD800 && r < 0xDC00 && r2 >= 0xDC00 && r2 < 0xE000) r = ((r - 0xD800) << 10 | (r2 - 0xDC00)) + 0x10000;
                    else r = 0xFFFD;
                }
                if (surrogate(r) || r == 0xFFFD) return false;
            }
            u8 e[4];
            buf_add(b, e, put_rune(e, r));
            continue;
        }
        default:
            return false;
        }
        buf_add(b, &rep, 1);
    }
}

static bool fp_str(FastParser *fp, Str **out) {
    const u8 *p = fp->p, *end = fp->end;
    if (p >= end || *p != '"') return false;
    p++;
    const u8 *start = p;
    while (end - p >= 8) {
        u64 w;
        __builtin_memcpy(&w, p, 8);
        if (swar_str_stop(w)) break;
        p += 8;
    }
    while (p < end && *p != '"' && *p != '\\' && *p >= ' ') p++;
    if (__builtin_expect(p < end && *p == '"', 1)) {
        fp->p = p + 1;
        *out = jstr_new(start, p - start);
        return true;
    }
    if (p >= end || *p < ' ') return false;
    Buf b = {0};
    if (!fp_unescape_into(fp, start, p, &b)) return false;
    *out = buf_done(&b);
    return true;
}

static __attribute__((noinline)) bool fp_key_slow(FastParser *fp, const u8 *start, const u8 *p, const u8 **kp, i64 *klen) {
    const u8 *end = fp->end;
    if (p >= end || *p < ' ') return false;
    u8 *kbuf = fp->kbuf;
    i64 kcap = (i64)sizeof fp->kbuf;
    i64 len = p - start;
    if (len > kcap) return false;
    copy_small(kbuf, start, len);
    for (;;) {
        if (p >= end) return false;
        u8 c = *p;
        if (c < ' ') return false;
        p++;
        if (c == '"') {
            fp->p = p;
            *kp = kbuf;
            *klen = len;
            return true;
        }
        if (c != '\\') {
            if (len >= kcap) return false;
            kbuf[len++] = c;
            continue;
        }
        if (p >= end) return false;
        c = *p++;
        u8 rep;
        switch (c) {
        case '"': rep = '"'; break;
        case '\\': rep = '\\'; break;
        case '/': rep = '/'; break;
        case 'b': rep = '\b'; break;
        case 'f': rep = '\f'; break;
        case 'n': rep = '\n'; break;
        case 'r': rep = '\r'; break;
        case 't': rep = '\t'; break;
        case 'u': {
            i32 r;
            if (!fp_hex4(&p, end, &r)) return false;
            if (surrogate(r)) {
                if (end - p >= 2 && p[0] == '\\' && p[1] == 'u') {
                    p += 2;
                    i32 r2;
                    if (!fp_hex4(&p, end, &r2)) return false;
                    if (r >= 0xD800 && r < 0xDC00 && r2 >= 0xDC00 && r2 < 0xE000) r = ((r - 0xD800) << 10 | (r2 - 0xDC00)) + 0x10000;
                    else r = 0xFFFD;
                }
                if (surrogate(r) || r == 0xFFFD) return false;
            }
            if (len + 4 > kcap) return false;
            len += put_rune(kbuf + len, r);
            continue;
        }
        default:
            return false;
        }
        if (len >= kcap) return false;
        kbuf[len++] = rep;
    }
}

// Parse a JSON string key without heap allocation when unescaped (or short escaped).
static inline bool fp_key(FastParser *fp, const u8 **kp, i64 *klen) {
    const u8 *p = fp->p, *end = fp->end;
    if (p >= end || *p != '"') return false;
    p++;
    const u8 *start = p;
    while (p < end && *p != '"' && *p != '\\' && *p >= ' ') p++;
    if (__builtin_expect(p < end && *p == '"', 1)) {
        fp->p = p + 1;
        *kp = start;
        *klen = p - start;
        return true;
    }
    return fp_key_slow(fp, start, p, kp, klen);
}

static inline bool fp_int(FastParser *fp, i64 *out) {
    const u8 *p = fp->p, *end = fp->end;
    if (p >= end) return false;
    bool neg = false;
    if (*p == '-') {
        neg = true;
        p++;
        if (p >= end) return false;
    }
    u8 c = *p;
    if (c < '0' || c > '9') return false;
    u64 v = 0;
    if (c == '0') {
        p++;
        if (p < end && *p >= '0' && *p <= '9') return false;
    } else {
        const u8 *dstart = p;
        v = (u64)(c - '0');
        p++;
        while (p < end && *p >= '0' && *p <= '9') {
            if (p - dstart < 18) {
                v = v * 10 + (u64)(*p - '0');
            } else {
                if (v > ((u64)1 << 63) / 10) return false;
                v = v * 10 + (u64)(*p - '0');
                if (v > ((u64)1 << 63)) return false;
            }
            p++;
        }
        if (!neg && v == ((u64)1 << 63)) return false;
    }
    if (p < end && (*p == '.' || *p == 'e' || *p == 'E' || *p == '+' || *p == '-')) return false;
    fp->p = p;
    *out = neg ? (i64)(0 - v) : (i64)v;
    return true;
}

static inline bool fp_float(FastParser *fp, f64 *out) {
    const u8 *p = fp->p, *end = fp->end;
    if (p >= end) return false;
    const u8 *start = p;
    bool neg = false;
    if (*p == '-') {
        neg = true;
        p++;
        if (p >= end) return false;
    }
    u8 c = *p;
    if (c < '0' || c > '9') return false;
    u64 mant = 0;
    i64 nd = 0;
    bool exact = true;
    if (c == '0') {
        p++;
        if (p < end && *p >= '0' && *p <= '9') return false;
    } else {
        do {
            if (nd < 15) mant = mant * 10 + (u64)(*p - '0');
            else exact = false;
            nd++;
            p++;
        } while (p < end && *p >= '0' && *p <= '9');
    }
    i64 frac = 0;
    if (p < end && *p == '.') {
        p++;
        if (p >= end || *p < '0' || *p > '9') return false;
        do {
            u8 d = *p++;
            if (mant == 0 && d == '0') {
                frac++;
            } else if (nd < 15) {
                mant = mant * 10 + (u64)(d - '0');
                nd++;
                frac++;
            } else {
                exact = false;
            }
        } while (p < end && *p >= '0' && *p <= '9');
    }
    i64 exp = 0;
    if (p < end && (*p == 'e' || *p == 'E')) {
        p++;
        bool eneg = false;
        if (p < end && (*p == '+' || *p == '-')) {
            eneg = (*p == '-');
            p++;
        }
        if (p >= end || *p < '0' || *p > '9') return false;
        i64 ev = 0;
        do {
            if (ev < 10000) ev = ev * 10 + (*p - '0');
            p++;
        } while (p < end && *p >= '0' && *p <= '9');
        exp = eneg ? -ev : ev;
    }
    if (p < end && (*p == '+' || *p == '-' || *p == '.' || *p == 'e' || *p == 'E')) return false;
    fp->p = p;
    if (exact) {
        if (mant == 0) {
            *out = neg ? -0.0 : 0.0;
            return true;
        }
        i64 e = exp - frac;
        if (e >= -22 && e <= 22) {
            f64 f = (f64)mant;
            if (neg) f = -f;
            if (e > 0) f *= pow10_f64[e];
            else if (e < 0) f /= pow10_f64[-e];
            *out = f;
            return true;
        }
    }
    return rt_parse_float(start, p - start, out) == 0;
}

static inline bool fp_bool(FastParser *fp, u64 *out) {
    const u8 *p = fp->p, *end = fp->end;
    if (end - p >= 4 && p[0] == 't' && p[1] == 'r' && p[2] == 'u' && p[3] == 'e') {
        fp->p = p + 4;
        *out = 1;
        return true;
    }
    if (end - p >= 5 && p[0] == 'f' && p[1] == 'a' && p[2] == 'l' && p[3] == 's' && p[4] == 'e') {
        fp->p = p + 5;
        *out = 0;
        return true;
    }
    return false;
}

static bool fp_skip_str(FastParser *fp) {
    const u8 *p = fp->p, *end = fp->end;
    if (p >= end || *p != '"') return false;
    p++;
    for (;;) {
        while (end - p >= 8) {
            u64 w;
            __builtin_memcpy(&w, p, 8);
            if (swar_str_stop(w)) break;
            p += 8;
        }
        while (p < end && *p != '"' && *p != '\\' && *p >= ' ') p++;
        if (p >= end || *p < ' ') return false;
        if (*p == '"') {
            fp->p = p + 1;
            return true;
        }
        p++; // '\\'
        if (p >= end) return false;
        u8 c = *p++;
        switch (c) {
        case '"': case '\\': case '/': case 'b': case 'f': case 'n': case 'r': case 't':
            break;
        case 'u': {
            i32 r;
            if (!fp_hex4(&p, end, &r)) return false;
            if (surrogate(r)) {
                if (end - p >= 2 && p[0] == '\\' && p[1] == 'u') {
                    p += 2;
                    i32 r2;
                    if (!fp_hex4(&p, end, &r2)) return false;
                    if (r >= 0xD800 && r < 0xDC00 && r2 >= 0xDC00 && r2 < 0xE000) r = ((r - 0xD800) << 10 | (r2 - 0xDC00)) + 0x10000;
                    else r = 0xFFFD;
                }
                if (surrogate(r) || r == 0xFFFD) return false;
            }
            break;
        }
        default:
            return false;
        }
    }
}

static bool fp_skip(FastParser *fp) {
    fp_space(fp);
    if (fp->p >= fp->end) return false;
    u8 c = *fp->p;
    if (c == '"') return fp_skip_str(fp);
    if (c == '-' || (c >= '0' && c <= '9')) {
        const u8 *start = fp->p, *p = start, *end = fp->end;
        while (p < end) {
            u8 d = *p;
            if (!(d == '+' || d == '-' || d == '.' || d == 'e' || d == 'E' || (d >= '0' && d <= '9'))) break;
            p++;
        }
        if (!valid_number(start, p - start)) return false;
        fp->p = p;
        return true;
    }
    if (c == 't') {
        if (fp->end - fp->p >= 4 && memcmp(fp->p, "true", 4) == 0) { fp->p += 4; return true; }
        return false;
    }
    if (c == 'f') {
        if (fp->end - fp->p >= 5 && memcmp(fp->p, "false", 5) == 0) { fp->p += 5; return true; }
        return false;
    }
    if (c == 'n') {
        if (fp->end - fp->p >= 4 && memcmp(fp->p, "null", 4) == 0) { fp->p += 4; return true; }
        return false;
    }
    if (c == '[' || c == '{') {
        if (++fp->depth > FAST_DEPTH) return false;
        fp->p++;
        u8 close = c + 2;
        fp_space(fp);
        if (fp->p < fp->end && *fp->p == close) {
            fp->p++;
            fp->depth--;
            return true;
        }
        for (;;) {
            if (c == '{') {
                fp_space(fp);
                if (!fp_skip_str(fp)) return false;
                fp_space(fp);
                if (fp->p >= fp->end || *fp->p != ':') return false;
                fp->p++;
            }
            if (!fp_skip(fp)) return false;
            fp_space(fp);
            if (fp->p >= fp->end) return false;
            u8 sep = *fp->p++;
            if (sep == close) {
                fp->depth--;
                return true;
            }
            if (sep != ',') return false;
        }
    }
    return false;
}

static bool fp_parse_into(FastParser *fp, Desc *d, u64 *out);

static bool str_is_safe_ascii(const Str *s) {
    const u8 *p = s->p;
    for (i64 i = 0; i < s->len; i++) {
        u8 c = p[i];
        if (c < 0x20 || c >= 0x80 || c == '"' || c == '\\') return false;
    }
    return true;
}

static bool struct_keys_safe(Desc *d) {
    for (i64 i = 0; i < d->n; i++)
        if (!str_is_safe_ascii((Str *)d->args[1 + 2 * i])) return false;
    return true;
}

static __attribute__((noinline)) void list_grow_fast(List *l) {
    i64 cap = l->cap < 16 ? 16 : l->cap * 2;
    void *d = rt_alloc((u64)cap * (u64)l->esz, (int)l->kind);
    if (l->len > 0) memcpy(d, l->data, (size_t)l->len * (size_t)l->esz);
    if (l->cap) rt_free(l->data, (u64)l->cap * (u64)l->esz);
    l->data = d;
    l->cap = cap;
}

static inline void list_append_fast(List *l, u64 w) {
    if (__builtin_expect(l->len == l->cap, 0)) list_grow_fast(l);
    if (l->esz == 8) ((u64 *)l->data)[l->len++] = w;
    else ((u8 *)l->data)[l->len++] = (u8)w;
}

static inline List *jlist_from_small(const u64 *small, i64 sn, i64 esz, int kind) {
    List *l = rt_alloc(sizeof(List), SCAN);
    l->len = l->cap = sn, l->esz = esz, l->kind = kind;
    if (sn > 0) {
        void *data = rt_alloc((u64)sn * (u64)esz, kind);
        l->data = data;
        if (esz == 8) {
            for (i64 k = 0; k < sn; k++) ((u64 *)data)[k] = small[k];
        } else {
            for (i64 k = 0; k < sn; k++) ((u8 *)data)[k] = (u8)small[k];
        }
    }
    return l;
}

static __attribute__((noinline)) List *jlist_spill_small(const u64 *small, i64 esz, int kind, u64 v) {
    List *l = rt_alloc(sizeof(List), SCAN);
    l->len = 5, l->cap = 16, l->esz = esz, l->kind = kind;
    void *data = rt_alloc(16 * (u64)esz, kind);
    l->data = data;
    if (esz == 8) {
        u64 *a = (u64 *)data;
        a[0] = small[0], a[1] = small[1], a[2] = small[2], a[3] = small[3], a[4] = v;
    } else {
        u8 *a = (u8 *)data;
        a[0] = (u8)small[0], a[1] = (u8)small[1], a[2] = (u8)small[2], a[3] = (u8)small[3], a[4] = (u8)v;
    }
    return l;
}

static bool fp_parse_struct(FastParser *fp, Desc *d, bool all_scalar, bool has_checks, bool keys_safe, u64 *out) {
    fp_space(fp);
    if (fp->p >= fp->end || *fp->p != '{') return false;
    if (++fp->depth > FAST_DEPTH) return false;
    fp->p++;
    i64 fn = d->n;
    if (fn > 64) return false;
    u64 *x = rt_alloc(8 * (u64)(fn > 0 ? fn : 1), all_scalar ? ATOMIC : SCAN);
    u64 seen = 0;
    i64 hint = 0, max_def_idx = -1, d0_struct = fp->ndefs;
    fp_space(fp);
    if (fp->p < fp->end && *fp->p == '}') {
        fp->p++;
    } else {
        for (;;) {
            fp_space(fp);
            i64 idx = -1;
            if (keys_safe && hint < fn) {
                Str *hn = (Str *)d->args[1 + 2 * hint];
                i64 hlen = hn->len;
                const u8 *p = fp->p;
                if (fp->end - p >= hlen + 2 && p[0] == '"' && p[hlen + 1] == '"' && bytes_eq(p + 1, hn->p, hlen)) {
                    fp->p = p + hlen + 2;
                    idx = hint;
                }
            }
            if (idx < 0) {
                const u8 *kp;
                i64 klen;
                if (!fp_key(fp, &kp, &klen)) return false;
                for (i64 k = 0; k < fn; k++) {
                    Str *kn = (Str *)d->args[1 + 2 * k];
                    if (kn->len == klen && bytes_eq(kp, kn->p, klen)) {
                        idx = k;
                        break;
                    }
                }
            }
            fp_space(fp);
            if (fp->p >= fp->end || *fp->p != ':') return false;
            fp->p++;
            if (idx >= 0) {
                u64 bit = 1ULL << idx;
                if (__builtin_expect((seen & bit) != 0, 0)) return false; // duplicate key
                seen |= bit;
                hint = idx + 1;
                Desc *fd = d->args[2 + 2 * idx];
                u64 val;
                fp_space(fp);
                switch (fd->kind) {
                case K_INT: {
                    i64 iv;
                    if (!fp_int(fp, &iv)) return false;
                    val = (u64)iv;
                    break;
                }
                case K_STR: {
                    Str *sv;
                    if (!fp_str(fp, &sv)) return false;
                    val = (u64)sv;
                    break;
                }
                case K_FLOAT: {
                    f64 fv;
                    if (!fp_float(fp, &fv)) return false;
                    val = float_bits(fv);
                    break;
                }
                case K_BOOL:
                    if (!fp_bool(fp, &val)) return false;
                    break;
                default: {
                    i64 d0 = fp->ndefs;
                    if (!fp_parse_into(fp, fd, &val)) return false;
                    if (__builtin_expect(fp->ndefs != d0, 0)) {
                        if (idx < max_def_idx) return false;
                        max_def_idx = idx;
                    }
                    break;
                }
                }
                x[idx] = val;
            } else {
                if (!fp_skip(fp)) return false;
            }
            fp_space(fp);
            if (fp->p >= fp->end) return false;
            u8 sep = *fp->p++;
            if (sep == '}') break;
            if (sep != ',') return false;
        }
    }
    fp->depth--;
    if (__builtin_expect(has_checks && fp->ndefs != d0_struct, 0)) return false;
    u64 all_mask = fn == 64 ? ~0ULL : ((1ULL << fn) - 1);
    if (__builtin_expect(seen == all_mask, 1)) {
        if (__builtin_expect(has_checks, 0)) {
            for (i64 i = 0; i < fn; i++) {
                Check chk = struct_check(d, i);
                if (chk && chk(x[i])) return false;
            }
        }
    } else {
        for (i64 i = 0; i < fn; i++) {
            if (seen & (1ULL << i)) {
                Check chk = struct_check(d, i);
                if (chk && chk(x[i])) return false;
            } else {
                Default def = struct_default(d, i);
                if (!def) return false;
                if (__builtin_expect(i < max_def_idx, 0)) return false;
                fp_defer_default(fp, &x[i], d->args[2 + 2 * i], def);
            }
        }
    }
    *out = (u64)x;
    return true;
}

static bool fp_parse_list(FastParser *fp, Desc *d, u64 *out) {
    fp_space(fp);
    if (fp->p >= fp->end || *fp->p != '[') return false;
    if (++fp->depth > FAST_DEPTH) return false;
    fp->p++;
    Desc *e = d->args[0];
    i64 esz = e->kind == K_BOOL ? 1 : 8;
    int kind = scalar(e) ? ATOMIC : SCAN;
    fp_space(fp);
    if (fp->p < fp->end && *fp->p == ']') {
        fp->p++;
        fp->depth--;
        List *l = jlist_from_small(0, 0, esz, kind);
        *out = d->kind == K_SET ? (u64)setFrom(l, e, kind) : (u64)l;
        return true;
    }
    // Small stack buffer so short lists (like 1-4 items) allocate exact capacity with zero waste.
    u64 small[4];
    i64 sn = 0;
    List *l = 0;
    if (e->kind == K_STRUCT && e->n <= 64) {
        bool all_scalar = true, has_checks = false;
        for (i64 i = 0; i < e->n; i++) {
            all_scalar &= scalar(e->args[2 + 2 * i]);
            has_checks |= struct_check(e, i) != 0;
        }
        bool keys_safe = struct_keys_safe(e);
        for (;;) {
            u64 v;
            if (!fp_parse_struct(fp, e, all_scalar, has_checks, keys_safe, &v)) return false;
            if (l) list_append_fast(l, v);
            else if (sn < 4) small[sn++] = v;
            else l = jlist_spill_small(small, 8, SCAN, v);
            fp_space(fp);
            if (fp->p >= fp->end) return false;
            u8 sep = *fp->p++;
            if (sep == ']') break;
            if (sep != ',') return false;
        }
    } else if (e->kind == K_STR) {
        for (;;) {
            fp_space(fp);
            Str *sv;
            if (!fp_str(fp, &sv)) return false;
            u64 v = (u64)sv;
            if (__builtin_expect(!l, 1)) {
                if (sn < 4) small[sn++] = v;
                else l = jlist_spill_small(small, 8, SCAN, v);
            } else {
                list_append_fast(l, v);
            }
            fp_space(fp);
            if (fp->p >= fp->end) return false;
            u8 sep = *fp->p++;
            if (sep == ']') break;
            if (sep != ',') return false;
        }
    } else if (e->kind == K_INT) {
        for (;;) {
            fp_space(fp);
            i64 iv;
            if (!fp_int(fp, &iv)) return false;
            u64 v = (u64)iv;
            if (l) list_append_fast(l, v);
            else if (sn < 4) small[sn++] = v;
            else l = jlist_spill_small(small, 8, ATOMIC, v);
            fp_space(fp);
            if (fp->p >= fp->end) return false;
            u8 sep = *fp->p++;
            if (sep == ']') break;
            if (sep != ',') return false;
        }
    } else {
        for (;;) {
            u64 v;
            if (!fp_parse_into(fp, e, &v)) return false;
            if (l) list_append_fast(l, v);
            else if (sn < 4) small[sn++] = v;
            else l = jlist_spill_small(small, esz, kind, v);
            fp_space(fp);
            if (fp->p >= fp->end) return false;
            u8 sep = *fp->p++;
            if (sep == ']') break;
            if (sep != ',') return false;
        }
    }
    fp->depth--;
    if (__builtin_expect(!l, 1)) l = jlist_from_small(small, sn, esz, kind);
    *out = d->kind == K_SET ? (u64)setFrom(l, e, kind) : (u64)l;
    return true;
}

static bool fp_parse_into(FastParser *fp, Desc *d, u64 *out) {
    fp_space(fp);
    if (fp->p >= fp->end) return false;
    switch (d->kind) {
    case K_INT: {
        i64 v;
        if (!fp_int(fp, &v)) return false;
        *out = (u64)v;
        return true;
    }
    case K_BIG: {
        const u8 *start = fp->p, *p = start, *end = fp->end;
        if (*p == '-') {
            p++;
            if (p >= end) return false;
        }
        if (*p < '0' || *p > '9') return false;
        if (*p == '0') {
            p++;
            if (p < end && *p >= '0' && *p <= '9') return false;
        } else {
            while (p < end && *p >= '0' && *p <= '9') p++;
        }
        if (p < end && (*p == '.' || *p == 'e' || *p == 'E' || *p == '+' || *p == '-')) return false;
        fp->p = p;
        *out = (u64)bigLit(jstr_new(start, p - start));
        return true;
    }
    case K_FLOAT: {
        f64 f;
        if (!fp_float(fp, &f)) return false;
        *out = float_bits(f);
        return true;
    }
    case K_BOOL:
        return fp_bool(fp, out);
    case K_STR: {
        Str *s;
        if (!fp_str(fp, &s)) return false;
        *out = (u64)s;
        return true;
    }
    case K_LIST:
    case K_SET:
        return fp_parse_list(fp, d, out);
    case K_OPT: {
        const u8 *p = fp->p, *end = fp->end;
        if (end - p >= 4 && p[0] == 'n' && p[1] == 'u' && p[2] == 'l' && p[3] == 'l') {
            fp->p = p + 4;
            *out = 0;
            return true;
        }
        u64 v;
        if (!fp_parse_into(fp, d->args[0], &v)) return false;
        *out = boxed(d->args[0]) ? (u64)rt_box(v) : v;
        return true;
    }
    case K_MAP: {
        if (*fp->p != '{') return false;
        if (++fp->depth > FAST_DEPTH) return false;
        fp->p++;
        Desc *kd = d->args[0], *vd = d->args[1];
        void *m = map_new(kd, scalar(kd) ? ATOMIC : SCAN, scalar(vd) ? ATOMIC : SCAN);
        i64 d0_map = fp->ndefs;
        fp_space(fp);
        if (fp->p < fp->end && *fp->p == '}') {
            fp->p++;
            fp->depth--;
            *out = (u64)m;
            return true;
        }
        for (;;) {
            fp_space(fp);
            u64 k;
            if (kd->kind == K_INT) {
                const u8 *kp;
                i64 klen, iv;
                if (!fp_key(fp, &kp, &klen)) return false;
                if (!atoi_bytes(kp, klen, &iv)) return false;
                k = (u64)iv;
            } else {
                Str *ks;
                if (!fp_str(fp, &ks)) return false;
                k = (u64)ks;
            }
            fp_space(fp);
            if (fp->p >= fp->end || *fp->p != ':') return false;
            fp->p++;
            u64 val;
            if (!fp_parse_into(fp, vd, &val)) return false;
            if (__builtin_expect(fp->ndefs != d0_map && map_has(m, k), 0)) return false;
            map_set(m, k, val);
            fp_space(fp);
            if (fp->p >= fp->end) return false;
            u8 sep = *fp->p++;
            if (sep == '}') break;
            if (sep != ',') return false;
        }
        fp->depth--;
        *out = (u64)m;
        return true;
    }
    case K_TUPLE: {
        if (*fp->p != '[') return false;
        if (++fp->depth > FAST_DEPTH) return false;
        fp->p++;
        bool all = true;
        for (i64 i = 0; i < d->n; i++) all &= scalar(d->args[i]);
        u64 *t = rt_alloc(8 * (u64)d->n, all ? ATOMIC : SCAN);
        for (i64 i = 0; i < d->n; i++) {
            if (i > 0) {
                fp_space(fp);
                if (fp->p >= fp->end || *fp->p != ',') return false;
                fp->p++;
            }
            if (!fp_parse_into(fp, d->args[i], &t[i])) return false;
        }
        fp_space(fp);
        if (fp->p >= fp->end || *fp->p != ']') return false;
        fp->p++;
        fp->depth--;
        *out = (u64)t;
        return true;
    }
    case K_STRUCT: {
        bool all_scalar = true, has_checks = false;
        for (i64 i = 0; i < d->n; i++) {
            all_scalar &= scalar(d->args[2 + 2 * i]);
            has_checks |= struct_check(d, i) != 0;
        }
        return fp_parse_struct(fp, d, all_scalar, has_checks, false, out);
    }
    case K_ENUM: {
        u8 c = *fp->p;
        if (enum_builtin(d)) { // Json: JNull, JBool, JInt, JFloat, JStr, JList, JMap
            if (c == 'n') {
                if (fp->end - fp->p >= 4 && memcmp(fp->p, "null", 4) == 0) {
                    fp->p += 4;
                    *out = variant_single((Variant *)d->args[1 + 0]);
                    return true;
                }
                return false;
            }
            if (c == 't' || c == 'f') {
                u64 bv;
                if (!fp_bool(fp, &bv)) return false;
                u64 *x = rt_alloc(16, SCAN);
                x[0] = 1, x[1] = bv;
                *out = (u64)x;
                return true;
            }
            if (c == '"') {
                Str *sv;
                if (!fp_str(fp, &sv)) return false;
                u64 *x = rt_alloc(16, SCAN);
                x[0] = 4, x[1] = (u64)sv;
                *out = (u64)x;
                return true;
            }
            if (c == '[') {
                Variant *v = (Variant *)d->args[1 + 5];
                u64 lv;
                if (!fp_parse_list(fp, v->args[0], &lv)) return false;
                u64 *x = rt_alloc(16, SCAN);
                x[0] = 5, x[1] = lv;
                *out = (u64)x;
                return true;
            }
            if (c == '{') {
                Variant *v = (Variant *)d->args[1 + 6];
                u64 mv;
                if (!fp_parse_into(fp, v->args[0], &mv)) return false;
                u64 *x = rt_alloc(16, SCAN);
                x[0] = 6, x[1] = mv;
                *out = (u64)x;
                return true;
            }
            if (c == '-' || (c >= '0' && c <= '9')) {
                const u8 *start = fp->p;
                i64 iv;
                if (fp_int(fp, &iv)) {
                    u64 *x = rt_alloc(16, SCAN);
                    x[0] = 2, x[1] = (u64)iv;
                    *out = (u64)x;
                    return true;
                }
                // Only try JFloat if the token actually contains '.', 'e', or 'E'.
                const u8 *q = start;
                bool isf = false;
                while (q < fp->end) {
                    u8 ch = *q;
                    if (!(ch == '+' || ch == '-' || ch == '.' || ch == 'e' || ch == 'E' || (ch >= '0' && ch <= '9'))) break;
                    if (ch == '.' || ch == 'e' || ch == 'E') isf = true;
                    q++;
                }
                if (!isf) return false;
                fp->p = start;
                f64 fv;
                if (!fp_float(fp, &fv)) return false;
                u64 *x = rt_alloc(16, SCAN);
                x[0] = 3, x[1] = float_bits(fv);
                *out = (u64)x;
                return true;
            }
            return false;
        }
        // User-defined enum: "Name" or {"Name": payload}
        if (c == '"') {
            const u8 *kp;
            i64 klen;
            if (!fp_key(fp, &kp, &klen)) return false;
            for (i64 k = 0; k < d->n; k++) {
                Variant *v = (Variant *)d->args[1 + k];
                if (v->name->len == klen && bytes_eq(kp, v->name->p, klen)) {
                    if (v->n != 0) return false;
                    *out = variant_single(v);
                    return true;
                }
            }
            return false;
        }
        if (c == '{') {
            if (++fp->depth > FAST_DEPTH) return false;
            fp->p++;
            fp_space(fp);
            const u8 *kp;
            i64 klen;
            if (!fp_key(fp, &kp, &klen)) return false;
            fp_space(fp);
            if (fp->p >= fp->end || *fp->p != ':') return false;
            fp->p++;
            for (i64 k = 0; k < d->n; k++) {
                Variant *v = (Variant *)d->args[1 + k];
                if (v->name->len != klen || !bytes_eq(kp, v->name->p, klen)) continue;
                if (v->n == 0) {
                    if (!fp_skip(fp)) return false;
                    fp_space(fp);
                    if (fp->p >= fp->end || *fp->p != '}') return false;
                    fp->p++;
                    fp->depth--;
                    *out = variant_single(v);
                    return true;
                }
                if (v->n > 64) return false;
                bool named = variant_field(v, 0)->len > 0;
                u64 *x = rt_alloc(8 * (u64)(1 + v->n), SCAN);
                x[0] = (u64)k;
                if (named) {
                    fp_space(fp);
                    if (fp->p >= fp->end || *fp->p != '{') return false;
                    if (++fp->depth > FAST_DEPTH) return false;
                    fp->p++;
                    u64 seen = 0;
                    i64 hint = 0, max_def_idx = -1;
                    fp_space(fp);
                    if (fp->p < fp->end && *fp->p == '}') {
                        fp->p++;
                    } else {
                        for (;;) {
                            fp_space(fp);
                            const u8 *fkp;
                            i64 fklen;
                            if (!fp_key(fp, &fkp, &fklen)) return false;
                            fp_space(fp);
                            if (fp->p >= fp->end || *fp->p != ':') return false;
                            fp->p++;
                            i64 idx = -1;
                            if (hint < v->n) {
                                Str *hn = variant_field(v, hint);
                                if (hn->len == fklen && bytes_eq(fkp, hn->p, fklen)) idx = hint;
                            }
                            if (idx < 0) {
                                for (i64 i = 0; i < v->n; i++) {
                                    Str *fn = variant_field(v, i);
                                    if (fn->len == fklen && bytes_eq(fkp, fn->p, fklen)) {
                                        idx = i;
                                        break;
                                    }
                                }
                            }
                            if (idx >= 0) {
                                u64 bit = 1ULL << idx;
                                if (seen & bit) return false;
                                seen |= bit;
                                hint = idx + 1;
                                i64 d0 = fp->ndefs;
                                if (!fp_parse_into(fp, v->args[idx], &x[1 + idx])) return false;
                                if (__builtin_expect(fp->ndefs != d0, 0)) {
                                    if (idx < max_def_idx) return false;
                                    max_def_idx = idx;
                                }
                            } else {
                                if (!fp_skip(fp)) return false;
                            }
                            fp_space(fp);
                            if (fp->p >= fp->end) return false;
                            u8 sep = *fp->p++;
                            if (sep == '}') break;
                            if (sep != ',') return false;
                        }
                    }
                    fp->depth--;
                    u64 all_mask = v->n == 64 ? ~0ULL : ((1ULL << v->n) - 1);
                    if (seen != all_mask) return false;
                } else {
                    fp_space(fp);
                    if (fp->p >= fp->end || *fp->p != '[') return false;
                    if (++fp->depth > FAST_DEPTH) return false;
                    fp->p++;
                    for (i64 i = 0; i < v->n; i++) {
                        if (i > 0) {
                            fp_space(fp);
                            if (fp->p >= fp->end || *fp->p != ',') return false;
                            fp->p++;
                        }
                        if (!fp_parse_into(fp, v->args[i], &x[1 + i])) return false;
                    }
                    fp_space(fp);
                    if (fp->p >= fp->end || *fp->p != ']') return false;
                    fp->p++;
                    fp->depth--;
                }
                fp_space(fp);
                if (fp->p >= fp->end || *fp->p != '}') return false;
                fp->p++;
                fp->depth--;
                *out = (u64)x;
                return true;
            }
            return false;
        }
        return false;
    }
    }
    return false;
}

// The float in a text without white space around it, as ParseFloat of Go reads it (inf counts), but no _ x X p P
static bool rt_float_text(Str *s, f64 *f) {
    Str *t = str_strip(s);
    if (rt_parse_float(t->p, t->len, f) == 2) return false;
    for (i64 i = 0; i < t->len; i++)
        if (t->p[i] == '_' || t->p[i] == 'x' || t->p[i] == 'X' || t->p[i] == 'p' || t->p[i] == 'P') return false;
    return true;
}

// --- the body of a request ---

// json_request: the JSON body as a tree, an object without fields for no body (body 0), or the
// fields of a form: keys in order, values a list of the values of each.
void *json_request(Str *body, bool form, List *keys, List *values) {
    JNode *root = rt_alloc(sizeof(JNode), SCAN);
    root->kind = '{', root->request = true, root->at = S("");
    if (form) {
        for (i64 i = 0; i < keys->len; i++) {
            Str *k = ((Str **)keys->data)[i];
            List *vs = ((List **)values->data)[i];
            if (vs->len == 0) continue;
            JNode *n = rt_alloc(sizeof(JNode), SCAN);
            n->parent = root, n->request = true, n->at = rt_cat(S("."), k);
            if (vs->len == 1) {
                n->kind = '"', n->text = ((Str **)vs->data)[0], n->form = true;
            } else {
                n->kind = '[';
                for (i64 j = 0; j < vs->len; j++) {
                    JNode *c = rt_alloc(sizeof(JNode), SCAN);
                    c->kind = '"', c->text = ((Str **)vs->data)[j], c->form = c->request = true, c->parent = n, c->at = rt_sprintf("[%d]", j);
                    push(n, c, 0);
                }
            }
            push(root, n, k);
        }
        return root;
    }
    if (!body) return root;
    Parser p = {body->p, body->len, 0, 0};
    pfill(&p, root);
    space(&p);
    if (p.i < p.n) pfail(&p, "unexpected text after the value", 0);
    return root;
}

void *json_object(JNode *n) {
    want(n, '{', "an object");
    return n;
}

void *json_field(JNode *n, Str *name) { return field(n, name); }
_Noreturn void json_missing(JNode *n, Str *name) { missing(n, name); }
_Noreturn void json_broken(JNode *n, Str *m) { broken(n, m); }
u64 json_conv(JNode *n, Desc *d) { return conv(n, d); }

// parse_json(text) as the type d describes: the value as a word.
static LONG_JOB u64 json_parse_job(Str *text, Desc *d) {
    FastParser fp;
    fp.p = text->p;
    fp.end = text->p + text->len;
    fp.depth = 0;
    fp.defs = fp.defs_inline;
    fp.ndefs = 0;
    fp.capdefs = 8;
    u64 res = 0;
    if (__builtin_expect(fp_parse_into(&fp, d, &res), 1)) {
        fp_space(&fp);
        if (__builtin_expect(fp.p == fp.end, 1)) {
            for (i64 i = 0; i < fp.ndefs; i++) {
                DefItem *it = &fp.defs[i];
                *it->slot = value_copy(it->d, it->fn());
            }
            return res;
        }
    }
    Parser p = {text->p, text->len, 0, 0};
    JNode *n = pvalue(&p, 0, S(""));
    space(&p);
    if (p.i < p.n) pfail(&p, "unexpected text after the value", 0);
    return conv(n, d);
}

u64 json_parse(Str *text, Desc *d) {
    rt_long_job(text->len);
    return json_parse_job(text, d);
}

// --- writing ---

typedef struct {
    Buf b;
    i64 indent, level;
    bool empty;
    bool stored; // for the data file, which keeps text only
} Writer;

_Noreturn void failStatus(i64 status, Str *msg);

static __attribute__((noinline)) void jbuf_grow(Buf *b, i64 extra) {
    i64 need = b->n + extra;
    i64 cap = b->cap ? b->cap * 2 : 256;
    while (cap < need) cap *= 2;
    u8 *q = rt_alloc((u64)cap, ATOMIC);
    if (b->n > 0) memcpy(q, b->p, (size_t)b->n);
    if (b->cap) rt_free(b->p, (u64)b->cap);
    b->p = q;
    b->cap = cap;
}

static inline u8 *jbuf_reserve(Buf *b, i64 extra) {
    if (__builtin_expect(LONE(b->cap) - b->n < extra, 0)) jbuf_grow(b, extra);
    return b->p + b->n;
}

static inline void jbuf_byte(Buf *b, u8 c) {
    u8 *dst = jbuf_reserve(b, 1);
    *dst = c;
    b->n++;
}

static inline void jbuf_2(Buf *b, u8 a, u8 c) {
    u8 *dst = jbuf_reserve(b, 2);
    dst[0] = a;
    dst[1] = c;
    b->n += 2;
}

static inline void jbuf_bytes(Buf *b, const u8 *p, i64 n) {
    if (n <= 0) return;
    u8 *dst = jbuf_reserve(b, n);
    copy_small(dst, p, n);
    b->n += n;
}

static inline void jbuf_int(Buf *b, i64 v) {
    u8 *dst = jbuf_reserve(b, 24);
    u8 *p = dst;
    u64 u = (u64)v;
    if (v < 0) {
        *p++ = '-';
        u = 0 - u;
    }
    if (u < 10) {
        *p++ = (u8)('0' + u);
        b->n = p - b->p;
        return;
    }
    if (u < 100) {
        p[0] = (u8)digits2[u * 2];
        p[1] = (u8)digits2[u * 2 + 1];
        b->n = (p + 2) - b->p;
        return;
    }
    u8 tmp[24];
    u8 *e = tmp + 24, *q = e;
    while (u >= 100) {
        u64 quo = u / 100;
        u64 rem = (u - quo * 100) * 2;
        u = quo;
        *--q = (u8)digits2[rem + 1];
        *--q = (u8)digits2[rem];
    }
    if (u >= 10) {
        *--q = (u8)digits2[u * 2 + 1];
        *--q = (u8)digits2[u * 2];
    } else {
        *--q = (u8)('0' + u);
    }
    i64 len = e - q;
    copy_small(p, q, len);
    b->n = (p + len) - b->p;
}

static inline void jbuf_bool(Buf *b, u64 v) {
    u8 *dst = jbuf_reserve(b, 5);
    if (v) {
        __builtin_memcpy(dst, "true", 4);
        b->n += 4;
    } else {
        __builtin_memcpy(dst, "false", 5);
        b->n += 5;
    }
}

static inline void jbuf_null(Buf *b) {
    u8 *dst = jbuf_reserve(b, 4);
    __builtin_memcpy(dst, "null", 4);
    b->n += 4;
}

// Fast shortest-decimal float formatting for [1e-4, 1e16) and +-0.0, using the exact same
// unrounded-scaling algorithm and constants as float.c's shortFloat / showFloat. Numbers with at most four digits behind the
// point have a shorter way, with the same text.
static inline i64 j_bitlen64(u64 x) { return x ? 64 - __builtin_clzll(x) : 0; }
static inline i64 j_log10Pow2(i64 x) { return (x * 78913) >> 18; }
static inline i64 j_log2Pow10(i64 x) { return (x * 108853) >> 15; }
static inline i64 j_skewed(i64 e) { return (e * 631305 - 261663) >> 21; }

static inline u64 j_uscale(u64 x, u64 chi, u64 clo, i64 cs) {
    u128 t = (u128)x * chi;
    u64 hi = (u64)(t >> 64), mid = (u64)t;
    int s = (int)(cs & 63);
    if ((hi >> s) << s != hi) return (hi >> s) | 1;
    u64 mid2 = clo ? (u64)(((u128)x * clo) >> 64) : 0;
    hi -= mid < mid2;
    return (hi >> s) | (mid - mid2 > 1);
}

static inline u64 j_uscale0(u64 x, u64 chi, int s) {
    u128 t = (u128)x * chi;
    u64 hi = (u64)(t >> 64), mid = (u64)t;
    if ((hi >> s) << s != hi) return (hi >> s) | 1;
    return (hi >> s) | (mid > 1);
}

static inline void jbuf_float(Buf *b, f64 f) {
    u64 bits = float_bits(f);
    if (__builtin_expect((bits & 0x7ff0000000000000ULL) == 0x7ff0000000000000ULL, 0)) {
        failf("JSON has no %s", showFloat(f));
    }
    bool neg = (bits >> 63) != 0;
    u64 abs_bits = bits & ~((u64)1 << 63);
    if (abs_bits == 0) {
        u8 *dst = jbuf_reserve(b, 4);
        if (neg) {
            __builtin_memcpy(dst, "-0.0", 4);
            b->n += 4;
        } else {
            dst[0] = '0', dst[1] = '.', dst[2] = '0';
            b->n += 3;
        }
        return;
    }
    f64 a = bits_float(abs_bits);
    if (__builtin_expect(a >= 1e-4 && a < 1e16, 1)) {
        // Fast path for exact integer floats with |f| < 2^53 (ULP <= 1, so shortest decimal is exact integer + ".0").
        if (a < 9007199254740992.0) {
            i64 iv = (i64)f;
            if ((f64)iv == f) {
                jbuf_int(b, iv);
                jbuf_2(b, '.', '0');
                return;
            }
        }
        // At most four digits behind the point, as in money. n has at most 15 digits, and no two such decimals give the same
        // double: if n / 10000 gives this one, it is also its shortest text.
        if (a < 1e11) {
            i64 n = (i64)(a * 10000 + 0.5);
            if ((f64)n / 10000 == a) {
                i64 hi = n % 10000 / 100, lo = n % 100;
                if (neg) jbuf_byte(b, '-');
                jbuf_int(b, n / 10000);
                u8 *dst = jbuf_reserve(b, 5);
                dst[0] = '.';
                __builtin_memcpy(dst + 1, digits2 + 2 * hi, 2), __builtin_memcpy(dst + 3, digits2 + 2 * lo, 2);
                b->n += lo ? 4 + (lo % 10 != 0) : 2 + (hi % 10 != 0);
                return;
            }
        }
        i64 exp = (i64)((abs_bits >> 52) & 0x7ff) - 1023;
        u64 mant = (abs_bits & (((u64)1 << 52) - 1)) | ((u64)1 << 52);
        u64 m = mant << 11;
        i64 e = exp - 63;
        const i64 z = 11;
        u64 lo_m, hi_m;
        i64 p;
        if (m == (u64)1 << 63) {
            p = -j_skewed(e + z);
            lo_m = m - ((u64)1 << (z - 2));
            hi_m = m + ((u64)1 << (z - 1));
        } else {
            p = -j_log10Pow2(e + z);
            lo_m = m - ((u64)1 << (z - 1));
            hi_m = m + ((u64)1 << (z - 1));
        }
        if (__builtin_expect(p >= POW10_SHORT_MIN && p <= POW10_SHORT_MAX, 1)) {
            u64 chi = pow10_short[p - POW10_SHORT_MIN][0];
            u64 clo = pow10_short[p - POW10_SHORT_MIN][1];
            i64 cs = -(e + j_log2Pow10(p) + 3);
            u64 odd = (m >> z) & 1;
            u64 dmin, dmax, d;
            i64 pout;
            if (__builtin_expect(clo == 0, 1)) {
                int s = (int)(cs & 63);
                dmin = (j_uscale0(lo_m, chi, s) + odd + 3) >> 2;
                dmax = (j_uscale0(hi_m, chi, s) - odd) >> 2;
                if ((d = dmax / 10) * 10 >= dmin) {
                    pout = -(p - 1);
                } else {
                    if ((d = dmin) < dmax) {
                        u64 u = j_uscale0(m, chi, s);
                        d = (u + 1 + ((u >> 2) & 1)) >> 2;
                    }
                    pout = -p;
                }
            } else {
                dmin = (j_uscale(lo_m, chi, clo, cs) + odd + 3) >> 2;
                dmax = (j_uscale(hi_m, chi, clo, cs) - odd) >> 2;
                if ((d = dmax / 10) * 10 >= dmin) {
                    pout = -(p - 1);
                } else {
                    if ((d = dmin) < dmax) {
                        u64 u = j_uscale(m, chi, clo, cs);
                        d = (u + 1 + ((u >> 2) & 1)) >> 2;
                    }
                    pout = -p;
                }
            }
            i64 nd = j_log10Pow2(j_bitlen64(d));
            nd += (d >= u64_pow10[nd]);
            u8 digs[20];
            i64 idx = nd;
            u64 v = d;
            while (v >= 100) {
                u64 quo = v / 100;
                u64 rem = (v - quo * 100) * 2;
                v = quo;
                digs[--idx] = (u8)digits2[rem + 1];
                digs[--idx] = (u8)digits2[rem];
            }
            if (v >= 10) {
                digs[--idx] = (u8)digits2[v * 2 + 1];
                digs[--idx] = (u8)digits2[v * 2];
            } else {
                digs[--idx] = (u8)('0' + v);
            }
            i64 dp = nd + pout;
            while (nd > 0 && digs[nd - 1] == '0') nd--;
            u8 *dst = jbuf_reserve(b, 32);
            u8 *q = dst;
            if (neg) *q++ = '-';
            if (dp > 0) {
                if (dp < nd) {
                    copy_small(q, digs, dp);
                    q += dp;
                    *q++ = '.';
                    copy_small(q, digs + dp, nd - dp);
                    q += nd - dp;
                } else {
                    copy_small(q, digs, nd);
                    q += nd;
                    for (i64 k = nd; k < dp; k++) *q++ = '0';
                    *q++ = '.';
                    *q++ = '0';
                }
            } else {
                *q++ = '0';
                *q++ = '.';
                for (i64 k = 0; k < -dp; k++) *q++ = '0';
                copy_small(q, digs, nd);
                q += nd;
            }
            b->n = q - b->p;
            return;
        }
    }
    Str *sf = showFloat(f);
    jbuf_bytes(b, sf->p, sf->len);
}

// Whether the text is UTF-8.
static __attribute__((noinline)) bool utf8_all(const u8 *p, i64 n) {
    v16 before = v_all(0), bad = before, f;
    i64 i = 0;
    for (; i + 16 <= n; i += 16) {
        v16 v = v_load(p + i);
        bad = v_or(bad, utf8_wrong(v, before, &f));
        before = v;
    }
    u8 rest[16] = {0}; // the zeros show an unfinished character
    copy_small(rest, p + i, n & 15);
    return !v_any(v_or(bad, utf8_wrong(v_load(rest), before, &f)));
}

// Writes the character at i, which needs a look, and gives the place behind it. What lies between *start and it is written before, unless
// it is copied as it is as well: then *start stays.
static inline __attribute__((always_inline)) i64 jbuf_look(Buf *b, const u8 *sp, i64 slen, i64 i, i64 *start, bool stored) {
    static const char hx[] = "0123456789abcdef";
    u8 c = sp[i];
    if (c < 0x80) {
        jbuf_bytes(b, sp + *start, i - *start);
        u8 *dst = jbuf_reserve(b, 6);
        dst[0] = '\\';
        switch (c) {
        case '\\': case '"': dst[1] = c; b->n += 2; break;
        case '\b': dst[1] = 'b'; b->n += 2; break;
        case '\f': dst[1] = 'f'; b->n += 2; break;
        case '\n': dst[1] = 'n'; b->n += 2; break;
        case '\r': dst[1] = 'r'; b->n += 2; break;
        case '\t': dst[1] = 't'; b->n += 2; break;
        default:
            dst[1] = 'u', dst[2] = '0', dst[3] = '0', dst[4] = (u8)hx[c >> 4], dst[5] = (u8)hx[c & 15];
            b->n += 6;
            break;
        }
        return *start = i + 1;
    }
    i64 k = rune_width(sp + i, slen - i);
    if (k == 1) { // not UTF-8: Go 1.27 writes U+FFFD in its place
        if (stored) failStatus(400, S("a table keeps only text, and this str is not UTF-8: save bytes with `write_file`"));
        jbuf_bytes(b, sp + *start, i - *start);
        u8 *dst = jbuf_reserve(b, 3);
        dst[0] = 0xEF, dst[1] = 0xBF, dst[2] = 0xBD;
        b->n += 3;
        return *start = i + 1;
    }
    if (k == 3 && c == 0xE2 && sp[i + 1] == 0x80 && (sp[i + 2] == 0xA8 || sp[i + 2] == 0xA9)) { // U+2028, U+2029
        jbuf_bytes(b, sp + *start, i - *start);
        jbuf_bytes(b, (const u8 *)(sp[i + 2] == 0xA8 ? "\\u2028" : "\\u2029"), 6);
        return *start = i + 3;
    }
    return i + k;
}

// encoding/json's string, with SetEscapeHTML(false), from the first character that is not copied as it is; those before `start` are written.
static __attribute__((noinline)) void jbuf_str_short(Buf *b, const u8 *sp, i64 slen, i64 start, i64 i, bool stored) {
    while (i < slen) {
        u8 c = sp[i];
        if (c < 0x80 && c >= 0x20 && c != '"' && c != '\\') {
            i++;
            continue;
        }
        do i = jbuf_look(b, sp, slen, i, &start, stored);
        while (i < slen && sp[i] >= 0x80);
    }
    jbuf_bytes(b, sp + start, slen - start);
    jbuf_byte(b, '"');
}

// The same for what is long enough: 16 bytes at a time are passed that need no look.
static __attribute__((noinline)) void jbuf_str_long(Buf *b, const u8 *sp, i64 slen, i64 i, bool stored) {
    i64 start = i;
    bool asked = false, wide = false; // wide: the rest is UTF-8, so beyond ASCII only U+2028 and U+2029 need a look
    while (slen - i >= 32) {
        v16 x = v_load(sp + i), look = v_or(v_ge(v_all(0x1F), x), v_or(v_eq(x, v_all('"')), v_eq(x, v_all('\\'))));
        v16 far = v_ge(x, v_all(0x80));
        if (wide) { // E2 80 A8 or A9
            far = v_and(v_eq(x, v_all(0xE2)), v_eq(v_load(sp + i + 1), v_all(0x80)));
            far = v_and(far, v_eq(v_and(v_load(sp + i + 2), v_all(0xFE)), v_all(0xA8)));
        }
        u64 m = v_mask(v_or(look, far));
        if (!m) {
            i += 16;
            continue;
        }
        i64 block = i;
        for (m &= V_ONES; m; m &= m - 1) { // each place of this block
            i64 at = block + v_at(m);
            if (at < i) continue; // in the character before
            if (sp[at] >= 0x80 && !asked) {
                asked = true, wide = utf8_all(sp + at, slen - at);
                if (wide) { // look at the block again, from here
                    block = (i = at) - 16;
                    break;
                }
            }
            i = at;
            do i = jbuf_look(b, sp, slen, i, &start, stored);
            while (!wide && i < slen && sp[i] >= 0x80);
        }
        if (i < block + 16) i = block + 16;
    }
    while (wide && i < slen && (sp[i] & 0xC0) == 0x80) i++; // to the end of the character
    jbuf_str_short(b, sp, slen, start, i, stored);
}

static inline void jbuf_str_rest(Buf *b, const u8 *sp, i64 slen, i64 i, bool stored) {
    if (slen - i < 32) jbuf_str_short(b, sp, slen, i, i, stored);
    else jbuf_str_long(b, sp, slen, i, stored);
}

// Copies the text to dst up to the first character that JSON writes in another way, or that is not ASCII; gives its place, or n.
static inline i64 copy_plain(u8 *dst, const u8 *p, i64 n) {
    i64 i = 0;
    u64 w, stop;
    for (; i + 8 <= n; i += 8) {
        __builtin_memcpy(&w, p + i, 8), __builtin_memcpy(dst + i, &w, 8);
        if (__builtin_expect((stop = swar_ascii_stop(w)) != 0, 0)) return i + (__builtin_ctzll(stop) >> 3); // its lowest bit is right
    }
    if (i == n) return n;
    if (n >= 8) { // the last eight, some of them once more
        __builtin_memcpy(&w, p + n - 8, 8), __builtin_memcpy(dst + n - 8, &w, 8);
        stop = swar_ascii_stop(w);
        return __builtin_expect(stop != 0, 0) ? n - 8 + (__builtin_ctzll(stop) >> 3) : n;
    }
    if (n >= 4) {
        u32 first, last;
        __builtin_memcpy(&first, p, 4), __builtin_memcpy(&last, p + n - 4, 4);
        __builtin_memcpy(dst, &first, 4), __builtin_memcpy(dst + n - 4, &last, 4);
        stop = swar_ascii_stop(first | (u64)last << 32);
        if (__builtin_expect(stop == 0, 1)) return n;
        i = __builtin_ctzll(stop) >> 3;
        return i < 4 ? i : n - 8 + i;
    }
    for (; i < n && p[i] >= 0x20 && p[i] < 0x80 && p[i] != '"' && p[i] != '\\'; i++) dst[i] = p[i];
    return i;
}

static inline void jbuf_str(Buf *b, Str *s, bool stored) {
    const u8 *sp = s->p;
    i64 slen = s->len;
    u8 *dst = jbuf_reserve(b, slen + 2);
    *dst++ = '"';
    i64 i = copy_plain(dst, sp, slen);
    if (__builtin_expect(i < slen, 0)) {
        b->n += 1 + i;
        jbuf_str_rest(b, sp, slen, i, stored);
        return;
    }
    dst[slen] = '"';
    b->n += slen + 2;
}

// Writes optional ", " + quoted key + ": " with a single buffer check on the common ASCII path.
static inline void jbuf_key_flat(Buf *b, Str *k, bool comma, bool stored) {
    const u8 *sp = k->p;
    i64 slen = k->len;
    u8 *dst = jbuf_reserve(b, slen + 6);
    u8 *q = dst;
    if (comma) {
        *q++ = ',';
        *q++ = ' ';
    }
    *q++ = '"';
    i64 i = copy_plain(q, sp, slen);
    if (__builtin_expect(i < slen, 0)) {
        b->n = (q + i) - b->p;
        jbuf_str_rest(b, sp, slen, i, stored);
        jbuf_2(b, ':', ' ');
        return;
    }
    q += slen;
    q[0] = '"';
    q[1] = ':';
    q[2] = ' ';
    b->n = (q + 3) - b->p;
}

// Writes optional ", " + pre-verified safe-ASCII key + ": " directly without re-scanning.
static inline void jbuf_key_safe_flat(Buf *b, Str *k, bool comma) {
    i64 slen = k->len;
    u8 *q = jbuf_reserve(b, slen + 6);
    if (comma) {
        *q++ = ',';
        *q++ = ' ';
    }
    *q++ = '"';
    copy_small(q, k->p, slen);
    q += slen;
    q[0] = '"';
    q[1] = ':';
    q[2] = ' ';
    b->n = (q + 3) - b->p;
}

static void wvalue_flat(Buf *b, Desc *d, u64 v, i64 level, bool stored);

static void wstruct_flat(Buf *b, Desc *d, u64 *vals, i64 level, bool stored, bool keys_safe) {
    if (stored && level + 1 >= DEPTH - 1) failf("a value nested more than %d deep cannot be stored", (i64)DEPTH - 10);
    jbuf_byte(b, '{');
    i64 fn = d->n;
    i64 next_level = level + 1;
    for (i64 i = 0; i < fn; i++) {
        Str *kn = (Str *)d->args[1 + 2 * i];
        if (keys_safe) jbuf_key_safe_flat(b, kn, i > 0);
        else jbuf_key_flat(b, kn, i > 0, stored);
        Desc *fd = d->args[2 + 2 * i];
        u64 fv = vals[i];
        switch (fd->kind) {
        case K_INT:   jbuf_int(b, (i64)fv); break;
        case K_STR:   jbuf_str(b, (Str *)fv, stored); break;
        case K_FLOAT: jbuf_float(b, bits_float(fv)); break;
        case K_BOOL:  jbuf_bool(b, fv); break;
        default:      wvalue_flat(b, fd, fv, next_level, stored); break;
        }
    }
    jbuf_byte(b, '}');
}

static void wvalue_flat(Buf *b, Desc *d, u64 v, i64 level, bool stored) {
    for (;;) switch (d->kind) {
    case K_INT:
        jbuf_int(b, (i64)v);
        return;
    case K_BIG: {
        Str *sb = showBig((Big *)v);
        jbuf_bytes(b, sb->p, sb->len);
        return;
    }
    case K_BOOL:
        jbuf_bool(b, v);
        return;
    case K_FLOAT:
        jbuf_float(b, bits_float(v));
        return;
    case K_STR:
        jbuf_str(b, (Str *)v, stored);
        return;
    case K_LIST: {
        List *l = (List *)v;
        if (stored && level + 1 >= DEPTH - 1) failf("a value nested more than %d deep cannot be stored", (i64)DEPTH - 10);
        i64 n = l->len;
        if (n == 0) {
            jbuf_2(b, '[', ']');
            return;
        }
        jbuf_byte(b, '[');
        Desc *ed = d->args[0];
        i64 next_level = level + 1;
        switch (ed->kind) {
        case K_STR: {
            Str **data = (Str **)l->data;
            jbuf_str(b, data[0], stored);
            for (i64 i = 1; i < n; i++) {
                jbuf_2(b, ',', ' ');
                jbuf_str(b, data[i], stored);
            }
            break;
        }
        case K_INT: {
            i64 *data = (i64 *)l->data;
            jbuf_int(b, data[0]);
            for (i64 i = 1; i < n; i++) {
                jbuf_2(b, ',', ' ');
                jbuf_int(b, data[i]);
            }
            break;
        }
        case K_FLOAT: {
            u64 *data = (u64 *)l->data;
            jbuf_float(b, bits_float(data[0]));
            for (i64 i = 1; i < n; i++) {
                jbuf_2(b, ',', ' ');
                jbuf_float(b, bits_float(data[i]));
            }
            break;
        }
        case K_BOOL: {
            u8 *data = (u8 *)l->data;
            jbuf_bool(b, data[0]);
            for (i64 i = 1; i < n; i++) {
                jbuf_2(b, ',', ' ');
                jbuf_bool(b, data[i]);
            }
            break;
        }
        case K_STRUCT: {
            bool keys_safe = struct_keys_safe(ed);
            wstruct_flat(b, ed, (u64 *)list_get(l, 0), next_level, stored, keys_safe);
            for (i64 i = 1; i < n; i++) {
                jbuf_2(b, ',', ' ');
                wstruct_flat(b, ed, (u64 *)list_get(l, i), next_level, stored, keys_safe);
            }
            break;
        }
        default: {
            wvalue_flat(b, ed, list_get(l, 0), next_level, stored);
            for (i64 i = 1; i < n; i++) {
                jbuf_2(b, ',', ' ');
                wvalue_flat(b, ed, list_get(l, i), next_level, stored);
            }
            break;
        }
        }
        jbuf_byte(b, ']');
        return;
    }
    case K_SET:
    case K_MAP: {
        void *m = (void *)v;
        i64 n = map_len(m);
        if (stored && level + 1 >= DEPTH - 1) failf("a value nested more than %d deep cannot be stored", (i64)DEPTH - 10);
        bool is_set = d->kind == K_SET;
        jbuf_byte(b, is_set ? '[' : '{');
        bool first = true;
        i64 next_level = level + 1;
        for (i64 i = 0, j; (j = map_next(m, i, n)) >= 0; i = j + 1) {
            u64 k = map_key(m, j);
            if (is_set) {
                if (!first) jbuf_2(b, ',', ' ');
                first = false;
                wvalue_flat(b, d->args[0], k, next_level, stored);
                continue;
            }
            if (d->args[0]->kind == K_STR) {
                jbuf_key_flat(b, (Str *)k, !first, stored);
            } else {
                if (!first) jbuf_2(b, ',', ' ');
                jbuf_byte(b, '"');
                jbuf_int(b, (i64)k);
                u8 *dst = jbuf_reserve(b, 3);
                dst[0] = '"', dst[1] = ':', dst[2] = ' ';
                b->n += 3;
            }
            first = false;
            wvalue_flat(b, d->args[1], map_val(m, j), next_level, stored);
        }
        jbuf_byte(b, is_set ? ']' : '}');
        return;
    }
    case K_OPT:
        if (v == 0) {
            jbuf_null(b);
            return;
        }
        v = boxed(d->args[0]) ? *(u64 *)v : v, d = d->args[0];
        continue;
    case K_TUPLE: {
        if (stored && level + 1 >= DEPTH - 1) failf("a value nested more than %d deep cannot be stored", (i64)DEPTH - 10);
        jbuf_byte(b, '[');
        u64 *vals = (u64 *)v;
        i64 next_level = level + 1;
        for (i64 i = 0; i < d->n; i++) {
            if (i > 0) jbuf_2(b, ',', ' ');
            wvalue_flat(b, d->args[i], vals[i], next_level, stored);
        }
        jbuf_byte(b, ']');
        return;
    }
    case K_STRUCT:
        wstruct_flat(b, d, (u64 *)v, level, stored, false);
        return;
    case K_ENUM: {
        u64 *x = enum_block(v);
        Variant *vd = (Variant *)d->args[1 + x[0]];
        if (enum_builtin(d)) {
            if (vd->n == 0) {
                jbuf_null(b);
                return;
            }
            d = vd->args[0], v = x[1];
            continue;
        }
        if (vd->n == 0) {
            jbuf_str(b, vd->name, stored);
            return;
        }
        bool named = variant_field(vd, 0)->len > 0;
        if (stored && level + 1 >= DEPTH - 1) failf("a value nested more than %d deep cannot be stored", (i64)DEPTH - 10);
        jbuf_byte(b, '{');
        jbuf_key_flat(b, vd->name, false, stored);
        if (stored && level + 2 >= DEPTH - 1) failf("a value nested more than %d deep cannot be stored", (i64)DEPTH - 10);
        jbuf_byte(b, named ? '{' : '[');
        i64 next_level = level + 2;
        for (i64 i = 0; i < vd->n; i++) {
            if (named) jbuf_key_flat(b, variant_field(vd, i), i > 0, stored);
            else if (i > 0) jbuf_2(b, ',', ' ');
            wvalue_flat(b, vd->args[i], x[1 + i], next_level, stored);
        }
        jbuf_2(b, named ? '}' : ']', '}');
        return;
    }
    default:
        failc("JSON: a value of this type has no JSON form");
    }
}

static void line(Writer *w) {
    if (w->indent <= 0) return;
    i64 spaces = w->indent * w->level;
    u8 *dst = jbuf_reserve(&w->b, 1 + spaces);
    *dst++ = '\n';
    if (spaces > 0) memset(dst, ' ', (size_t)spaces);
    w->b.n += 1 + spaces;
}

static void wopen(Writer *w, u8 c) {
    jbuf_byte(&w->b, c);
    if (++w->level >= DEPTH - 1 && w->stored) failf("a value nested more than %d deep cannot be stored", (i64)DEPTH - 10); // it could not be read back
    w->empty = true;
}

static void item(Writer *w) {
    if (!w->empty) {
        if (w->indent == 0) jbuf_2(&w->b, ',', ' ');
        else jbuf_byte(&w->b, ',');
    }
    w->empty = false;
    line(w);
}

static void wclose(Writer *w, u8 c) {
    w->level--;
    if (!w->empty) line(w);
    w->empty = false;
    jbuf_byte(&w->b, c);
}

static void wkey(Writer *w, Str *k) {
    item(w);
    jbuf_str(&w->b, k, w->stored);
    jbuf_2(&w->b, ':', ' ');
}

static void wvalue_indent(Writer *w, Desc *d, u64 v) {
    for (;;) switch (d->kind) {
    case K_INT:
        jbuf_int(&w->b, (i64)v);
        return;
    case K_BIG: {
        Str *sb = showBig((Big *)v);
        jbuf_bytes(&w->b, sb->p, sb->len);
        return;
    }
    case K_BOOL:
        jbuf_bool(&w->b, v);
        return;
    case K_FLOAT:
        jbuf_float(&w->b, bits_float(v));
        return;
    case K_STR:
        jbuf_str(&w->b, (Str *)v, w->stored);
        return;
    case K_LIST: {
        List *l = (List *)v;
        wopen(w, '[');
        for (i64 i = 0; i < l->len; i++) {
            item(w);
            wvalue_indent(w, d->args[0], list_get(l, i));
        }
        wclose(w, ']');
        return;
    }
    case K_SET:
    case K_MAP: {
        void *m = (void *)v;
        i64 n = map_len(m);
        wopen(w, d->kind == K_SET ? '[' : '{');
        for (i64 i = 0, j; (j = map_next(m, i, n)) >= 0; i = j + 1) {
            u64 k = map_key(m, j);
            if (d->kind == K_SET) {
                item(w);
                wvalue_indent(w, d->args[0], k);
                continue;
            }
            wkey(w, d->args[0]->kind == K_STR ? (Str *)k : showInt((i64)k));
            wvalue_indent(w, d->args[1], map_val(m, j));
        }
        wclose(w, d->kind == K_SET ? ']' : '}');
        return;
    }
    case K_OPT:
        if (v == 0) {
            jbuf_null(&w->b);
            return;
        }
        v = boxed(d->args[0]) ? *(u64 *)v : v, d = d->args[0];
        continue;
    case K_TUPLE:
        wopen(w, '[');
        for (i64 i = 0; i < d->n; i++) {
            item(w);
            wvalue_indent(w, d->args[i], ((u64 *)v)[i]);
        }
        wclose(w, ']');
        return;
    case K_STRUCT:
        wopen(w, '{');
        for (i64 i = 0; i < d->n; i++) {
            wkey(w, (Str *)d->args[1 + 2 * i]);
            wvalue_indent(w, d->args[2 + 2 * i], ((u64 *)v)[i]);
        }
        wclose(w, '}');
        return;
    case K_ENUM: {
        u64 *x = enum_block(v);
        Variant *vd = (Variant *)d->args[1 + x[0]];
        if (enum_builtin(d)) {
            if (vd->n == 0) {
                jbuf_null(&w->b);
                return;
            }
            d = vd->args[0], v = x[1];
            continue;
        }
        if (vd->n == 0) {
            jbuf_str(&w->b, vd->name, w->stored);
            return;
        }
        bool named = variant_field(vd, 0)->len > 0;
        wopen(w, '{');
        wkey(w, vd->name);
        wopen(w, named ? '{' : '[');
        for (i64 i = 0; i < vd->n; i++) {
            if (named) wkey(w, variant_field(vd, i));
            else item(w);
            wvalue_indent(w, vd->args[i], x[1 + i]);
        }
        wclose(w, named ? '}' : ']');
        wclose(w, '}');
        return;
    }
    default:
        failc("JSON: a value of this type has no JSON form");
    }
}

// Conservative lower-bound size estimate to avoid repeated buffer doublings on large top-level lists.
static i64 min_elem_bytes(Desc *d) {
    switch (d->kind) {
    case K_INT:   return 3;
    case K_FLOAT: return 5;
    case K_BOOL:  return 6;
    case K_STR:   return 4;
    case K_TUPLE: return 2 + d->n * 3;
    case K_STRUCT: {
        i64 sz = 4;
        for (i64 i = 0; i < d->n; i++) {
            Str *nm = (Str *)d->args[1 + 2 * i];
            Desc *fd = d->args[2 + 2 * i];
            i64 fv = fd->kind == K_BOOL ? 4 : fd->kind == K_FLOAT ? 3 : fd->kind == K_INT ? 1 : 2;
            sz += nm->len + 6 + fv;
        }
        return sz;
    }
    default: return 4;
    }
}

// to_json(v, indent) for a value of the type d describes.
static LONG_JOB Str *json_write_job(Desc *d, u64 v, i64 indent) {
    Buf b = {0};
    if (d->kind == K_LIST) {
        List *l = (List *)v;
        if (l->len > 16) {
            i64 per = min_elem_bytes(d->args[0]);
            i64 max_est = (i64)1 << 26; // 64 MB cap on initial pre-reserve
            i64 est = l->len > max_est / per ? max_est : l->len * per + 2;
            if (est > 4096) est += est >> 1; // leave headroom to avoid a last-moment doubling
            if (est > max_est) est = max_est;
            b.p = rt_alloc((u64)est, ATOMIC);
            b.cap = est;
        }
    }
    if (indent == 0) {
        wvalue_flat(&b, d, v, 0, false);
        return buf_done(&b);
    }
    Writer w = {b, indent, 0, false, false};
    wvalue_indent(&w, d, v);
    return buf_done(&w.b);
}

Str *json_write(Desc *d, u64 v, i64 indent) {
    rt_long_job(d->kind == K_LIST ? ((List *)v)->len * 16 : 0);
    return json_write_job(d, v, indent);
}

// --- for the data file (json.h) ---

u8 json_peek(Parser *p) { return peek(p); }
void json_space(Parser *p) { space(p); }
_Noreturn void json_fail(Parser *p, const char *what) { pfail(p, what, 0); }
JNode *json_value(Parser *p, Str *at) { return pvalue(p, 0, at); }

bool json_row(Parser *p, Desc *row, u64 *v, bool *has) {
    FastParser fp;
    fp.p = p->s + p->i, fp.end = p->s + p->n;
    fp.depth = 0, fp.defs = fp.defs_inline, fp.ndefs = 0, fp.capdefs = 8;
    memset(has, 0, (u64)row->n);
    fp_space(&fp);
    if (fp.p >= fp.end || *fp.p != '{') return false;
    fp.p++;
    for (u8 sep = ','; sep != '}'; sep = *fp.p++) {
        const u8 *k;
        i64 len, c = 0;
        fp_space(&fp);
        if (sep != ',' || !fp_key(&fp, &k, &len)) return false;
        for (Str *name; c < row->n; c++)
            if ((name = (Str *)row->args[1 + 2 * c])->len == len && bytes_eq(k, name->p, len)) break;
        fp_space(&fp);
        if (fp.p >= fp.end || *fp.p++ != ':') return false;
        if (c == row->n ? !fp_skip(&fp) : has[c] || !fp_parse_into(&fp, row->args[2 + 2 * c], &v[c])) return false;
        if (c < row->n) has[c] = true;
        fp_space(&fp);
        if (fp.p >= fp.end) return false;
    }
    for (i64 i = 0; i < fp.ndefs; i++) *fp.defs[i].slot = value_copy(fp.defs[i].d, fp.defs[i].fn());
    p->i = fp.p - p->s;
    return true;
}

i64 json_int(JNode *n) {
    static const Desc d = {K_INT, 0};
    return (i64)conv(n, (Desc *)&d);
}

Str *json_str(JNode *n) {
    want(n, '"', "a string");
    return n->text;
}

void json_add(Buf *b, Desc *d, u64 v, bool stored) { json_add_at(b, d, v, stored ? 0 : -1); }

void json_add_at(Buf *b, Desc *d, u64 v, i64 level) {
    wvalue_flat(b, d, v, level < 0 ? 0 : level, level >= 0);
}

void json_add_str(Buf *b, Str *s) {
    jbuf_str(b, s, false);
}

// --- the rules of fields: a message, or 0 when the value follows the rule ---

static Str *plural(i64 n, Str *what) { return n == 1 ? rt_sprintf("1 %s", what) : rt_sprintf("%d %ss", n, what); }

Str *rule_size(i64 n, i64 lo, i64 hi, Str *what) {
    if (n >= lo && (hi < 0 || n <= hi)) return 0;
    if (hi < 0) return rt_sprintf("must have at least %s", plural(lo, what));
    if (lo == 0) return rt_sprintf("must have at most %s", plural(hi, what));
    return rt_sprintf("must have %d to %s", lo, plural(hi, what));
}

static Str *range_msg(bool haslo, Str *lo, bool hashi, Str *hi) {
    if (!hashi) return rt_sprintf("must be at least %s", lo);
    if (!haslo) return rt_sprintf("must be at most %s", hi);
    return rt_sprintf("must be from %s to %s", lo, hi);
}

Str *rule_range_int(i64 x, i64 haslo, i64 lo, i64 hashi, i64 hi) {
    if ((!haslo || x >= lo) && (!hashi || x <= hi)) return 0;
    return range_msg(haslo, showInt(lo), hashi, showInt(hi));
}

Str *rule_range_float(u64 xw, i64 haslo, u64 low, i64 hashi, u64 hiw) {
    f64 x = bits_float(xw), lo = bits_float(low), hi = bits_float(hiw);
    if ((!haslo || x >= lo) && (!hashi || x <= hi)) return 0;
    return range_msg(haslo, formatFloat(lo, 'g', -1), hashi, formatFloat(hi, 'g', -1)); // %v
}

Str *rule_big(Big *x, Big *lo, Big *hi) {
    if ((lo && cmpBig(x, lo) < 0) || (hi && cmpBig(x, hi) > 0)) return S("is out of range");
    return 0;
}

Str *rule_one_of(Str *s, List *vs) {
    for (i64 i = 0; i < vs->len; i++)
        if (strEq(s, ((Str **)vs->data)[i])) return 0;
    Buf b = {0};
    buf_c(&b, "must be one of: ");
    for (i64 i = 0; i < vs->len; i++) {
        if (i > 0) buf_c(&b, ", ");
        buf_str(&b, ((Str **)vs->data)[i]);
    }
    return buf_done(&b);
}

Str *at_index(i64 i, Str *m) { return rt_sprintf("[%d] %s", i, m); }
Str *rule_at(i64 i, Str *m) { return rt_sprintf("[%d]%s", i, m); }
Str *rule_key(Str *k, Str *m) { return rt_sprintf("[%s]%s", k, m); }

i64 rt_is_time(Str *s, i64 datetime); // misc.c

Str *rule_time(Str *s, i64 datetime, Str *msg) { return rt_is_time(s, datetime) ? 0 : msg; }
