// Strings: the "--- strings ---" and "--- text to numbers ---" parts of runtime/rt.go, and quote.
// Every function returns what its namesake there returns, byte for byte, errors included; the
// Unicode rules (decoding, white space, case) are those of Go's unicode and unicode/utf8.
// A slice of a string shares its bytes: it is a new header pointing into the old ones.
#include "rt.h"
#include "strings.h"
#include "unicase.h"
#include "uni.h"

#define RUNE_ERROR 0xFFFD
#define MAX_INT ((i64)0x7fffffffffffffff)

// --- small helpers ---

static Str *view(const u8 *p, i64 n) {
    Str *s = rt_alloc(sizeof(Str), SCAN);
    s->len = n;
    s->p = p;
    return s;
}

// s[a:b]
static Str *slice(Str *s, i64 a, i64 b) {
    if (a == 0 && b == s->len) return s;
    return view(s->p + a, b - a);
}

static Str *empty(void) { return view((const u8 *)"", 0); }

Str *rt_cat(Str *a, Str *b) {
    if (b->len == 0) return a;
    if (a->len == 0) return b;
    u8 *p;
    Str *r = str_buf(a->len + b->len, &p);
    memcpy(p, a->p, a->len);
    memcpy(p + a->len, b->p, b->len);
    return r;
}

static i64 index_of(const u8 *s, i64 n, const u8 *t, i64 m) {
    if (m == 0) return 0;
    if (m > n) return -1;
    u8 c = t[0], z = t[m - 1];
    for (i64 i = 0, last = n - m; i <= last; i++)
        if (s[i] == c && s[i + m - 1] == z && memcmp(s + i, t, m) == 0) return i;
    return -1;
}

static i64 last_index_of(const u8 *s, i64 n, const u8 *t, i64 m) {
    if (m == 0) return n;
    for (i64 i = n - m; i >= 0; i--)
        if (s[i] == t[0] && memcmp(s + i, t, m) == 0) return i;
    return -1;
}

// strings.Count for a non-empty sep: non-overlapping matches from the left.
static i64 count_of(const u8 *s, i64 n, const u8 *t, i64 m) {
    i64 c = 0;
    for (;;) {
        i64 i = index_of(s, n, t, m);
        if (i < 0) return c;
        c++;
        s += i + m;
        n -= i + m;
    }
}

// --- UTF-8, as unicode/utf8 ---

// DecodeRuneInString for n > 0: the rune and its width; an invalid byte is RUNE_ERROR of width 1.
static i64 decode(const u8 *p, i64 n, i32 *r) {
    u8 b = p[0];
    if (b < 0x80) {
        *r = b;
        return 1;
    }
    u8 lo = 0x80, hi = 0xBF;
    i64 need;
    u32 v;
    if (b < 0xC2) goto bad;
    if (b < 0xE0) {
        need = 2;
        v = b & 0x1F;
    } else if (b < 0xF0) {
        need = 3;
        v = b & 0x0F;
        if (b == 0xE0) lo = 0xA0;
        if (b == 0xED) hi = 0x9F;
    } else if (b < 0xF5) {
        need = 4;
        v = b & 0x07;
        if (b == 0xF0) lo = 0x90;
        if (b == 0xF4) hi = 0x8F;
    } else {
        goto bad;
    }
    if (n < need || p[1] < lo || p[1] > hi) goto bad;
    v = v << 6 | (p[1] & 0x3F);
    for (i64 k = 2; k < need; k++) {
        if (p[k] < 0x80 || p[k] > 0xBF) goto bad;
        v = v << 6 | (p[k] & 0x3F);
    }
    *r = (i32)v;
    return need;
bad:
    *r = RUNE_ERROR;
    return 1;
}

// DecodeLastRuneInString for n > 0.
static i64 decode_last(const u8 *p, i64 n, i32 *r) {
    i64 end = n, start = end - 1;
    if (p[start] < 0x80) {
        *r = p[start];
        return 1;
    }
    i64 lim = end - 4;
    if (lim < 0) lim = 0;
    for (start--; start >= lim; start--)
        if ((p[start] & 0xC0) != 0x80) break;
    if (start < 0) start = 0;
    i64 size = decode(p + start, end - start, r);
    if (start + size != end) {
        *r = RUNE_ERROR;
        return 1;
    }
    return size;
}

static i64 rune_len(i32 r) {
    if (r < 0) return 3;
    if (r < 0x80) return 1;
    if (r < 0x800) return 2;
    if (r >= 0xD800 && r <= 0xDFFF) return 3;
    if (r < 0x10000) return 3;
    if (r <= 0x10FFFF) return 4;
    return 3;
}

// utf8.EncodeRune: invalid runes become U+FFFD.
static i64 encode(i32 r, u8 *p) {
    if (r >= 0 && r < 0x80) {
        p[0] = (u8)r;
        return 1;
    }
    if (r >= 0 && r < 0x800) {
        p[0] = (u8)(0xC0 | r >> 6);
        p[1] = (u8)(0x80 | (r & 0x3F));
        return 2;
    }
    if (r < 0 || r > 0x10FFFF || (r >= 0xD800 && r <= 0xDFFF)) r = RUNE_ERROR;
    if (r < 0x10000) {
        p[0] = (u8)(0xE0 | r >> 12);
        p[1] = (u8)(0x80 | (r >> 6 & 0x3F));
        p[2] = (u8)(0x80 | (r & 0x3F));
        return 3;
    }
    p[0] = (u8)(0xF0 | r >> 18);
    p[1] = (u8)(0x80 | (r >> 12 & 0x3F));
    p[2] = (u8)(0x80 | (r >> 6 & 0x3F));
    p[3] = (u8)(0x80 | (r & 0x3F));
    return 4;
}

i64 rt_runecount(Str *s) {
    i64 c = 0;
    i32 r;
    for (i64 i = 0; i < s->len; c++) i += s->p[i] < 0x80 ? 1 : decode(s->p + i, s->len - i, &r);
    return c;
}

// unicode.IsSpace
static int is_space(i32 r) {
    if (r <= 0xFF) return r == ' ' || (r >= 9 && r <= 13) || r == 0x85 || r == 0xA0;
    return r == 0x1680 || (r >= 0x2000 && r <= 0x200A) || r == 0x2028 || r == 0x2029 || r == 0x202F ||
           r == 0x205F || r == 0x3000;
}

static i32 case_map(const i32 (*t)[4], i64 n, i32 r) {
    i64 lo = 0, hi = n;
    while (lo < hi) {
        i64 m = (lo + hi) / 2;
        if (r < t[m][0]) {
            hi = m;
        } else if (r > t[m][1]) {
            lo = m + 1;
        } else {
            if (t[m][2] == 1 || ((r - t[m][0]) & 1) == 0) return r + t[m][3];
            return r;
        }
    }
    return r;
}

static i32 to_upper(i32 r) {
    if (r < 0x80) return r >= 'a' && r <= 'z' ? r - 32 : r;
    return case_map(uc_upper, sizeof uc_upper / sizeof uc_upper[0], r);
}

static i32 to_lower(i32 r) {
    if (r < 0x80) return r >= 'A' && r <= 'Z' ? r + 32 : r;
    return case_map(uc_lower, sizeof uc_lower / sizeof uc_lower[0], r);
}

// strings.ToUpper / ToLower: rune by rune; an invalid byte becomes U+FFFD.
static Str *map_case(Str *s, int upper) {
    const u8 *p = s->p;
    i64 n = s->len, i, change = 0;
    for (i = 0; i < n; i++) {
        if (p[i] >= 0x80) break;
        if (upper ? p[i] >= 'a' && p[i] <= 'z' : p[i] >= 'A' && p[i] <= 'Z') change = 1;
    }
    if (i == n) {
        if (!change) return s;
        u8 *q;
        Str *r = str_buf(n, &q);
        for (i = 0; i < n; i++) {
            u8 c = p[i];
            if (upper && c >= 'a' && c <= 'z') c -= 32;
            if (!upper && c >= 'A' && c <= 'Z') c += 32;
            q[i] = c;
        }
        return r;
    }
    i64 len = 0;
    i32 r;
    for (i = 0; i < n;) {
        i += decode(p + i, n - i, &r);
        len += rune_len(upper ? to_upper(r) : to_lower(r));
    }
    u8 *q;
    Str *res = str_buf(len, &q);
    for (i = 0; i < n;) {
        i += decode(p + i, n - i, &r);
        q += encode(upper ? to_upper(r) : to_lower(r), q);
    }
    return res;
}

Str *str_upper(Str *s) { return map_case(s, 1); }
Str *str_lower(Str *s) { return map_case(s, 0); }

Str *str_capitalize(Str *s) {
    i32 r;
    i64 n = s->len ? decode(s->p, s->len, &r) : 0;
    return rt_cat(map_case(slice(s, 0, n), 1), map_case(slice(s, n, s->len), 0));
}

// --- quote and indexing ---

static const char hexdig[] = "0123456789abcdef";

Str *quote(Str *s) {
    const u8 *p = s->p;
    i64 n = s->len;
    u8 q = '\'';
    if (index_of(p, n, (const u8 *)"'", 1) >= 0 && index_of(p, n, (const u8 *)"\"", 1) < 0) q = '"';
    i64 len = 2;
    i32 r;
    for (i64 i = 0; i < n;) {
        i64 w = decode(p + i, n - i, &r);
        if (r == q || r == '\\' || r == '\n' || r == '\t' || r == '\r') len += 2;
        else if (r < 32 || r == 127 || (r == RUNE_ERROR && w == 1)) len += 4;
        else if (!rune_isprint(r)) len += rune_escape(r, NULL);
        else len += w;
        i += w;
    }
    u8 *b;
    Str *res = str_buf(len, &b);
    *b++ = q;
    for (i64 i = 0; i < n;) {
        i64 w = decode(p + i, n - i, &r);
        if (r == q || r == '\\') {
            *b++ = '\\';
            *b++ = (u8)r;
        } else if (r == '\n' || r == '\t' || r == '\r') {
            *b++ = '\\';
            *b++ = r == '\n' ? 'n' : r == '\t' ? 't' : 'r';
        } else if (r < 32 || r == 127 || (r == RUNE_ERROR && w == 1)) {
            *b++ = '\\';
            *b++ = 'x';
            *b++ = (u8)hexdig[p[i] >> 4];
            *b++ = (u8)hexdig[p[i] & 15];
        } else if (!rune_isprint(r)) { // as Python's repr: a separator or an invisible character is written out
            b += rune_escape(r, b);
        } else {
            memcpy(b, p + i, w);
            b += w;
        }
        i += w;
    }
    *b = q;
    return res;
}

static _Noreturn void bad_index(i64 i, i64 n) { failf("index out of range [%d] with length %d", i, n); }

Str *strAt(Str *s, i64 i) {
    if ((u64)i >= (u64)s->len) bad_index(i, s->len);
    return view(s->p + i, 1);
}

i64 byteAt(Str *s, i64 i) {
    if ((u64)i >= (u64)s->len) bad_index(i, s->len);
    return s->p[i];
}

Str *strBack(Str *s, i64 i) { return strAt(s, (i64)((u64)s->len + (u64)i)); }

static i64 fix_bound(i64 n, i64 x, i64 k, i64 def, i64 low, i64 high) {
    if (k == NO_BOUND) return def;
    if (k == FROM_END) x = (i64)((u64)x + (u64)n);
    else if (x < 0) failf("negative slice bound %d", x);
    if (x < low) x = low;
    return x > high ? high : x;
}

void rt_bounds(i64 n, i64 a, i64 ka, i64 b, i64 kb, i64 step, i64 *lo, i64 *hi) {
    if (step == 0) failc("a slice step cannot be 0");
    i64 low = 0, high = n;
    if (step < 0) low = -1, high = n - 1;
    if (step > 0) {
        *lo = fix_bound(n, a, ka, low, low, high);
        *hi = fix_bound(n, b, kb, high, low, high);
    } else {
        *lo = fix_bound(n, a, ka, high, low, high);
        *hi = fix_bound(n, b, kb, low, low, high);
    }
}

Str *strSlice(Str *s, i64 a, i64 ka, i64 b, i64 kb, i64 step) {
    i64 lo, hi;
    rt_bounds(s->len, a, ka, b, kb, step, &lo, &hi);
    if (step == 1) return hi <= lo ? empty() : slice(s, lo, hi);
    if (step == -1 && ka == NO_BOUND && kb == NO_BOUND) { // reverse whole characters
        u8 *q;
        Str *res = str_buf(s->len, &q);
        i32 r;
        for (i64 n = s->len; n > 0;) {
            i64 w = decode_last(s->p, n, &r);
            memcpy(q, s->p + n - w, w);
            q += w;
            n -= w;
        }
        return res;
    }
    i64 cnt = 0;
    for (i64 i = lo; step > 0 ? i < hi : i > hi; i = (i64)((u64)i + (u64)step)) {
        if (i < 0) failf("index out of range [%d]", i); // i + step wrapped around, as in Go
        cnt++;
    }
    u8 *q;
    Str *res = str_buf(cnt, &q);
    for (i64 j = 0; j < cnt; j++) q[j] = s->p[(i64)((u64)lo + (u64)j * (u64)step)];
    return res;
}

i64 strRuneLen(Str *s, i64 i) {
    if (i >= s->len) return 0;
    if (s->p[i] < 0x80) return 1;
    i32 r;
    return decode(s->p + i, s->len - i, &r);
}

Str *strSub(Str *s, i64 i, i64 n) { return view(s->p + i, n); }

List *strChars(Str *s) {
    List *l = list_new(rt_runecount(s), 8, SCAN);
    Str **a = l->data;
    i32 r;
    for (i64 i = 0, k = 0; i < s->len; k++) {
        i64 w = s->p[i] < 0x80 ? 1 : decode(s->p + i, s->len - i, &r);
        a[k] = view(s->p + i, w);
        i += w;
    }
    return l;
}

// --- s + x ---

// Building a string with s += x in a loop is linear, as in rt.go: buffers of recent results are
// kept, and a string that still ends where its buffer's used part ends is extended in place.
// Only bytes that no string refers to yet are written.
#define NCAT 8
static u8 *cat_p[NCAT];
static i64 cat_len[NCAT], cat_cap[NCAT];
static i64 cat_next;

// The memory of a request (gc.c) is given back: buffers in it are forgotten.
void rt_cat_forget(u8 *lo, u8 *hi) {
    for (i64 i = 0; i < NCAT; i++)
        if (cat_p[i] >= lo && cat_p[i] < hi) cat_p[i] = 0, cat_len[i] = cat_cap[i] = 0;
}

Str *strCat(Str *a, Str *b) {
    if (a->len < 256 || b->len == 0) return rt_cat(a, b);
    for (i64 i = 0; i < NCAT; i++) {
        if (cat_p[i] == a->p && cat_len[i] == a->len && cat_p[i]) {
            i64 n = a->len + b->len;
            if (n > cat_cap[i]) { // as Go's append: a bigger buffer
                i64 c = 2 * n;
                u8 *p = rt_alloc(c, ATOMIC);
                memcpy(p, cat_p[i], cat_len[i]);
                cat_p[i] = p;
                cat_cap[i] = c;
            }
            memcpy(cat_p[i] + cat_len[i], b->p, b->len);
            cat_len[i] = n;
            return view(cat_p[i], n);
        }
    }
    i64 n = a->len + b->len, c = 2 * n;
    u8 *p = rt_alloc(c, ATOMIC);
    memcpy(p, a->p, a->len);
    memcpy(p + a->len, b->p, b->len);
    cat_p[cat_next] = p;
    cat_len[cat_next] = n;
    cat_cap[cat_next] = c;
    cat_next = (cat_next + 1) % NCAT;
    return view(p, n);
}

// strings.Repeat's checks: the length of count copies of a string of len bytes.
static i64 repeat_len(i64 len, i64 count) {
    if (count < 0) failc("strings: negative Repeat count");
    u64 r;
    if (__builtin_mul_overflow((u64)len, (u64)count, &r) || r > (u64)MAX_INT)
        failc("strings: Repeat output length overflow");
    if (r > (u64)1 << 48) failc("makeslice: len out of range"); // more than Go can allocate

    return (i64)r;
}

static u8 *put_repeat(u8 *q, Str *s, i64 count) {
    if (s->len == 0) return q;
    for (i64 i = 0; i < count; i++, q += s->len) memcpy(q, s->p, s->len);
    return q;
}

Str *strRepeat(Str *s, i64 n) {
    if (n < 0) n = 0;
    if (n == 0) return empty();
    if (n == 1) return s;
    i64 len = repeat_len(s->len, n);
    if (len == s->len) return s;
    u8 *q;
    Str *r = str_buf(len, &q);
    put_repeat(q, s, n);
    return r;
}

// --- searching ---

Str *str_join(Str *sep, List *l) {
    Str **a = l->data;
    if (l->len == 0) return empty();
    if (l->len == 1) return a[0];
    i64 len = sep->len * (l->len - 1);
    for (i64 i = 0; i < l->len; i++) len += a[i]->len;
    u8 *q;
    Str *r = str_buf(len, &q);
    for (i64 i = 0; i < l->len; i++) {
        if (i > 0) {
            memcpy(q, sep->p, sep->len);
            q += sep->len;
        }
        memcpy(q, a[i]->p, a[i]->len);
        q += a[i]->len;
    }
    return r;
}

i64 strHas(Str *s, Str *sub) { return index_of(s->p, s->len, sub->p, sub->len) >= 0; }

static int has_lower_slow(Str *s, Str *sub) {
    Str *l = str_lower(s);
    return index_of(l->p, l->len, sub->p, sub->len) >= 0;
}

i64 strHasLower(Str *s, Str *sub) {
    if (sub->len == 0) return 1;
    u8 c = sub->p[0];
    if (c >= 0x80) return has_lower_slow(s, sub);
    for (i64 i = 0; i < s->len; i++) {
        u8 b = s->p[i];
        if (b >= 0x80) return has_lower_slow(s, sub);
        if (b >= 'A' && b <= 'Z') b += 'a' - 'A';
        if (b == c && s->len - i >= sub->len) {
            i64 j = 1;
            for (; j < sub->len; j++) {
                u8 d = s->p[i + j];
                if (d >= 'A' && d <= 'Z') d += 'a' - 'A';
                if (d != sub->p[j]) break;
            }
            if (j == sub->len) return 1;
        }
    }
    return 0;
}

i64 str_find(Str *s, Str *x) { return index_of(s->p, s->len, x->p, x->len); }
i64 str_rfind(Str *s, Str *x) { return last_index_of(s->p, s->len, x->p, x->len); }

i64 str_find_(Str *s, Str *x, i64 from) {
    if (from < 0) failf("negative start %d", from);
    if (from > s->len) return -1;
    i64 i = index_of(s->p + from, s->len - from, x->p, x->len);
    return i >= 0 ? i + from : -1;
}

i64 str_count(Str *s, Str *x) {
    if (x->len == 0) return rt_runecount(s) + 1;
    return count_of(s->p, s->len, x->p, x->len);
}

i64 str_startswith(Str *s, Str *x) { return s->len >= x->len && memcmp(s->p, x->p, x->len) == 0; }
i64 str_endswith(Str *s, Str *x) {
    return s->len >= x->len && memcmp(s->p + s->len - x->len, x->p, x->len) == 0;
}
Str *str_removeprefix(Str *s, Str *x) { return str_startswith(s, x) ? slice(s, x->len, s->len) : s; }
Str *str_removesuffix(Str *s, Str *x) { return str_endswith(s, x) ? slice(s, 0, s->len - x->len) : s; }

u64 *str_partition(Str *s, Str *sep) {
    u64 *t = rt_alloc(24, SCAN);
    i64 i = index_of(s->p, s->len, sep->p, sep->len);
    if (i >= 0) {
        t[0] = (u64)slice(s, 0, i);
        t[1] = (u64)sep;
        t[2] = (u64)slice(s, i + sep->len, s->len);
    } else {
        t[0] = (u64)s;
        t[1] = (u64)empty();
        t[2] = (u64)empty();
    }
    return t;
}

// strings.Replace
Str *str_replace_(Str *s, Str *old, Str *new, i64 n) {
    if ((old->len == new->len && memcmp(old->p, new->p, old->len) == 0) || n == 0) return s;
    i64 m = old->len == 0 ? rt_runecount(s) + 1 : count_of(s->p, s->len, old->p, old->len);
    if (m == 0) return s;
    if (n < 0 || m < n) n = m;
    i64 len = s->len + n * (new->len - old->len);
    u8 *q;
    Str *r = str_buf(len, &q);
    i64 start = 0;
    i32 rr;
    for (i64 i = 0; i < n; i++) {
        i64 j = start;
        if (old->len == 0) {
            if (i > 0 && start < s->len) j += decode(s->p + start, s->len - start, &rr);
        } else {
            j += index_of(s->p + start, s->len - start, old->p, old->len);
        }
        memcpy(q, s->p + start, j - start);
        q += j - start;
        memcpy(q, new->p, new->len);
        q += new->len;
        start = j + old->len;
    }
    memcpy(q, s->p + start, s->len - start);
    return r;
}

Str *str_replace(Str *s, Str *a, Str *b) { return str_replace_(s, a, b, -1); }

// --- splitting ---

static List *gen_split(Str *s, Str *sep, i64 n) {
    if (n == 0) return list_new(0, 8, SCAN);
    if (n < 0) n = count_of(s->p, s->len, sep->p, sep->len) + 1;
    if (n > s->len + 1) n = s->len + 1;
    List *l = list_new(n, 8, SCAN);
    Str **a = l->data;
    n--;
    i64 i = 0, at = 0;
    while (i < n) {
        i64 m = index_of(s->p + at, s->len - at, sep->p, sep->len);
        if (m < 0) break;
        a[i++] = slice(s, at, at + m);
        at += m + sep->len;
    }
    a[i] = slice(s, at, s->len);
    l->len = i + 1;
    return l;
}

List *str_split__(Str *s, Str *sep, i64 n) {
    if (sep->len == 0) failc("empty separator (use list(s) for the characters)");
    return gen_split(s, sep, n < 0 ? -1 : (i64)((u64)n + 1));
}

List *str_split_(Str *s, Str *sep) { return str_split__(s, sep, -1); }

// strings.Fields
List *str_split(Str *s) {
    List *l = list_new(0, 8, SCAN);
    i64 start = -1;
    i32 r;
    for (i64 i = 0; i < s->len;) {
        i64 w = decode(s->p + i, s->len - i, &r);
        if (is_space(r)) {
            if (start >= 0) list_push(l, (u64)slice(s, start, i));
            start = -1;
        } else if (start < 0) {
            start = i;
        }
        i += w;
    }
    if (start >= 0) list_push(l, (u64)slice(s, start, s->len));
    return l;
}

// A line ends with \n, \r\n or \r.
List *str_splitlines(Str *s) {
    List *l = list_new(0, 8, SCAN);
    for (i64 at = 0; at < s->len;) {
        i64 i = at;
        while (i < s->len && s->p[i] != '\n' && s->p[i] != '\r') i++;
        list_push(l, (u64)slice(s, at, i));
        if (i == s->len) break;
        if (s->p[i] == '\r' && i + 1 < s->len && s->p[i + 1] == '\n') i++;
        at = i + 1;
    }
    return l;
}

// --- stripping ---

static i64 left_space(Str *s) {
    i64 i = 0;
    i32 r;
    while (i < s->len) {
        i64 w = decode(s->p + i, s->len - i, &r);
        if (!is_space(r)) break;
        i += w;
    }
    return i;
}

static i64 right_space(Str *s, i64 lo) { // the end after trimming white space from s[lo:]
    i64 n = s->len;
    i32 r;
    while (n > lo) {
        i64 w = decode_last(s->p + lo, n - lo, &r);
        if (!is_space(r)) break;
        n -= w;
    }
    return n;
}

Str *str_strip(Str *s) {
    i64 a = left_space(s);
    return slice(s, a, right_space(s, a));
}
Str *str_lstrip(Str *s) { return slice(s, left_space(s), s->len); }
Str *str_rstrip(Str *s) { return slice(s, 0, right_space(s, 0)); }

// strings.ContainsRune(cutset, r) for a decoded r
static int in_cutset(Str *c, i32 r) {
    if (r == RUNE_ERROR) {
        i32 x;
        for (i64 i = 0; i < c->len;) {
            i += decode(c->p + i, c->len - i, &x);
            if (x == RUNE_ERROR) return 1;
        }
        return 0;
    }
    u8 b[4];
    i64 w = encode(r, b);
    return index_of(c->p, c->len, b, w) >= 0;
}

static i64 left_cut(Str *s, Str *c) {
    i64 i = 0;
    i32 r;
    while (i < s->len) {
        i64 w = decode(s->p + i, s->len - i, &r);
        if (!in_cutset(c, r)) break;
        i += w;
    }
    return i;
}

static i64 right_cut(Str *s, i64 lo, Str *c) {
    i64 n = s->len;
    i32 r;
    while (n > lo) {
        i64 w = decode_last(s->p + lo, n - lo, &r);
        if (!in_cutset(c, r)) break;
        n -= w;
    }
    return n;
}

Str *str_strip_(Str *s, Str *c) {
    if (s->len == 0 || c->len == 0) return s;
    i64 b = right_cut(s, 0, c);
    Str *t = slice(s, 0, b);
    return slice(t, left_cut(t, c), b);
}

Str *str_lstrip_(Str *s, Str *c) {
    if (s->len == 0 || c->len == 0) return s;
    return slice(s, left_cut(s, c), s->len);
}

Str *str_rstrip_(Str *s, Str *c) {
    if (s->len == 0 || c->len == 0) return s;
    return slice(s, 0, right_cut(s, 0, c));
}

// --- classes ---

// bytes_ is the reverse of str_bytes: a str of exactly these bytes, which need not be UTF-8.
Str *bytes_(List *xs) {
    u8 *b;
    Str *s = str_buf(xs->len, &b);
    for (i64 i = 0; i < xs->len; i++) {
        i64 x = ((i64 *)xs->data)[i];
        if (x < 0 || x > 255) failf("bytes: %d is not a byte (0..255)", x);
        b[i] = (u8)x;
    }
    return s;
}

List *str_bytes(Str *s) {
    List *l = list_new(s->len, 8, ATOMIC);
    i64 *a = l->data;
    for (i64 i = 0; i < s->len; i++) a[i] = s->p[i];
    return l;
}

static int is_lower(u8 c) { return c >= 'a' && c <= 'z'; }
static int is_upper(u8 c) { return c >= 'A' && c <= 'Z'; }
static int is_dig(u8 c) { return c >= '0' && c <= '9'; }

#define ALL_BYTES(s, cond)                                                                                    \
    do {                                                                                                      \
        for (i64 i_ = 0; i_ < (s)->len; i_++) {                                                               \
            u8 c = (s)->p[i_];                                                                                \
            if (!(cond)) return 0;                                                                            \
        }                                                                                                     \
        return (s)->len != 0;                                                                                 \
    } while (0)

i64 str_isdigit(Str *s) { ALL_BYTES(s, is_dig(c)); }
i64 str_isalpha(Str *s) { ALL_BYTES(s, is_lower(c) || is_upper(c)); }
i64 str_isalnum(Str *s) { ALL_BYTES(s, is_lower(c) || is_upper(c) || is_dig(c)); }
i64 str_isspace(Str *s) { ALL_BYTES(s, c == ' ' || (c >= 9 && c <= 13)); }

// Bytes below 128 are always whole characters, so looking at bytes is looking at characters.
static int has_byte(Str *s, int (*f)(u8)) {
    for (i64 i = 0; i < s->len; i++)
        if (f(s->p[i])) return 1;
    return 0;
}

i64 str_isupper(Str *s) { return has_byte(s, is_upper) && !has_byte(s, is_lower); }
i64 str_islower(Str *s) { return has_byte(s, is_lower) && !has_byte(s, is_upper); }

// --- padding ---

static Str *pad3(i64 left, Str *fill, Str *s, i64 right) {
    i64 a = repeat_len(fill->len, left), b = repeat_len(fill->len, right);
    if (a == 0 && b == 0) return s;
    u8 *q;
    Str *r = str_buf(a + s->len + b, &q);
    q = put_repeat(q, fill, left);
    memcpy(q, s->p, s->len);
    put_repeat(q + s->len, fill, right);
    return r;
}

Str *rt_pad(Str *s, Str *fill, i64 align, i64 width) {
    i64 n = (i64)((u64)width - (u64)rt_runecount(s));
    if (n <= 0) return s;
    if (align == '<') return pad3(0, fill, s, n);
    if (align == '^') return pad3(n / 2, fill, s, n - n / 2);
    return pad3(n, fill, s, 0);
}

static Str *space(void) { return view((const u8 *)" ", 1); }

Str *str_ljust(Str *s, i64 n) { return rt_pad(s, space(), '<', n); }
Str *str_rjust(Str *s, i64 n) { return rt_pad(s, space(), '>', n); }
Str *str_center(Str *s, i64 n) { return str_center_(s, n, space()); }
Str *str_ljust_(Str *s, i64 n, Str *f) { return rt_pad(s, f, '<', n); }
Str *str_rjust_(Str *s, i64 n, Str *f) { return rt_pad(s, f, '>', n); }

// center puts the extra space on the left when the width is odd, as Python does.
Str *str_center_(Str *s, i64 w, Str *f) {
    i64 n = (i64)((u64)w - (u64)rt_runecount(s));
    if (n <= 0) return s;
    i64 left = n / 2 + (n & w & 1);
    return pad3(left, f, s, n - left);
}

Str *str_zfill(Str *s, i64 n) {
    Str *zero = view((const u8 *)"0", 1);
    if (s->len && (s->p[0] == '-' || s->p[0] == '+'))
        return rt_cat(slice(s, 0, 1), rt_pad(slice(s, 1, s->len), zero, '>', (i64)((u64)n - 1)));
    return rt_pad(s, zero, '>', n);
}

// --- characters and numbers ---

i64 ord(Str *s) {
    if (s->len == 1) return s->p[0];
    i32 r = 0;
    i64 n = s->len ? decode(s->p, s->len, &r) : 0;
    if (n == 0 || n != s->len) failf("ord needs exactly one character, got %s", quote(s));
    return r;
}

Str *chr(i64 n) {
    if (n < 0 || n > 0x10FFFF) failf("chr: %d is not a code point", n);
    u8 b[4];
    i64 w = encode((i32)n, b);
    return str_new(b, w);
}

static Str *base_text(i64 n, u64 base, const char *prefix) {
    u64 u = n < 0 ? 0 - (u64)n : (u64)n;
    u8 b[72];
    i64 i = sizeof b;
    do {
        b[--i] = (u8)hexdig[u % base];
        u /= base;
    } while (u);
    b[--i] = (u8)prefix[1];
    b[--i] = (u8)prefix[0];
    if (n < 0) b[--i] = '-';
    return str_new(b + i, sizeof b - i);
}

Str *hex(i64 n) { return base_text(n, 16, "0x"); }
Str *bin(i64 n) { return base_text(n, 2, "0b"); }
Str *oct(i64 n) { return base_text(n, 8, "0o"); }

// strconv.ParseInt(s, base, 64) for 2 <= base <= 36: 1 and *out, or 0 on any error.
static int parse_int64(const u8 *p, i64 n, i64 base, i64 *out) {
    if (n == 0) return 0;
    int neg = 0;
    if (p[0] == '+' || p[0] == '-') {
        neg = p[0] == '-';
        p++;
        n--;
    }
    if (n == 0) return 0;
    u64 cutoff = (u64)-1 / (u64)base + 1, v = 0;
    for (i64 i = 0; i < n; i++) {
        u8 c = p[i], l = c | 0x20;
        u64 d;
        if (c >= '0' && c <= '9') d = c - '0';
        else if (l >= 'a' && l <= 'z') d = l - 'a' + 10;
        else return 0;
        if (d >= (u64)base || v >= cutoff) return 0;
        v *= (u64)base;
        if (v + d < v) return 0;
        v += d;
    }
    if (!neg && v >= (u64)1 << 63) return 0;
    if (neg && v > (u64)1 << 63) return 0;
    *out = neg ? (i64)(0 - v) : (i64)v;
    return 1;
}

// rt.go's parseInt
static int parse_int_base(Str *s0, i64 base, i64 *out) {
    Str *s = str_strip(s0);
    if (base < 2 || base > 36) failc("the base must be from 2 to 36");
    const u8 *p = s->p;
    i64 n = s->len;
    char letter = base == 16 ? 'x' : base == 2 ? 'b' : base == 8 ? 'o' : 0;
    if (letter && n >= 2 && p[0] == '0' && (p[1] | 0x20) == letter) p += 2, n -= 2;
    return parse_int64(p, n, base, out);
}

// whether new(Big).SetString(t, base) would succeed
static int big_syntax(Str *t, i64 base) {
    i64 i = 0;
    if (t->len && (t->p[0] == '+' || t->p[0] == '-')) i = 1;
    if (i == t->len) return 0;
    for (; i < t->len; i++) {
        u8 c = t->p[i], l = c | 0x20;
        i64 d = c >= '0' && c <= '9' ? c - '0' : l >= 'a' && l <= 'z' ? l - 'a' + 10 : 99;
        if (d >= base) return 0;
    }
    return 1;
}

static bool has_underscore(Str *s) {
    for (i64 i = 0; i < s->len; i++)
        if (s->p[i] == '_') return true;
    return false;
}

i64 intBase(Str *s, i64 base) {
    i64 n;
    Str *plain = uni_plain_digits(str_strip(s));
    if (!parse_int_base(plain, base, &n)) {
        Str *t = str_strip(s);
        if (big_syntax(plain, base) && !has_underscore(plain)) failf("%s does not fit in an int (use big)", t);
        failf("invalid number for int: %s", quote(s));
    }
    return n;
}

// strconv.Atoi(s) succeeds only where intBase(s, 10) gives the same number.
i64 strToInt(Str *s) { return intBase(s, 10); }
i64 strToIntBase(Str *s) { return intBase(s, 10); }

void *parse_int(Str *s) {
    i64 n;
    return parse_int_base(uni_plain_digits(str_strip(s)), 10, &n) ? rt_box((u64)n) : 0;
}

static int parse_float_(Str *s0, f64 *out) {
    Str *s = str_strip(s0);
    i64 e = rt_parse_float(s->p, s->len, out);
    if (e == 2) return 0; // 1 is out of range: *out is then infinite
    for (i64 i = 0; i < s->len; i++) {
        u8 c = s->p[i];
        if (c == '_' || c == 'x' || c == 'X' || c == 'p' || c == 'P') return 0;
    }
    return 1;
}

f64 strToFloat(Str *s) {
    f64 f;
    if (!parse_float_(uni_plain_digits(str_strip(s)), &f)) failf("invalid number for float: %s", quote(s));
    return f;
}

void *parse_float(Str *s) {
    f64 f;
    if (!parse_float_(uni_plain_digits(str_strip(s)), &f)) return 0;
    u64 u;
    memcpy(&u, &f, 8);
    return rt_box(u);
}
