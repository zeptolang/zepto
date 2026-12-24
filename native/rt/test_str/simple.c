// The functions of strings.c and str.c that look at 16 bytes at a time, against simple slow ones that look at one byte
// or one character: millions of random texts, most of them as long as a vector or two, with one byte more or less.
// Every text ends right before a page that cannot be read, or begins right behind one: a byte too much is a crash.
//   simple [CASES] [SEED]     run by simple.sh; the last line is SIMPLE OK or SIMPLE FAILED
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "../strings.c"
#include "../str.c"

static u64 heap[1 << 20], used; // one case at a time
// What the runtime keeps beyond a request: never given back, and all of it hangs together, so that it is no leak.
static u64 lasted, lasted_most = ~0ull;
static void *lasting(u64 size) {
    static void **last;
    lasted += size;
    if (lasted > lasted_most) fprintf(stderr, "a text that grows takes too much memory\n"), exit(1); // see costs
    void **p = calloc(1, size + 16);
    if (!p) abort();
    p[0] = last, last = p;
    return p + 2;
}
static void *blocks[4000]; // blocks of their own for texts that grow: a byte too much is found by the sanitizer
static i64 nblocks = -1;
static i64 fail_at = -1; // so many allocations from now there is no memory
static jmp_buf no_memory;
#include "no_places.h"
bool rt_arena_on = true; // the heap above is one of a request: what lives longer must not lie there
void *rt_alloc(u64 size, int kind) {
    (void)kind;
    if (fail_at >= 0 && fail_at-- == 0) longjmp(no_memory, 1);
    if (!rt_arena_on) return lasting(size);
    if (nblocks >= 0) {
        if (nblocks == 4000) abort();
        return blocks[nblocks++] = calloc(1, size ? size : 1);
    }
    u64 *p = heap + used;
    used += (size + 7) / 8 + 1;
    if (used > sizeof heap / 8) fprintf(stderr, "the heap of the test is full\n"), abort();
    memset(p, 0, size);
    return p;
}
List *list_new(i64 len, i64 esz, int kind) {
    List *l = rt_alloc(sizeof(List), SCAN);
    l->len = l->cap = len, l->esz = esz, l->kind = kind;
    if (len > 0) l->data = rt_alloc((u64)(len * esz), kind);
    return l;
}
void list_push(List *l, u64 w) {
    if (l->len == l->cap) {
        i64 c = l->cap ? l->cap * 2 : 8;
        u64 *d = rt_alloc((u64)c * 8, SCAN);
        memcpy(d, l->data, (size_t)l->len * 8);
        l->data = d, l->cap = c;
    }
    ((u64 *)l->data)[l->len++] = w;
}
void *rt_box(u64 w) { u64 *b = rt_alloc(8, SCAN); *b = w; return b; }
static jmp_buf failed;
_Noreturn void fail(Str *m) { (void)m; longjmp(failed, 1); }
_Noreturn void failc(const char *m) { (void)m; longjmp(failed, 1); }
static bool catching;
static jmp_buf caught;
_Noreturn void failf(const char *f, ...) { (void)f; longjmp(catching ? caught : failed, 1); }
_Noreturn void overflow(void) { longjmp(failed, 1); }
Str *rt_sprintf(const char *f, ...) { (void)f; abort(); }

static bool refused;
static i64 shorts;

static u64 rs;
static u64 rnd(u64 n) { rs ^= rs << 13, rs ^= rs >> 7, rs ^= rs << 17; return (rs >> 11) % n; }

// --- texts ---
#define MOST 700
static u8 *wall[4]; // the page behind each of these cannot be read, nor the one before the place wall[i] - ROOM
static i64 room;
static void walls(void) {
    i64 pg = sysconf(_SC_PAGESIZE);
    room = pg;
    for (int i = 0; i < 4; i++) {
        u8 *m = mmap(0, (size_t)pg * 3, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
        if (m == MAP_FAILED || mprotect(m + pg, (size_t)pg, PROT_READ | PROT_WRITE)) abort();
        wall[i] = m + 2 * pg;
    }
}
static i64 a_length(void) {
    static const i64 near[] = {0, 1, 2, 3, 4, 7, 8, 9, 12, 15, 16, 17, 23, 24, 31, 32, 33, 47, 48, 49, 63, 64, 65, 80, 127, 128, 129, 255, 256, 257};
    switch (rnd(8)) {
    case 0: return (i64)rnd(MOST);
    case 1: return (i64)rnd(140);
    case 2: case 3: return near[rnd(30)];
    default: return (i64)rnd(40);
    }
}
static const char *wide[] = {"\xC2\xA0", "\xC2\x85", "\xE1\x9A\x80", "\xE2\x80\x83", "\xE2\x80\xA8", "\xE2\x80\xAF", "\xE2\x81\x9F", "\xE3\x80\x80", // white space
    "\xE2\x80\x8B", "\xD0\x96", "\xD0\xB6", "\xD1\x8F", "\xC3\x9F", "\xC4\xB0", "\xE2\x82\xAC", "\xE1\xBA\x9E", "\xE1\x83\x90", "\xEA\x99\x80", "\xF0\x9F\x98\x80", "\xF0\x90\x90\x80", "\xF4\x8F\xBF\xBF",
    "\xC2", "\xE2\x80", "\xE2", "\xF0\x9F\x98", "\x80", "\xBF", "\xC0\x80", "\xED\xA0\x80", "\xF4\x90\x80\x80", "\xFF", "\xE0\x9F\xBF", "\xF5\x80\x80\x80"}; // broken ones from \xC2 on
static i64 fill(u8 *t, i64 n) {
    int how = (int)rnd(9);
    static const char *few[] = {"ab", " a", " \t\nx", "aA ", ",a", "\r\nx", "zZaA@[`{", "0123456789"};
    const char *set = few[rnd(8)];
    u64 k = strlen(set);
    for (i64 i = 0; i < n;) {
        const char *w = 0;
        if (how == 4 && rnd(3) == 0) w = wide[rnd(33)];
        if (how == 5) w = wide[rnd(33)];
        if (how == 6 && rnd(20) == 0) w = wide[rnd(33)];
        if (how == 7) w = rnd(6) ? wide[9 + rnd(3)] : " ";
        if (how == 8) w = wide[rnd(21)];
        if (w) {
            for (; *w && i < n; w++) t[i++] = (u8)*w;
        } else if (how == 0 || (how == 3 && rnd(4) == 0)) t[i++] = (u8)(rnd(2) ? 32 + rnd(95) : rnd(128));
        else t[i++] = (u8)set[how == 3 && rnd(12) ? 0 : rnd(k)];
    }
    return n;
}
// Text i, with n bytes, at one of the two walls.
static Str *text(Str *h, int i, i64 n) {
    u8 *p = rnd(4) ? wall[i] - n : wall[i] - room + rnd(2) * rnd(16);
    fill(p, n);
    *h = (Str){n, p};
    return h;
}

// --- the slow ones ---
static i64 slow_find(Str *s, Str *x, i64 from) {
    for (i64 i = from; i + x->len <= s->len; i++) {
        i64 k = 0;
        while (k < x->len && s->p[i + k] == x->p[k]) k++;
        if (k == x->len) return i;
    }
    return -1;
}
static i64 slow_rfind(Str *s, Str *x) {
    i64 r = -1;
    for (i64 at = 0; at + x->len <= s->len; at++) {
        i64 k = 0;
        while (k < x->len && s->p[at + k] == x->p[k]) k++;
        if (k == x->len) r = at;
    }
    return r;
}
static i64 slow_runes(Str *s) {
    i64 k = 0;
    i32 r;
    for (i64 i = 0; i < s->len; k++) i += decode(s->p + i, s->len - i, &r);
    return k;
}
static i64 slow_cmp(Str *a, Str *b) {
    for (i64 i = 0; i < a->len && i < b->len; i++)
        if (a->p[i] != b->p[i]) return a->p[i] < b->p[i] ? -1 : 1;
    return a->len < b->len ? -1 : a->len > b->len;
}

static i64 cases, bad;
static const char *what;
static void show(Str *s) {
    printf("  %lld bytes:", (long long)s->len);
    for (i64 i = 0; i < s->len; i++) printf(s->p[i] > 32 && s->p[i] < 127 ? "%c" : "\\x%02X", s->p[i]);
    printf("\n");
}
static void check(bool ok, Str *s, Str *x) {
    cases++;
    if (ok) return;
    if (bad++ > 20) return;
    printf("WRONG: %s\n", what);
    show(s);
    if (x) show(x);
}
static bool is(Str *a, const u8 *p, i64 n) { return a->len == n && memcmp(a->p, p, (size_t)n) == 0; }
static Str *at(List *l, i64 i) { return i < l->len ? ((Str **)l->data)[i] : 0; }

// The pieces of l, but in the parts that a loop takes: words, lines, or what x divides.
static bool same_parts(Str *s, Str *x, bool lines, List *l) {
    i64 at = 0, k = 0;
    do {
        List *part = x ? str_split_part_(s, x, &at) : lines ? str_splitlines_part(s, &at) : str_split_part(s, &at);
        if (!part) return k == l->len;
        if (part->len < 1 || (part->len > 80 && s->len > 1024)) return false; // 64, and what the last 16 bytes hold
        for (i64 i = 0; i < part->len; i++, k++) {
            Str *a = ((Str **)part->data)[i], *b = k < l->len ? ((Str **)l->data)[k] : 0;
            if (!b || !is(a, b->p, b->len)) return false;
        }
    } while (at >= 0);
    return at < 0 && k == l->len;
}

// The character at a random byte of s, as a number and as a text.
static i64 a_char(Str *s, Str *t) {
    i64 i = (i64)rnd((u64)s->len), c = s->p[i], w = 1;
    if (c >= 128) {
        i32 r;
        c = strCharAt(s, i), w = c >> 32, c &= 0xFFFFFFFF;
        what = "length of a character", check(w == decode(s->p + i, s->len - i, &r), s, 0);
    }
    *t = (Str){w, s->p + i};
    what = "text of a character", check(is(char_str(c), t->p, w), s, 0);
    return c;
}

// Long texts: counting in blocks, lists in chunks, loops in parts.
static void longer(void) {
    static u8 b[40000];
    Str hs = {(i64)rnd(rnd(3) ? sizeof b : 9000), b}, *s = &hs, hx;
    fill(b, s->len);
    for (i64 i = 0, k = (i64)rnd(400); i < k; i++) if (s->len) b[rnd((u64)s->len)] = (u8)" ,\n\r\t"[rnd(5)];
    u8 *q = wall[1] - 2;
    q[0] = (u8)" ,\n\r\t"[rnd(5)], q[1] = rnd(2) ? ' ' : q[0];
    i64 m = 1 + (i64)rnd(2), k = 0;
    hx = (Str){m, q};
    for (i64 i = 0; (i = slow_find(s, &hx, i)) >= 0; i += m) k++;
    what = "count in a long text", check(str_count(s, &hx) == k, &hx, 0);
    List *l = str_split_(s, &hx);
    what = "split of a long text", check(l->len == k + 1 && same_parts(s, &hx, false, l), &hx, 0);
    what = "words of a long text", check(same_parts(s, 0, false, str_split(s)), &hx, 0);
    what = "lines of a long text", check(same_parts(s, 0, true, str_splitlines(s)), &hx, 0);
    used = 0;
}

// Texts of nothing but separators, one piece per byte, around the lengths where a loop gets other parts.
static void only_separators(void) {
    static u8 b[20000];
    static const i64 around[] = {16, 64, PART_ALL, 1024, 4096, 8192};
    for (int k = 0; k < 18; k++) {
        Str hs = {around[k / 3] + k % 3 - 1, b}, one = {1, b}, *s = &hs;
        memset(b, k < 9 ? ',' : '\n', sizeof b);
        List *l = str_split_(s, &one);
        what = "split of separators", check(l->len == s->len + 1 && same_parts(s, &one, false, l), &one, 0);
        what = "lines of line ends", check(same_parts(s, 0, true, str_splitlines(s)), &one, 0);
        memset(b, ' ', sizeof b), b[s->len / 2] = 'x', b[s->len - 1] = 'y';
        what = "words of blanks", check(same_parts(s, 0, false, str_split(s)), &one, 0);
        for (i64 i = 0; i < s->len; i += 2) b[i] = 'x';
        what = "words of one letter", check(same_parts(s, 0, false, str_split(s)), &one, 0);
        used = 0;
    }
}

// y in s.lower(), without that text. low is the text; x is looked for as well, whatever it is.
static void in_lower(Str *s, Str *low, Str *x) {
    what = "in small letters", check(strHasLower(s, x) == (slow_find(low, x, 0) >= 0), s, x);
    i64 m = rnd(3) ? (i64)rnd(9) : a_length(), n = low->len;
    if (m > n) m = n;
    // A piece of it, most often its end, and the same with one byte changed, or with a large letter: that is never there.
    u8 *q = rnd(3) ? wall[2] - m : wall[2] - room;
    memcpy(q, low->p + (rnd(3) ? (i64)rnd((u64)(n - m) + 1) : n - m), (size_t)m);
    Str y = {m, q};
    what = "a piece in small letters", check(strHasLower(s, &y) == 1, s, &y);
    if (m == 0) return;
    u8 *c = q + rnd((u64)m), was = *c;
    *c ^= (u8)(1u << rnd(8));
    what = "a piece with another byte in small letters", check(strHasLower(s, &y) == (slow_find(low, &y, 0) >= 0), s, &y);
    if (was < 'a' || was > 'z') return;
    *c = (u8)(was - 32);
    what = "a large letter in small letters", check(strHasLower(s, &y) == 0, s, &y);
}

static void one(void) {
    Str hs, hx, *s = text(&hs, 0, a_length()), *x = &hx;
    const u8 *p = s->p;
    i64 n = s->len;
    i32 r;
    // what is looked for: a piece of s, a piece with one byte changed, or any short text
    i64 m = rnd(3) ? (i64)rnd(5) : a_length();
    if (rnd(4) && n) {
        if (m > n) m = n;
        i64 a = (i64)rnd((u64)(n - m) + 1);
        u8 *q = rnd(2) ? wall[1] - m : wall[1] - room;
        memcpy(q, p + a, (size_t)m);
        if (rnd(3) == 0 && m) q[rnd((u64)m)] ^= 1;
        hx = (Str){m, q};
    } else text(&hx, 1, m > 40 ? 40 : m);
    i64 f = slow_find(s, x, 0);
    what = "find", check(str_find(s, x) == f, s, x);
    what = "in", check(strHas(s, x) == (f >= 0), s, x);
    what = "rfind", check(str_rfind(s, x) == slow_rfind(s, x), s, x);
    i64 k = 0;
    if (x->len) for (i64 i = 0; (i = slow_find(s, x, i)) >= 0; i += x->len) k++;
    else k = slow_runes(s) + 1;
    what = "count", check(str_count(s, x) == k, s, x);
    if (n && x->len) {
        i64 from = (i64)rnd((u64)n + 1);
        if ((p[from == n ? 0 : from] & 0xC0) != 0x80) what = "find from", check(str_find_(s, x, from) == slow_find(s, x, from), s, x);
    }
    what = "len", check(rt_runecount(s) == slow_runes(s), s, 0);
    // comparisons
    i64 c = slow_cmp(s, x);
    what = "==", check(strEq(s, x) == (c == 0) && strEq(x, s) == (c == 0), s, x);
    what = "<", check(strCmp(s, x) == c && strCmp(x, s) == -c, s, x);
    what = "startswith", check(str_startswith(s, x) == (x->len <= n && memcmp(p, x->p, (size_t)x->len) == 0), s, x);
    what = "endswith", check(str_endswith(s, x) == (x->len <= n && memcmp(p + n - x->len, x->p, (size_t)x->len) == 0), s, x);
    {
        Str y = {n, n ? memcpy(wall[2] - n, p, (size_t)n) : wall[2]};
        what = "== of the same", check(strEq(s, &y) == 1 && strCmp(s, &y) == 0, s, 0);
        if (n) {
            i64 d = (i64)rnd((u64)n);
            u8 *q = wall[2] - n + d;
            *q ^= (u8)(1 << rnd(8));
            what = "== with one byte changed", check(strEq(s, &y) == 0 && strCmp(s, &y) == (p[d] < *q ? -1 : 1), s, &y);
        }
    }
    // split at a text, with and without a limit
    i64 lim = rnd(2) ? (i64)1 << 60 : (i64)rnd(100);
    if (x->len) {
        List *l = lim > 100 ? str_split_(s, x) : str_split__(s, x, lim);
        i64 a = 0, i = 0;
        bool ok = true;
        for (;; i++) {
            i64 e = i < lim ? slow_find(s, x, a) : -1;
            Str *y = at(l, i);
            ok = ok && y && is(y, p + a, (e < 0 ? n : e) - a);
            if (e < 0) break;
            a = e + x->len;
        }
        what = "split at a text", check(ok && l->len == i + 1, s, x);
        if (lim > 100) what = "split at a text in parts", check(same_parts(s, x, false, l), s, x);
        // replace
        static u8 want[MOST * 24];
        Str hy, *y = text(&hy, 3, (i64)rnd(20));
        i64 w = 0, t = lim > 100 ? -1 : lim, done = 0;
        a = 0;
        for (i64 e; (t < 0 || done < t) && (e = slow_find(s, x, a)) >= 0; done++) {
            memcpy(want + w, p + a, (size_t)(e - a)), w += e - a;
            memcpy(want + w, y->p, (size_t)y->len), w += y->len;
            a = e + x->len;
        }
        memcpy(want + w, p + a, (size_t)(n - a)), w += n - a;
        what = "replace", check(is(str_replace_(s, x, y, t), want, w), s, x);
    }
    // words
    {
        List *l = str_split(s);
        i64 i = 0, a = 0;
        bool ok = true;
        while (a < n) {
            i64 w = decode(p + a, n - a, &r), e = a;
            if (is_space(r)) { a += w; continue; }
            while (e < n && (w = decode(p + e, n - e, &r), !is_space(r))) e += w;
            Str *y = at(l, i++);
            ok = ok && y && is(y, p + a, e - a);
            a = e;
        }
        what = "words", check(ok && l->len == i, s, 0);
        what = "words in parts", check(same_parts(s, 0, false, l), s, 0);
        i64 b = 0, e = n; // strip
        while (b < n && (a = decode(p + b, n - b, &r), is_space(r))) b += a;
        while (e > b && (a = decode_last(p + b, e - b, &r), is_space(r))) e -= a;
        what = "strip", check(is(str_strip(s), p + b, e - b), s, 0);
    }
    // lines
    {
        List *l = str_splitlines(s);
        i64 i = 0, a = 0, pos = 0;
        bool ok = true;
        while (a < n) {
            i64 e = a;
            while (e < n && p[e] != '\n' && p[e] != '\r') e++;
            Str *y = at(l, i++), *z = str_next_line(s, &pos);
            ok = ok && y && z && is(y, p + a, e - a) && is(z, p + a, e - a);
            a = e + 1 < n && p[e] == '\r' && p[e + 1] == '\n' ? e + 2 : e + 1;
        }
        what = "lines", check(ok && l->len == i && !str_next_line(s, &pos), s, 0);
        what = "lines in parts", check(same_parts(s, 0, true, l), s, 0);
    }
    if (n && x->len) {
        Str ha, hb;
        i64 a = a_char(s, &ha), b = a_char(x, &hb), o = charCmp(a, b);
        what = "order of characters", check((o > 0) - (o < 0) == slow_cmp(&ha, &hb), &ha, &hb);
    }
    // upper and lower
    for (int up = 0; up < 2; up++) {
        static u8 want[MOST * 4];
        i64 w = 0;
        for (i64 i = 0; i < n;) {
            i += decode(p + i, n - i, &r);
            w += encode(up ? to_upper(r) : to_lower(r), want + w);
        }
        what = up ? "upper" : "lower", check(is(up ? str_upper(s) : str_lower(s), want, w), s, 0);
        if (!up) in_lower(s, &(Str){w, want}, x);
    }
    // bytes and back
    {
        List *l = str_bytes(s);
        bool ok = l->len == n;
        for (i64 i = 0; ok && i < n; i++) ok = ((i64 *)l->data)[i] == p[i];
        what = "bytes", check(ok, s, 0);
        what = "bytes()", check(is(bytes_(l), p, n), s, 0);
        if (n) {
            i64 d = (i64)rnd((u64)n);
            ((i64 *)l->data)[d] = rnd(2) ? 256 + (i64)rnd(1000) : -1 - (i64)(rnd(3) << 40);
            refused = false, catching = true;
            if (!setjmp(caught)) bytes_(l); else refused = true;
            catching = false;
            what = "bytes() refuses", check(refused, s, 0);
        }
    }
    used = 0;
}
// int() and float() of short texts of digits, signs and points
static void number(void) {
    i64 n = (i64)rnd(24);
    u8 *b = rnd(2) ? wall[0] - n : wall[0] - room;
    u64 odd = rnd(3) ? 60 : 6;
    for (i64 i = 0; i < n; i++) b[i] = rnd(odd) ? (u8)('0' + rnd(10)) : (u8)"+-/:. _e0"[rnd(9)];
    if (n && rnd(3) == 0) b[0] = "+-"[rnd(2)];
    if (n > 1 && rnd(2)) b[rnd((u64)n)] = '.';
    Str hs = {n, b}, *s = &hs;
    i64 want = 0, got = 0, i = n && (b[0] == '-' || b[0] == '+');
    bool good = n - i > 0 && n - i <= 18;
    for (; good && i < n; i++) good = b[i] >= '0' && b[i] <= '9', want = want * 10 + (b[i] - '0');
    if (n && b[0] == '-') want = -want;
    what = "int", check(fast_dec(b, n, &got) == good && (!good || got == want), s, 0);
    f64 f = 1, g = 2;
    i64 e = rt_parse_float(b, n, &f);
    if (rt_short_float(b, n, &g)) what = "float", check(e == 0 && memcmp(&f, &g, 8) == 0, s, 0), shorts++;
    used = 0;
}
// Two variables that grow, one of them also through s + x, against plain buffers; the texts that they gave stay as they were.
static void grows(void) {
    enum { KEEP = 60 };
    static u8 want[2][1 << 18];
    static Str *kept[KEEP];
    static u8 *copy[KEEP];
    static i64 n[2], nkept;
    i64 long_one = rnd(3) == 0;
    n[0] = n[1] = nkept = 0;
    struct { u64 before; Growing g; u64 after; } two[2] = {{.before = 7, .after = 9}, {.before = 7, .after = 9}};
    Growing *g[2] = {&two[0].g, &two[1].g};
    nblocks = 0;
    grow_new(g[0]), grow_new(g[1]);
    u8 b[1200];
    for (i64 step = rnd(200); step >= 0; step--) {
        int k = (int)rnd(2);
        Growing *v = g[k];
        i64 m = rnd(3) ? (i64)rnd(12) : (i64)rnd(long_one ? 1200 : 90);
        for (i64 i = 0; i < m; i++) b[i] = (u8)('a' + rnd(26));
        Str x = {m, b};
        if (n[k] + m > (1 << 18) - 8) m = 0, n[k] = 0, grow_clear(v);
        if (setjmp(no_memory)) { // the variable and the texts are as before
            what = "no memory", check(grow_len(v) == n[k], &x, 0);
            Str *s = grow_text(v);
            check(is(s, want[k], n[k]), &x, 0);
            continue;
        }
        fail_at = rnd(6) == 0 ? rnd(3) : -1;
        switch (rnd(14)) {
        case 12: case 13: { // the parts of b, one of them perhaps long, one perhaps the value itself
            i64 c = rnd(m + 1), old = n[k];
            Str *ps[4] = {str_new(b, c), str_new(b + c, m - c), 0, 0};
            i64 np = 2;
            if (rnd(4) == 0 && 2 * n[k] + m < (1 << 18) - 8) ps[np++] = grow_text(v);
            grow_parts(v, ps, np), memcpy(want[k] + old, b, (size_t)m), n[k] += m;
            if (np == 3) memcpy(want[k] + n[k], want[k], (size_t)old), n[k] += old;
            break;
        }
        case 0: grow_clear(v), n[k] = 0; break;
        case 1: grow_new(v), n[k] = 0; break;
        case 2: { // a text of its own
            Str *s = str_new(b, m);
            grow_set(v, s), memcpy(want[k], b, (size_t)m), n[k] = m;
            break;
        }
        case 3: { // v = v + x by a function, or the value of the other one
            if (rnd(2)) grow_set(v, strCat(grow_text(v), str_new(b, m))), memcpy(want[k] + n[k], b, (size_t)m), n[k] += m;
            else grow_set(v, grow_text(g[!k])), memcpy(want[k], want[!k], (size_t)n[!k]), n[k] = n[!k];
            break;
        }
        case 4: strCat(grow_text(v), str_new((const u8 *)"other", 5)); break; // takes the room behind it
        case 5: case 6: {
            i64 w = m > 8 ? 8 : m;
            u64 word = 0;
            memcpy(&word, b, (size_t)w);
            grow_word(v, word, w), memcpy(want[k] + n[k], b, (size_t)w), n[k] += w;
            break;
        }
        case 7: case 8: {
            static const u32 cs[] = {'a', 0, 255, 0xC3A9, 0xE697A5, 0xF09F9880, 0xFFFFFFFF};
            u32 c = cs[rnd(7)];
            grow_char(v, c == 0xFFFFFFFF ? -1 : (i64)c);
            for (int i = 24; i >= 0; i -= 8)
                if (c != 0xFFFFFFFF && (c >> i || i == 0)) want[k][n[k]++] = (u8)(c >> i);
            break;
        }
        default: grow_add(v, str_new(b, m)), memcpy(want[k] + n[k], b, (size_t)m), n[k] += m;
        }
        fail_at = -1;
        what = "beside a Growing", check(two[k].before == 7 && two[k].after == 9, &x, 0);
        what = "grow_len", check(grow_len(v) == n[k], &x, 0);
        for (int i = 0; i < NCAT; i++) {
            what = "a free buffer costs nothing", check((cat_p[i] == 0) == (cat_worth[i] == 0), &x, 0);
            what = "one owner for a buffer", check(!cat_p[i] || (cat_p[i] != g[0]->p && cat_p[i] != g[1]->p), &x, 0);
            for (int j = 0; j < i; j++) what = "a buffer is there once", check(!cat_p[i] || cat_p[i] != cat_p[j], &x, 0);
        }
        if (rnd(4) == 0) {
            Str *s = grow_text(v);
            what = "grow_text", check(is(s, want[k], n[k]) && grow_text(v) == s, &x, 0);
            if (nkept < KEEP && n[k] < 20000) copy[nkept] = malloc((size_t)n[k] + 1), memcpy(copy[nkept], want[k], (size_t)n[k]), kept[nkept++] = s;
        }
    }
    for (i64 i = 0; i < nkept; i++) what = "a kept text", check(is(kept[i], copy[i], kept[i]->len), kept[i], 0), free(copy[i]);
    for (i64 i = 0; i < nblocks; i++) free(blocks[i]);
    nblocks = -1, rt_cat_forget(0, (u8 *)~0ull);
}

// Loops that must stay linear, by the bytes that they take: a copy at every step takes a hundred times as much.
static void cost(const char *name, u64 most) {
    if (lasted > most) printf("%s took %llu bytes instead of %llu\n", name, (unsigned long long)lasted, (unsigned long long)most), exit(1);
    lasted = 0;
}
static void costs(void) {
    Growing a, b;
    u8 bytes[300];
    memset(bytes, 'x', sizeof bytes);
    rt_arena_on = false, lasted = 0, lasted_most = 200 << 20;
    Str *half = str_new(bytes, 150), *few = str_new(bytes, 20), *one = str_new(bytes, 1), *page = few, *s = few;
    for (i64 i = 0; i < 5000; i++) { // nine texts of 450 bytes between two steps of a long one
        for (int k = 0; k < 9; k++) grow_new(&b), grow_add(&b, half), grow_add(&b, half), grow_add(&b, half), grow_text(&b);
        page = strCat(page, few);
    }
    cost("s + x beside short texts", 90 << 20);
    for (i64 i = 0; i < 5000; i++) { // and nine that are read twice: their buffers go where that of the long one is
        for (int k = 0; k < 9; k++) {
            grow_new(&b), grow_add(&b, half), grow_add(&b, half), grow_add(&b, half);
            grow_text(&b), grow_add(&b, one), grow_text(&b);
        }
        page = strCat(page, few);
    }
    cost("s + x beside short buffers", 60 << 20);
    for (i64 i = 0; i < 5000; i++) grow_new(&b), grow_set(&b, page), grow_add(&b, few), grow_add(&b, one), page = grow_text(&b);
    cost("a function that makes a page longer", 100 << 10);
    grow_new(&a), grow_set(&a, page);
    for (i64 i = 0; i < 5000; i++) { // save = s; s = ""; ...; s = save; s += t
        page = grow_text(&a), grow_clear(&a), grow_add(&a, few), grow_add(&a, one), s = grow_text(&a);
        grow_set(&a, page), grow_add(&a, s);
    }
    page = grow_text(&a);
    cost("a page that is put aside", 1 << 20);
    grow_new(&a);
    for (i64 i = 0; i < 5000; i++) grow_set(&a, strCat(grow_text(&a), few)), grow_add(&a, one); // s = f(s); s += x
    cost("s = f(s); s += x", 520 << 10);
    grow_clear(&a);
    for (i64 i = 0; i < 5000; i++) grow_add(&a, few), s = grow_text(&a); // read at every step
    cost("s += x; f(s)", 440 << 10);
    grow_clear(&a);
    for (i64 i = 0; i < 5000; i++) grow_clear(&a), grow_add(&a, half), grow_add(&a, half), grow_add(&a, half), s = grow_text(&a); // no new buffer for each
    cost("a buffer for all values", 2500 << 10);
    grow_new(&a), grow_new(&b), grow_add(&b, half);
    for (i64 i = 0; i < 5000; i++) { // the text itself again, and two variables that change places
        grow_add(&a, few), grow_set(&a, grow_text(&a)), grow_add(&a, few);
        Str *x = grow_text(&a), *y = grow_text(&b);
        grow_set(&a, y), grow_set(&b, x);
    }
    cost("s = s; a, b = b, a", 850 << 10);
    Str *t = 0;
    for (int many = 100; many >= 9; many -= 91) { // a longer value that is only counted, and a short one that stays: it holds no large buffer
        grow_new(&a);
        for (i64 i = 0; i < 500; i++) {
            grow_clear(&a);
            for (i64 k = 0; k < many; k++) grow_add(&a, half);
            check(grow_len(&a) == 150 * many, half, 0), grow_set(&a, strCat(half, half)), grow_add(&a, one), t = grow_text(&a);
            check(t->len == 301, t, 0);
        }
        cost(many == 100 ? "a short text in a large buffer" : "a short text in a longer buffer", 600 << 10);
    }
    t = empty();
    for (i64 i = 0; i < 1500; i++) grow_new(&a), grow_add(&a, t), grow_add(&a, one), grow_add(&a, one), t = grow_text(&a); // from hand to hand, from "" on
    cost("s = \"\"; s += page", 100 << 10);
    t = empty();
    for (i64 i = 0; i < 1500; i++) grow_new(&a), grow_parts(&a, (Str *[]){t, one, one}, 3), t = grow_text(&a);
    cost("s = \"\"; s += page + x", 100 << 10);
    check(t->len == 3000, t, 0);
    for (int k = 0; k < 8; k++) page = strCat(str_new(bytes, 300), strRepeat(few, 5000 + k)); // eight long ones that nobody goes on with
    lasted = 0, page = s, s = strCat(half, half);
    for (i64 i = 0; i < 2000; i++) page = strCat(page, one), s = strCat(s, one);
    cost("two texts beside dead long ones", 90 << 10);
    check(s->len == 2300 && page->len == 2450, s, page);
    rt_arena_on = true, lasted_most = ~0ull, rt_cat_forget(0, (u8 *)~0ull);
}

// What the collector and the end of a request do to the buffers of s + x: a text goes on in its own only if that was kept.
void rt_cat_swap(u64 hold[8]);
static void buffers(void) {
    u8 bytes[300];
    memset(bytes, 'x', sizeof bytes);
    Str *a = str_new(bytes, 300), *one = str_new(bytes, 1), *t, *u;
    u64 hold[8];
    rt_arena_on = false;
    for (int gone = 0; gone < 2; gone++) {
        t = strCat(a, one), rt_cat_swap(hold);
        for (int i = 0; i < 8; i++)
            if (gone && hold[i] == (u64)t->p) hold[i] = 0;
        rt_cat_swap(hold);
        for (int i = 0; i < NCAT; i++) what = "a free buffer costs nothing", check((cat_p[i] == 0) == (cat_worth[i] == 0), t, 0);
        u = strCat(t, one);
        what = "rt_cat_swap", check((u->p == t->p) == !gone, t, u);
        for (i64 k = 0; k < 20; k++) strCat(str_new(bytes, 290 + k % 9), one); // the free one is taken like others
    }
    t = strCat(a, one), rt_cat_forget((u8 *)t->p + 1, (u8 *)t->p + 9), u = strCat(t, one);
    what = "rt_cat_forget: another range", check(u->p == t->p, t, u);
    t = strCat(a, one), rt_cat_forget((u8 *)t->p, (u8 *)t->p + 1), u = strCat(t, one);
    what = "rt_cat_forget", check(u->p != t->p, t, u);
    rt_cat_forget(0, (u8 *)~0ull);
    for (int i = 0; i < NCAT; i++) what = "a free buffer costs nothing", check(cat_p[i] == 0 && cat_worth[i] == 0, t, 0);
    rt_arena_on = true, rt_cat_forget(0, (u8 *)~0ull);
}

int main(int argc, char **argv) {
    i64 n = argc > 1 ? atoll(argv[1]) : 300000;
    rs = (argc > 2 ? strtoull(argv[2], 0, 10) : 1) * 0x9E3779B97F4A7C15ull | 1;
    walls();
    costs();
    buffers();
    only_separators();
    if (setjmp(failed)) {
        printf("WRONG: a function failed that must not, near %s\nSIMPLE FAILED\n", what);
        return 1;
    }
    for (i64 i = 0; i < n; i++) {
        one(), number(), number(), number();
        if (i % 200 == 0) longer();
        if (i % 20 == 0) grows();
    }
    printf("%lld texts, %lld checks, %lld short floats, %lld wrong\n", (long long)n, (long long)cases, (long long)shorts, (long long)bad);
    bad += shorts < n / 2; // else the short way is not taken and nothing was compared
    printf("%s\n", bad ? "SIMPLE FAILED" : "SIMPLE OK");
    return bad != 0;
}
