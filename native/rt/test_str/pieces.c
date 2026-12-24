// The functions of strings.c and str.c that make many strings at once or put the bytes of a string behind its header,
// against plain models: split, splitlines, characters, slices, strConcatN, strCatN and s + x in a loop, comparisons.
// Run by pieces.sh, also with -DSB_COPY=3000: the pieces of texts longer than that stay slices (else only of over 64 MB).
// Every block comes from calloc, so a byte outside of one is an error. A string is also checked as the collector sees
// it: if the bytes are in another block than the header, the block of the header has to be one that is read (SCAN).
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "rt.h"
#include "strings.h"

i64 strEq(Str *a, Str *b);
i64 strCmp(Str *a, Str *b);
Str *strConcatN(Str **parts, i64 n);
Str *strCatN(Str **parts, i64 n);
void rt_cat_forget(u8 *lo, u8 *hi);

typedef struct { u8 *p; u64 n; int kind; } Block;
static Block *bl;
static i64 nbl, cbl, made; // made: bytes allocated so far
// What the runtime keeps beyond a request: never given back, and all of it hangs together, so that it is no leak.
static void *lasting(u64 size) {
    static void **last;
    void **p = calloc(1, size + 16);
    if (!p) abort();
    p[0] = last, last = p;
    return p + 2;
}
bool rt_arena_on = true;
#include "no_places.h"
void *rt_alloc(u64 size, int kind) {
    if (!rt_arena_on) return lasting(size);
    if (nbl == cbl) bl = realloc(bl, (size_t)(cbl = cbl * 2 + 64) * sizeof(Block));
    u8 *p = calloc(1, size ? size : 1);
    made += (i64)size;
    bl[nbl++] = (Block){p, size, kind};
    return p;
}
static Block *block_of(const void *q) {
    for (i64 i = nbl - 1; i >= 0; i--)
        if ((const u8 *)q >= bl[i].p && (const u8 *)q < bl[i].p + bl[i].n) return &bl[i];
    return 0;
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
        u64 *d = rt_alloc((u64)c * 8, (int)l->kind);
        if (l->len) memcpy(d, l->data, (size_t)l->len * 8);
        l->data = d, l->cap = c;
    }
    ((u64 *)l->data)[l->len++] = w;
}
#define DIE { fprintf(stderr, "a function failed that must not\n"); abort(); }
_Noreturn void fail(Str *m) { (void)m; DIE }
_Noreturn void failc(const char *m) { (void)m; DIE }
_Noreturn void failf(const char *f, ...) { (void)f; DIE }
_Noreturn void overflow(void) DIE
Str *rt_sprintf(const char *f, ...) { (void)f; DIE }
void *rt_box(u64 w) { u64 *b = rt_alloc(8, SCAN); *b = w; return b; }

i64 rt_parse_float(const u8 *p, i64 n, f64 *out) { (void)p, (void)n, (void)out; DIE }
bool rt_short_float(const u8 *p, i64 n, f64 *out) { (void)p, (void)n, (void)out; DIE }

static u64 rs = 1;
static u64 rnd(u64 n) { rs ^= rs << 13, rs ^= rs >> 7, rs ^= rs << 17; return rs % n; }
static i64 cases, bad;
static void check(bool ok, const char *what) {
    cases++;
    if (!ok && ++bad < 20) printf("WRONG: %s, case %lld\n", what, (long long)cases);
}
static bool is(Str *s, const u8 *p, i64 n) {
    if (s->len != n || memcmp(s->p, p, (size_t)n)) return false;
    Block *h = block_of(s), *b = n ? block_of(s->p) : 0;
    return !h || !b || h == b || h->kind == SCAN;
}
static u8 text[70000];
static i64 make(i64 max) { // some text: mostly short pieces, sometimes long ones, wide characters and broken ones
    static const char *w[] = {"\xD0\xB6", "\xC3\xA9", "\xE4\xB8\xAD", "\xF0\x9F\x8C\x8D", "\xE2\x94\x80", "\xC2", "\xE2\x94", "\xFF", "\xED\xA0\x80",
                              "\xC0\x80", "\xE0\x80\x80", "\xF4\x90\x80\x80", "\xF0\x9F\x8C", "\xC2\xA0", "\xE2\x80\x83", "\x80"};
    i64 n = 0, len = (i64)rnd((u64)max) + (rnd(8) ? 0 : 1);
    u64 wide = rnd(3), sep = 2 + rnd(40);
    while (n < len) {
        if (rnd(sep) == 0) text[n++] = (u8)" \n\r,\t "[rnd(6)];
        else if (rnd(400) == 0) { i64 k = (i64)rnd(9000); while (k-- && n < len) text[n++] = 'x'; }
        else if (wide && rnd(wide == 1 ? 3 : 20) == 0) { const char *c = w[rnd(16)]; while (*c && n < len) text[n++] = (u8)*c++; }
        else text[n++] = (u8)('a' + rnd(26));
    }
    return n;
}
// The width of the character at p as Go counts it: 1 for a byte that starts none.
static i64 width(const u8 *p, i64 n) {
    static const struct { u8 a, b, c, d; int n; } t[] = {{0xC2, 0xDF, 0x80, 0xBF, 2}, {0xE0, 0xE0, 0xA0, 0xBF, 3}, {0xE1, 0xEC, 0x80, 0xBF, 3},
        {0xED, 0xED, 0x80, 0x9F, 3}, {0xEE, 0xEF, 0x80, 0xBF, 3}, {0xF0, 0xF0, 0x90, 0xBF, 4}, {0xF1, 0xF3, 0x80, 0xBF, 4}, {0xF4, 0xF4, 0x80, 0x8F, 4}};
    for (int i = 0; i < 8; i++)
        if (p[0] >= t[i].a && p[0] <= t[i].b) {
            if (n < t[i].n || p[1] < t[i].c || p[1] > t[i].d) return 1;
            for (int k = 2; k < t[i].n; k++)
                if ((p[k] & 0xC0) != 0x80) return 1;
            return t[i].n;
        }
    return 1;
}
static Str *lit(const u8 *p, i64 n) { return str_new(p, n); }
static Str *at(List *l, i64 i) { return i < l->len ? ((Str **)l->data)[i] : 0; }

static void drop(void) {
    for (i64 j = 0; j < nbl; j++) free(bl[j].p);
    nbl = 0;
    rt_cat_forget(0, (u8 *)~0ull);
}

// Texts that grow in a loop beside other long texts: what is allocated has to grow with the output, not with its square.
static void growth(void) {
    enum { ROUNDS = 3000, LINE = 300 };
    static u8 want[ROUNDS * (LINE + 8) * 2];
    static const char *names[] = {"out += line", "out = out + line + x", "out += f\"{line}{x}\"", "t = line + x; t += x; out += t",
        "seven texts from one line, then out +=", "two texts grow in turn", "f\"{line}{x}\" kept, nothing grows",
        "ten f-strings, then out +=", "eight texts grow in turn beside an f-string",
        "out = empty + out + line"};
    for (int k = 0; k < 10; k++) {
        Str *out = lit(want, 0), *two = out, *more[7] = {out, out, out, out, out, out, out};
        i64 n = 0, sum = 0, before = made;
        for (i64 i = 0; i < ROUNDS; i++) {
            u8 b[LINE];
            memset(b, 'a' + (int)(i % 26), LINE);
            Str *line = lit(b, LINE), *x = lit((const u8 *)";1", 2), *t = line, *two_parts[2] = {line, x}, *three[3] = {out, line, x};
            if (k == 0) out = strCat(out, line);
            if (k == 1) out = strCatN(three, 3), t = strCat(line, x);
            if (k == 2) out = strCat(out, t = strConcatN(two_parts, 2));
            if (k == 3) t = strCat(strCat(line, x), x), out = strCat(out, t);
            if (k == 4) {
                for (int j = 0; j < 7; j++) t = strCat(strCat(line, x), x);
                out = strCat(out, t);
            }
            if (k == 5) out = strCat(out, line), two = strCat(two, t = strCat(line, x));
            if (k == 6) t = strConcatN(two_parts, 2);
            if (k == 7) {
                for (int j = 0; j < 10; j++) t = strConcatN(two_parts, 2);
                out = strCat(out, t);
            }
            if (k == 8) {
                for (int j = 0; j < 7; j++) more[j] = strCat(more[j], x);
                out = strCat(out, t = strConcatN(two_parts, 2));
            }
            if (k == 9) out = strCatN((Str *[]){lit(want, 0), out, line}, 3);
            if (k == 6) sum += t->len;
            else memcpy(want + n, t->p, (size_t)t->len), n += t->len;
            if (k == 5) sum += LINE, n -= 2; // out has the lines, two the lines with x
        }
        i64 made_here = made - before, need = (k == 4 ? 14 : k == 7 ? 10 : k == 8 ? 2 : 1) * (n + sum) + ROUNDS * (LINE + 100);
        check(k == 6 || is(out, want, n), names[k]);
        if (k == 5) check(two->len == ROUNDS * (LINE + 2), names[k]);
        if (made_here > (k == 6 ? 2 : 12) * need) printf("%s: %lld bytes allocated for %lld\n", names[k], (long long)made_here, (long long)need), bad++;
        cases++;
        drop();
    }
}

// A buffer is extended in place, but not after its memory was given back: then the same address can be another text.
static void given_back(void) {
    static u8 b[900];
    memset(b, 'g', sizeof b);
    for (int k = 0; k < 4; k++) {
        Str *x = lit((const u8 *)"xy", 2), *g = strCat(lit(b, 300), x), *more = strCat(g, x);
        check(more->p == g->p, "a text that grows stays in its buffer");
        u8 *p = (u8 *)more->p;
        if (k == 0) rt_cat_forget(p, p + 1);
        if (k == 1) rt_cat_forget(p - 64, p + 4096);
        if (k == 2) rt_cat_forget(p - 64, p);
        if (k == 3) rt_cat_forget(p + 1, p + 4096);
        check((strCat(more, x)->p == p) == (k >= 2), "a buffer whose memory was given back");
        drop();
    }
}

// The words of short texts of ASCII, which str_split takes eight bytes at a time: every order of space and letter up to 12
// bytes, and every byte at every place of a text up to 70, with a space behind it and without.
static void words_of(const u8 *t, i64 n) {
    List *l = str_split(lit(t, n));
    i64 i = 0, a = 0;
    bool ok = true;
    while (ok) {
        while (a < n && (t[a] == ' ' || (t[a] >= 9 && t[a] <= 13))) a++;
        if (a >= n) break;
        i64 e = a;
        while (e < n && t[e] != ' ' && !(t[e] >= 9 && t[e] <= 13)) e++;
        Str *x = at(l, i++);
        ok = x && is(x, t + a, e - a);
        a = e;
    }
    check(ok && l->len == i, "words of ASCII");
    drop();
}
static void short_words(void) {
    u8 t[70];
    for (i64 n = 0; n <= 12; n++)
        for (u64 x = 0; x < 1ull << n; x++) {
            for (i64 i = 0; i < n; i++) t[i] = x >> i & 1 ? ' ' : 'a';
            words_of(t, n);
        }
    for (int c = 0; c < 128; c++)
        for (i64 n = 1; n <= 70; n += n < 18 ? 1 : 13)
            for (i64 i = 0; i < n; i++) {
                memset(t, 'x', (size_t)n);
                t[i] = (u8)c;
                words_of(t, n);
                t[(i + 1) % n] = ' ';
                words_of(t, n);
            }
}

int main(int argc, char **argv) {
    i64 rounds = argc > 1 ? atoll(argv[1]) : 3000;
    rs = argc > 2 ? strtoull(argv[2], 0, 10) * 2654435761u + 1 : 88172645463325252ull;
    for (i64 r = 0; r < rounds; r++) {
        static const i64 sizes[] = {4, 20, 100, 600, 3000, 60000};
        i64 n = make(sizes[r % 40 == 0 ? 5 : rnd(5)]);
        Str *s = lit(text, n);
        // split at one byte, all pieces and at most k
        i64 k = rnd(2) ? -1 : (i64)rnd(90);
        List *l = k < 0 ? str_split_(s, lit((const u8 *)",", 1)) : str_split__(s, lit((const u8 *)",", 1), k);
        i64 i = 0, a = 0;
        bool ok = true;
        for (;; i++) {
            i64 e = a;
            while (e < n && text[e] != ',') e++;
            if (k >= 0 && i == k) e = n;
            Str *x = at(l, i);
            if (!x || !is(x, text + a, e - a)) { ok = false; break; }
            if (e == n) break;
            a = e + 1;
        }
        check(ok && l->len == i + 1, "split");
        // lines
        l = str_splitlines(s), i = 0, a = 0, ok = true;
        while (a < n) {
            i64 e = a;
            while (e < n && text[e] != '\n' && text[e] != '\r') e++;
            Str *x = at(l, i++);
            if (!x || !is(x, text + a, e - a)) { ok = false; break; }
            a = e + 1 < n && text[e] == '\r' && text[e + 1] == '\n' ? e + 2 : e + 1;
        }
        check(ok && l->len == i, "splitlines");
        i64 pos = 0, got = 0; // line by line: the same lines, and 0 for ever at the end
        ok = true;
        for (Str *e; (e = str_next_line(s, &pos)); got++) {
            Str *w = at(l, got);
            ok = ok && w && is(e, w->p, w->len);
        }
        check(ok && got == l->len && !str_next_line(s, &pos), "next_line");
        // words; white space beyond ASCII: U+00A0 and U+2003 are in the texts
        l = str_split(s), i = 0, a = 0, ok = true;
        for (;;) {
#define SP(q) (text[q] == ' ' || (text[q] >= 9 && text[q] <= 13) ? 1 : n - (q) >= 2 && !memcmp(text + (q), "\xC2\xA0", 2) ? 2 : n - (q) >= 3 && !memcmp(text + (q), "\xE2\x80\x83", 3) ? 3 : 0)
            while (a < n && SP(a)) a += SP(a);
            if (a >= n) break;
            i64 e = a;
            while (e < n && !SP(e)) e += width(text + e, n - e);
            Str *x = at(l, i++);
            if (!x || !is(x, text + a, e - a)) { ok = false; break; }
            a = e;
        }
        check(ok && l->len == i, "words");
        // characters
        l = strChars(s), i = 0, a = 0, ok = true;
        while (a < n) {
            i64 w = width(text + a, n - a);
            Str *x = at(l, i++);
            if (!x || !is(x, text + a, w) || strRuneLen(s, a) != w || !is(strSub(s, a, w), text + a, w)) { ok = false; break; }
            a += w;
        }
        check(ok && l->len == i && rt_runecount(s) == i, "characters");
        // slices, prefixes, comparisons
        i64 p = (i64)rnd((u64)n + 1), q = p + (i64)rnd((u64)(n - p) + 1);
        if (rnd(2) && q > p + 20) q = p + (i64)rnd(20);
        Str *x = strSlice(s, p, FROM_START, q, FROM_START, 1), *y = lit(text + p, q - p);
        check(is(x, text + p, q - p), "slice");
        check(strEq(x, y) == 1 && strCmp(x, y) == 0, "equal");
        check(str_startswith(s, x) == !memcmp(text, text + p, (size_t)(q - p)), "startswith");
        check(str_endswith(s, x) == !memcmp(text + n - (q - p), text + p, (size_t)(q - p)), "endswith");
        if (q > p) {
            u8 *c = malloc((size_t)(q - p));
            memcpy(c, text + p, (size_t)(q - p));
            i64 d = (i64)rnd((u64)(q - p));
            c[d] ^= 1;
            Str *z = lit(c, q - p);
            check(strEq(x, z) == 0 && strEq(z, x) == 0, "one byte differs");
            check(strCmp(x, z) == (text[p + d] < c[d] ? -1 : 1), "order");
            check(str_startswith(z, x) == 0 && (d == 0 || str_startswith(z, lit(text + p, d)) == 1), "prefix with one byte that differs");
            free(c);
        }
        // a + b + c, and a text that grows
        Str *parts[9];
        i64 np = 2 + (i64)rnd(7), len = 0;
        static u8 want[700000];
        for (i64 j = 0; j < np; j++) {
            i64 u = (i64)rnd((u64)n + 1), v = u + (i64)rnd((u64)(n - u) + 1);
            if (rnd(3)) v = u + (i64)rnd((u64)(v - u) + 1) % 40;
            parts[j] = strSlice(s, u, FROM_START, v, FROM_START, 1);
            memcpy(want + len, text + u, (size_t)(v - u));
            len += v - u;
        }
        // For a large result both empty the array that they were given: every call gets one of its own.
        Str *own[3][9];
        for (int j = 0; j < 3; j++) memcpy(own[j], parts, sizeof parts);
        check(is(strConcatN(own[0], np), want, len), "strConcatN");
        check(is(strCatN(own[1], np), want, len) && is(strCatN(own[2], np), want, len), "strCatN");
        Str *g = lit(text, 0), *old = g;
        i64 gl = 0, ol = 0;
        for (i64 j = 0; j < 60; j++) {
            i64 u = (i64)rnd((u64)n + 1), v = u + (i64)(rnd((u64)(n - u) + 1) % 90);
            Str *t[3] = {g, strSlice(s, u, FROM_START, v, FROM_START, 1), s->len ? strAt(s, (i64)rnd((u64)n)) : g};
            if (!s->len) break;
            memcpy(want + gl, text + u, (size_t)(v - u));
            gl += v - u;
            want[gl++] = t[2]->p[0];
            if (rnd(3) == 0) old = g, ol = g->len;
            g = rnd(4) ? strCatN(t, 3) : rnd(3) ? strCat(strCat(g, t[1]), t[2]) : strConcatN(t, 3);
            if (rnd(9) == 0) strCat(old, t[2]); // a second text grows from an older one: the first must not change
            check(is(g, want, gl) && is(old, want, ol), "a text that grows");
        }
        drop();
    }
    growth();
    short_words();
    given_back();
    printf("%lld cases, %lld wrong\n%s\n", (long long)cases, (long long)bad, bad ? "PIECES FAILED" : "PIECES OK");
    return bad != 0;
}
