// escape.c against the functions with their results in the heap: random arguments that lie in the heap, in literals, in the
// place that gets the result or in another one.      usage: test [operations=1000000] [seed=1]
#include "../test_map/host.h"
#include "../strings.h"
#include "../escape.h"

Str *strCatN(Str **parts, i64 n);
Str *strConcatN(Str **parts, i64 n);
Str *strCat_at(TextPlace *to, Str *a, Str *b);
Str *rt_cat_at(TextPlace *to, Str *a, Str *b);
Str *strCatN_at(TextPlace *to, Str **parts, i64 n);
Str *strConcatN_at(TextPlace *to, Str **parts, i64 n);
Str *showInt_at(TextPlace *to, i64 v);
Str *fmtInt_at(TextPlace *to, i64 v, Str *fill, i64 flags, i64 width, i64 prec);
Str *fmtStr_at(TextPlace *to, Str *s, Str *fill, i64 flags, i64 width, i64 prec);
Str *strSub_at(TextPlace *to, Str *s, i64 i, i64 n);
Str *strSlice_at(TextPlace *to, Str *s, i64 a, i64 ka, i64 b, i64 kb, i64 step);
Str *str_strip_at(TextPlace *to, Str *s);
Str *str_next_line_at(TextPlace *to, Str *s, i64 *at);
Str *str_ljust_at(TextPlace *to, Str *s, i64 w);
Str *str_rjust_at(TextPlace *to, Str *s, i64 w);
Str *strRepeat_at(TextPlace *to, Str *s, i64 n);
Str *text_ret(Str *s, u8 *frame, u64 size, TextPlace *to);
#define BIG2(X) Big *X(Big *a, Big *b); Big *X##_at(BigPlace *to, Big *a, Big *b);
BIG2(bigAdd) BIG2(bigSub) BIG2(bigMul) BIG2(bigDiv) BIG2(bigMod)
Big *bigOf(i64 v), *bigNeg(Big *a), *bigOf_at(BigPlace *to, i64 v), *bigNeg_at(BigPlace *to, Big *a), *big_ret(Big *b, u8 *frame, u64 size, BigPlace *to);

List *list_new_in(ListPlace *to, i64 len, i64 esz, int kind);
void list_drop(List *l);

static u64 rnd_s;
static u64 rnd(void) {
    u64 z = (rnd_s += 0x9e3779b97f4a7c15ull);
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ull, z = (z ^ z >> 27) * 0x94d049bb133111ebull;
    return z ^ z >> 31;
}
static i64 below(i64 n) { return (i64)(rnd() % (u64)n); }
static i64 step;
static const char *what;
static _Noreturn void wrong(int line, const char *cond) {
    printf("WRONG at line %d: %s (%s, step %lld)\n", line, cond, what, (long long)step);
    exit(1);
}
#define CHECK(x) ((x) ? (void)0 : wrong(__LINE__, #x))

enum { N = 4 };
typedef struct Frame { u64 before; TextPlace t[N]; u64 between; BigPlace b[N]; u64 after; } Frame;
static bool within(const void *p, const void *q, u64 size) { return (u64)p - (u64)q < size; }

static Str *copy(Str *s) { return str_new(s->p, s->len); }
static Str *text(Str **cur, int *from) { // *from: the place it lies in, or -1
    static const i64 sizes[] = {0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 23, 24, 25, 31, 32, 33, 40, 47, 48, 49, 50, 64, 100, 300};
    static const char *const bits[] = {"a", "b", " ", "\n", "\r\n", "0", "-", "\xc3\xa9", "\xe2\x82\xac", "\xf0\x9f\x98\x80", "\xc2\xa0", "\xff", "\t"};
    *from = -1;
    if (below(3)) {
        *from = (int)below(N);
        if (cur[*from]) return cur[*from];
        *from = -1;
    }
    u8 b[320];
    i64 n = sizes[below(sizeof sizes / sizeof *sizes)], k = 0;
    int plain = below(3) != 0;
    while (k < n) {
        const char *c = plain ? bits[below(3)] : bits[below(sizeof bits / sizeof *bits)];
        i64 m = (i64)strlen(c);
        if (k + m > n) c = "z", m = 1;
        memcpy(b + k, c, (size_t)m), k += m;
    }
    return str_new(b, n);
}
static Big *number(Big **cur) {
    if (below(3)) {
        Big *b = cur[below(N)];
        if (b) return b;
    }
    i64 n = below(7);
    Big *b = rt_alloc(sizeof(Big) + (u64)n * 8, ATOMIC);
    static const u64 edge[] = {1, 2, 10, ~(u64)0, (u64)1 << 63, ((u64)1 << 63) - 1, 1000000007, ((u64)1 << 32) - 1};
    for (i64 i = 0; i < n; i++) b->d[i] = below(3) ? edge[below(8)] : below(2) ? rnd() : 0;
    while (n && !b->d[n - 1]) n--;
    b->n = n, b->neg = n ? below(2) : 0;
    return b;
}
static Big *copy_big(Big *b) {
    Big *r = rt_alloc(sizeof(Big) + (u64)b->n * 8, ATOMIC);
    memcpy(r, b, sizeof(Big) + (u64)b->n * 8);
    return r;
}
static bool same_big(Big *a, Big *b) { return a->n == b->n && a->neg == b->neg && !memcmp(a->d, b->d, (size_t)a->n * 8); }

List *str_split_at(SplitPlace *to, Str *s), *str_split__at(SplitPlace *to, Str *s, Str *sep), *str_split___at(SplitPlace *to, Str *s, Str *sep, i64 n);
void split_drop(SplitPlace *to), list_push(List *l, u64 w);

// Splits: two places in turn; the text and the separator can be pieces that lie in the place that is filled, or lie in a frame with their bytes.
typedef struct Splits { u64 before; SplitPlace p[2]; u64 after; } Splits;
static void splits(Frame *f, Str **cur, Splits *z) {
    int k = (int)below(3), i;
    SplitPlace *to = k < 2 ? &z->p[k] : 0, *old = &z->p[below(2)];
    Str *s = text(cur, &i), *sep = below(4) ? S(" ") : text(cur, &i);
    if (old->l.cap && old->l.len && below(2)) s = ((Str **)old->l.data)[below(old->l.len)];
    if (old->l.cap && old->l.len && below(8) == 0) sep = ((Str **)old->l.data)[below(old->l.len)];
    if (below(4) == 0) { // many short pieces, around the size of the place
        u8 b[64]; i64 n = below(24);
        for (i64 q = 0; q < n; q++) b[q] = below(2) ? ' ' : below(5) ? 'x' : 0xc2;
        s = str_new(b, n);
        if (n <= PLACE_TEXT && below(2)) memcpy(f->t[0].bytes, b, (size_t)n), f->t[0].s.len = n, f->t[0].s.p = f->t[0].bytes, s = &f->t[0].s, cur[0] = 0;
    }
    if (sep->len == 0) sep = S("ab");
    Str *cs = copy(s), *csep = copy(sep);
    int how = (int)below(3);
    i64 n = below(12) - 2;
    List *want, *got;
    if (how == 0) what = "str_split", want = str_split(cs), got = str_split_at(to, s);
    else if (how == 1) what = "str_split_", want = str_split_(cs, csep), got = str_split__at(to, s, sep);
    else what = "str_split__", want = str_split__(cs, csep, n), got = str_split___at(to, s, sep, n);
    CHECK(got->len == want->len);
    i64 longest = 0;
    for (i64 q = 0; q < want->len; q++) longest = ((Str **)want->data)[q]->len > longest ? ((Str **)want->data)[q]->len : longest;
    if (got == (List *)to && to) CHECK(want->len <= PLACE_SPLIT);
    else if (to && want->len <= PLACE_SPLIT) CHECK(longest > PLACE_TEXT); // it would keep all of a larger text
    if (to && got != &to->l) CHECK(to->l.cap == 0);
    memset(f->t, 0xdd, sizeof f->t), memset(cur, 0, N * sizeof *cur); // the places of texts are filled anew while the pieces are read
    if (below(8) == 0) rt_gc();
    i64 more = below(4) ? 0 : below(12);
    Str *extra = S("extra");
    for (i64 q = 0; q < more; q++) list_push(got, (u64)extra), list_push(want, (u64)extra);
    for (i64 q = 0; q < want->len; q++) {
        Str *a = ((Str **)got->data)[q], *b = ((Str **)want->data)[q], *own = text_own(a);
        CHECK(a->len == b->len && !memcmp(a->p, b->p, (size_t)b->len));
        CHECK(!within(a->p, f, sizeof *f) && !within(a->p, z, sizeof *z));
        CHECK(!within(a, f, sizeof *f)); // also not s itself, where it is the only piece
        CHECK(got == (List *)to || !within(a, z, sizeof *z));
        CHECK(!within(own, z, sizeof *z) && own->len == b->len && !memcmp(own->p, b->p, (size_t)b->len));
    }
    if (to && below(2)) {
        split_drop(to);
        CHECK(to->l.cap == 0);
        for (i64 q = 0; q < PLACE_SPLIT; q++) CHECK(!to->a[q] && !to->h[q].p);
    }
    CHECK(z->before == 0x1234 && z->after == 0x5678);
}

static void texts(Frame *f, Str **cur) {
    int k = (int)below(N + 1), i, j;
    TextPlace *to = k < N ? &f->t[k] : 0;
    Str *a = text(cur, &i), *b = text(cur, &j), *want, *got, *ca = copy(a), *cb = copy(b), *parts[5], *cp[5];
    i64 n = 2 + below(4), v = (i64)(rnd() >> below(64)) * (below(2) ? 1 : -1), w = below(60), x = below(a->len + 3), y = below(a->len + 3);
    i64 zero = below(2) ? (i64)1 << 33 : 0, align = below(4) == 0 ? '^' : below(3) == 0 ? '<' : below(2) ? '>' : 0;
    Str *fill = below(5) ? S(" ") : S("*");
    for (i64 q = 0; q < n; q++) parts[q] = text(cur, &j), cp[q] = copy(parts[q]);
    i64 at = below(a->len + 1), at2 = at, ka = below(3), kb = below(3);
    if (ka == FROM_END) x = -x;
    if (kb == FROM_END) y = -y;
    if (ka == NO_BOUND) x = 0;
    if (kb == NO_BOUND) y = 0;
#define OP(name, heap, place) what = name, want = heap, got = place
    switch (below(17)) {
    case 0: OP("strCat", strCat(ca, cb), strCat_at(to, a, b)); break;
    case 1: OP("rt_cat", rt_cat(ca, cb), rt_cat_at(to, a, b)); break;
    case 2: OP("strCatN", strCatN(cp, n), strCatN_at(to, parts, n)); break;
    case 3: OP("strConcatN", strConcatN(cp, n), strConcatN_at(to, parts, n)); break;
    case 4: OP("showInt", showInt(v), showInt_at(to, v)); break;
    case 5: OP("fmtInt", fmtInt(v, fill, zero | (below(2) ? (i64)'d' << 16 : 0), w, -1), fmtInt_at(to, v, fill, zero | (i64)'d' << 16, w, -1)); break;
    case 6: { i64 fl = below(4) ? align | (below(6) ? 0 : zero) : align | (i64)'s' << 16, p = below(5) ? -1 : below(9); OP("fmtStr", fmtStr(ca, fill, fl, w, p), fmtStr_at(to, a, fill, fl, w, p)); break; }
    case 7: OP("strSlice", strSlice(ca, x, ka, y, kb, 1), strSlice_at(to, a, x, ka, y, kb, 1)); break;
    case 8: OP("strSlice -1", strSlice(ca, 0, 0, 0, 0, -1), strSlice_at(to, a, 0, 0, 0, 0, -1)); break;
    case 9: OP("strSlice 2", strSlice(ca, x, ka, y, kb, 2), strSlice_at(to, a, x, ka, y, kb, 2)); break;
    case 10: OP("strip", str_strip(ca), str_strip_at(to, a)); break;
    case 11: {
        OP("next_line", str_next_line(ca, &at2), str_next_line_at(to, a, &at));
        CHECK(at == at2 && !want == !got);
        if (!got) return;
        break;
    }
    case 12: OP("ljust", str_ljust(ca, w), str_ljust_at(to, a, w)); break;
    case 13: OP("rjust", str_rjust(ca, w), str_rjust_at(to, a, w)); break;
    case 14: { i64 m = below(3) ? below(6) : below(60) - 2; OP("strRepeat", strRepeat(ca, m), strRepeat_at(to, a, m)); break; }
    case 15: { i64 m = a->len ? below(a->len) : 0, l = a->len - m ? below(a->len - m) : 0; if (!l) return; OP("strSub", strSub(ca, m, l), strSub_at(to, a, m, l)); break; }
    default:
        what = "text_ret", want = ca;
        i = (int)below(N); // only place i counts as the frame that ends
        if (to == &f->t[i] || (within(a, f, sizeof *f) && !within(a, &f->t[i], sizeof(TextPlace)))) return;
        got = text_ret(a, (u8 *)&f->t[i], sizeof(TextPlace), to);
    }
    CHECK(got->len == want->len && !memcmp(got->p, want->p, (size_t)want->len));
    if (within(got, f, sizeof *f)) CHECK(to && got == &to->s);
    if (within(got->p, f, sizeof *f)) CHECK(to && within(got->p, to->bytes, PLACE_TEXT) && got->len <= PLACE_TEXT);
    Str *own = text_own(got);
    CHECK(own->len == want->len && !memcmp(own->p, want->p, (size_t)want->len) && !within(own, f, sizeof *f) && !within(own->p, f, sizeof *f));
    if (to) { // what lay there is gone
        for (int q = 0; q < N; q++)
            if (q != k && cur[q] && within(cur[q], to, sizeof *to)) cur[q] = 0;
        cur[k] = got;
    }
}

static void bigs(Frame *f, Big **cur) {
    int k = (int)below(N + 1);
    BigPlace *to = k < N ? &f->b[k] : 0;
    Big *a = number(cur), *b = number(cur), *ca = copy_big(a), *cb = copy_big(b), *want, *got;
    i64 v = (i64)(rnd() >> below(64)) * (below(2) ? 1 : -1), i;
    if (below(50) == 0) v = INT64_MIN;
    switch (below(8)) {
    case 0: OP("bigAdd", bigAdd(ca, cb), bigAdd_at(to, a, b)); break;
    case 1: OP("bigSub", bigSub(ca, cb), bigSub_at(to, a, b)); break;
    case 2: OP("bigMul", bigMul(ca, cb), bigMul_at(to, a, b)); break;
    case 3: if (!b->n) return; OP("bigDiv", bigDiv(ca, cb), bigDiv_at(to, a, b)); break;
    case 4: if (!b->n) return; OP("bigMod", bigMod(ca, cb), bigMod_at(to, a, b)); break;
    case 5: OP("bigNeg", bigNeg(ca), bigNeg_at(to, a)); break;
    case 6: OP("bigOf", bigOf(v), bigOf_at(to, v)); break;
    default:
        what = "big_ret", want = ca, i = below(N);
        if (to == &f->b[i] || (within(a, f, sizeof *f) && !within(a, &f->b[i], sizeof(BigPlace)))) return;
        got = big_ret(a, (u8 *)&f->b[i], sizeof(BigPlace), to);
    }
    CHECK(same_big(got, want));
    if (within(got, f, sizeof *f)) CHECK((void *)got == (void *)to && got->n <= 4);
    Big *own = big_own(got);
    CHECK(same_big(own, want) && !within(own, f, sizeof *f));
    if (to) {
        for (int q = 0; q < N; q++)
            if (q != k && (void *)cur[q] == (void *)to) cur[q] = 0;
        cur[k] = got;
    }
}

// Where the functions of the heap give an argument itself, those with a place must too: who keeps it needs no new block then.
// (`words` with 15 million texts, a third of them "" + "ka", took 942 MB instead of 648 without this.)
static void themselves(Frame *f) {
    Str *none = str_new((const u8 *)"", 0), *s = str_new((const u8 *)"kept", 4), *pad = str_new((const u8 *)" ", 1), *parts[3] = {none, s, none};
    TextPlace *to = &f->t[0];
    CHECK(strCat_at(to, none, s) == s && strCat_at(to, s, none) == s && rt_cat_at(to, none, s) == s);
    CHECK(strCatN_at(to, parts, 3) == s && strConcatN_at(to, parts, 3) == s);
    CHECK(strSub_at(to, s, 0, 4) == s && strSlice_at(to, s, 0, NO_BOUND, 0, NO_BOUND, 1) == s && str_strip_at(to, s) == s);
    CHECK(str_ljust_at(to, s, 4) == s && str_rjust_at(to, s, 3) == s && strRepeat_at(to, s, 1) == s);
    CHECK(fmtStr_at(to, s, pad, 0, 3, -1) == s && text_own(s) == s);
}

// A list in a frame that holds anything at first: the list is like a new one, and nothing of what was there stays for the collector to see.
static void lists(void) {
    ListPlace f;
    static const i64 lens[] = {0, 1, 3, 7, 8, 9, 40, 64, 65, 300};
    what = "a list in a frame";
    for (step = 0; step < 40; step++) {
        i64 len = lens[step / 4], esz = step & 1 ? 1 : 8, room = PLACE_LIST * 8;
        int kind = step & 2 ? ATOMIC : esz == 1 ? ATOMIC : SCAN;
        memset(&f, 0xA5, sizeof f);
        List *l = list_new_in(&f, len, esz, kind);
        CHECK(l == &f.l && l->len == len && l->esz == esz && l->kind == kind && l->cap * esz >= len * esz);
        CHECK(((u64 *)l->data == f.words) == (len * esz <= room) && l->cap == (len * esz <= room ? room / esz : len));
        for (i64 i = 0; i < l->cap * esz; i++) CHECK(((u8 *)l->data)[i] == 0);
        memset(l->data, 0x5A, (size_t)(l->cap * esz));
        list_drop(l);
        CHECK(l->cap == 0 && l->data == 0);
        for (i64 i = 0; i < PLACE_LIST && kind == SCAN && len * esz <= room; i++) CHECK(f.words[i] == 0);
        list_drop(l); // nothing is there any more
        CHECK(l->cap == 0);
    }
    // No memory for it: the function may go on behind a try and give the list back.
    memset(&f, 0xA5, sizeof f);
#ifdef PLAIN_ALLOC
    host_most = 1000;
#endif
    CHECK(TRY(list_new_in(&f, (i64)1 << 45, 8, ATOMIC)) && !strncmp(caught, "out of memory", 13) && f.l.cap == 0);
}

static __attribute__((noinline)) int run(int argc, char **argv, void *top) {
    i64 ops = argc > 1 ? atoll(argv[1]) : 1000000;
    rnd_s = argc > 2 ? (u64)atoll(argv[2]) : 1;
    host_init(top);
    Frame f = {.before = 0x1111, .between = 0x2222, .after = 0x3333};
    Splits z = {.before = 0x1234, .after = 0x5678};
    themselves(&f);
    lists();
    Str *ct[N] = {0};
    Big *cb[N] = {0};
    for (step = 0; step < ops; step++) {
        if (below(4) == 0) splits(&f, ct, &z);
        else if (below(2)) texts(&f, ct);
        else bigs(&f, cb);
        CHECK(f.before == 0x1111 && f.between == 0x2222 && f.after == 0x3333);
    }
    printf("ESCAPE OK: %lld operations\n", (long long)ops);
    return 0;
}

// The collector looks at the stack from here on: with gcc the variables of a function lie above its own frame address.
int main(int argc, char **argv) { return run(argc, argv, __builtin_frame_address(0)); }
