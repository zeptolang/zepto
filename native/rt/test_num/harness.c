// Checks native/rt/big.c and float.c against the answers of Go in cases.gz, read from stdin:
//
//	gzip -dc cases.gz | ./harness    compare every case, exit 1 on any mismatch
//	./harness perf                   time a few common operations
//
// The first part is a hosted stand-in for the rest of the runtime (memory, strings, errors).
#define _GNU_SOURCE
#include <math.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../rt.h"

Str *showFloat(f64 f);
f64 roundTo(f64 f, i64 n);
u64 bigHash(Big *a);

// --- shim ---

static long nonatomic; // rt_alloc calls from big.c/float.c with kind != ATOMIC

#ifdef NUM_ASAN
// Every block comes from calloc and is freed at the next reset, so the sanitizer sees overruns.
static void **blocks;
static size_t nblocks, capblocks;

static void *rawalloc(size_t n) {
    void *p = calloc(1, n ? n : 1);
    if (!p) abort();
    if (nblocks == capblocks) {
        capblocks = capblocks ? 2 * capblocks : 1024;
        blocks = realloc(blocks, capblocks * sizeof *blocks);
    }
    blocks[nblocks++] = p;
    return p;
}

static void arena_reset(void) {
    for (size_t i = 0; i < nblocks; i++) free(blocks[i]);
    nblocks = 0;
}
#else
// A bump arena, emptied before every case; big blocks go to calloc and are freed with it.
#define ARENA ((size_t)64 << 20)
static unsigned char *arena;
static size_t used;
static void **blocks;
static size_t nblocks, capblocks;

static void *rawalloc(size_t n) {
    n = (n + 15) & ~(size_t)15;
    if (n == 0) n = 16;
    if (!arena) arena = malloc(ARENA);
    if (n > ARENA - used) {
        void *p = calloc(1, n);
        if (!p) abort();
        if (nblocks == capblocks) {
            capblocks = capblocks ? 2 * capblocks : 1024;
            blocks = realloc(blocks, capblocks * sizeof *blocks);
        }
        blocks[nblocks++] = p;
        return p;
    }
    void *p = arena + used;
    used += n;
    memset(p, 0, n);
    return p;
}

static void arena_reset(void) {
    used = 0;
    for (size_t i = 0; i < nblocks; i++) free(blocks[i]);
    nblocks = 0;
}
#endif

void *rt_alloc(u64 size, int kind) {
    if (kind != ATOMIC) nonatomic++;
    return rawalloc(size);
}

Str *str_buf(i64 len, u8 **p) {
    Str *s = rawalloc(sizeof(Str));
    u8 *b = rawalloc((size_t)len);
    s->len = len;
    s->p = b;
    *p = b;
    return s;
}

Str *str_new(const u8 *p, i64 len) {
    u8 *q;
    Str *s = str_buf(len, &q);
    if (len) memcpy(q, p, (size_t)len);
    return s;
}

Str *str_c(const char *s) { return str_new((const u8 *)s, (i64)strlen(s)); }

static jmp_buf *failjmp;
static char failmsg[1 << 16];
static size_t failmsglen;

static void msgadd(const void *p, size_t n) {
    if (failmsglen + n > sizeof failmsg) n = sizeof failmsg - failmsglen;
    memcpy(failmsg + failmsglen, p, n);
    failmsglen += n;
}

static _Noreturn void raise_(void) {
    if (!failjmp) {
        fprintf(stderr, "runtime error outside a case: %.*s\n", (int)failmsglen, failmsg);
        exit(3);
    }
    longjmp(*failjmp, 1);
}

_Noreturn void fail(Str *m) {
    failmsglen = 0;
    msgadd(m->p, (size_t)m->len);
    raise_();
}

_Noreturn void failc(const char *m) {
    failmsglen = 0;
    msgadd(m, strlen(m));
    raise_();
}

_Noreturn void failf(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    failmsglen = 0;
    for (const char *f = fmt; *f; f++) {
        if (*f != '%') {
            msgadd(f, 1);
            continue;
        }
        f++;
        if (*f == 'd') {
            char b[32];
            int n = snprintf(b, sizeof b, "%lld", (long long)va_arg(ap, i64));
            msgadd(b, (size_t)n);
        } else if (*f == 's') {
            Str *s = va_arg(ap, Str *);
            msgadd(s->p, (size_t)s->len);
        } else if (*f == 'c') {
            const char *s = va_arg(ap, const char *);
            msgadd(s, strlen(s));
        } else if (*f == '%') {
            msgadd("%", 1);
        } else {
            fprintf(stderr, "failf: bad directive in %s\n", fmt);
            exit(3);
        }
    }
    va_end(ap);
    raise_();
}

_Noreturn void overflow(void) { failc("integer overflow (use big for larger values)"); }

f64 math_Pow(f64 x, f64 y) { return pow(x, y); }
f64 math_RoundToEven(f64 x) { return nearbyint(x); }

// --- text helpers ---

typedef struct {
    char *p;
    size_t n, cap;
} Buf;

static Buf got;

static void bput(Buf *b, const void *p, size_t n) {
    if (b->n + n + 1 > b->cap) {
        b->cap = (b->n + n + 1) * 2;
        b->p = realloc(b->p, b->cap);
    }
    memcpy(b->p + b->n, p, n);
    b->n += n;
    b->p[b->n] = 0;
}

static void bputs(Buf *b, const char *s) { bput(b, s, strlen(s)); }

static void bhex(Buf *b, const void *p, size_t n) {
    const unsigned char *q = p;
    for (size_t i = 0; i < n; i++) {
        char h[2] = {"0123456789abcdef"[q[i] >> 4], "0123456789abcdef"[q[i] & 15]};
        bput(b, h, 2);
    }
}

static int hexval(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}

// "-" followed by the hex of the bytes (as the cases write it); returns the bytes in a malloc'd buffer.
static unsigned char *unhex(const char *s, size_t *n) {
    if (*s == '-') s++;
    size_t len = strlen(s) / 2;
    unsigned char *b = malloc(len + 1);
    for (size_t i = 0; i < len; i++) b[i] = (unsigned char)(hexval(s[2 * i]) << 4 | hexval(s[2 * i + 1]));
    *n = len;
    return b;
}

static u64 hexu64(const char *s) { return strtoull(s, NULL, 16); }

static f64 b2f(u64 u) {
    f64 f;
    memcpy(&f, &u, 8);
    return f;
}

static u64 f2b(f64 f) {
    u64 u;
    memcpy(&u, &f, 8);
    return u;
}

// A Big from signed hex, built here independently of big.c.
static Big *bighex(const char *s) {
    int neg = 0;
    if (*s == '-') {
        neg = 1;
        s++;
    }
    size_t nd = strlen(s);
    i64 n = (i64)((nd + 15) / 16);
    Big *b = rawalloc(sizeof(Big) + (size_t)n * 8);
    for (size_t k = 0; k < nd; k++) {
        u64 v = (u64)hexval(s[nd - 1 - k]);
        b->d[k / 16] |= v << (4 * (k % 16));
    }
    while (n > 0 && b->d[n - 1] == 0) n--;
    b->n = n;
    b->neg = n ? neg : 0;
    return b;
}

// Signed hex of a Big, or a complaint if it is not in normal form.
static void puthexbig(Buf *b, Big *x) {
    if (x == NULL) {
        bputs(b, "<null>");
        return;
    }
    if (x->n < 0 || (x->n > 0 && x->d[x->n - 1] == 0) || (x->n == 0 && x->neg) || (x->neg != 0 && x->neg != 1)) {
        bputs(b, "<not normalized>");
        return;
    }
    if (x->n == 0) {
        bputs(b, "0");
        return;
    }
    if (x->neg) bputs(b, "-");
    char t[17];
    snprintf(t, sizeof t, "%llx", (unsigned long long)x->d[x->n - 1]);
    bputs(b, t);
    for (i64 i = x->n - 2; i >= 0; i--) {
        snprintf(t, sizeof t, "%016llx", (unsigned long long)x->d[i]);
        bputs(b, t);
    }
}

// --- arguments must not change ---

typedef struct {
    Big *p;
    i64 n, neg;
    u64 *d;
} Snap;

static Snap snaps[3];
static int nsnaps;

static Big *arg(const char *s) {
    Big *b = bighex(s);
    Snap *sn = &snaps[nsnaps++];
    sn->p = b;
    sn->n = b->n;
    sn->neg = b->neg;
    sn->d = malloc((size_t)(b->n + 1) * 8);
    memcpy(sn->d, b->d, (size_t)b->n * 8);
    return b;
}

static int argschanged(void) {
    int bad = 0;
    for (int i = 0; i < nsnaps; i++) {
        Snap *s = &snaps[i];
        if (s->p->n != s->n || s->p->neg != s->neg || memcmp(s->p->d, s->d, (size_t)s->n * 8) != 0) bad = 1;
        free(s->d);
    }
    nsnaps = 0;
    return bad;
}

// --- cases ---

enum { KF, KS, KR, KP, KB, NKINDS };
static const char *kindname[NKINDS] = {"format", "showFloat", "roundTo", "parse", "big"};
static long ncases[NKINDS], nbad[NKINDS];
static char *field[8];
static int nfield;

static void putstr(Buf *b, Str *s) { bput(b, s->p, (size_t)s->len); }

static void putbits(Buf *b, f64 f) {
    char t[20];
    snprintf(t, sizeof t, "%llx", (unsigned long long)f2b(f));
    bputs(b, t);
}

static void putint(Buf *b, i64 v) {
    char t[24];
    snprintf(t, sizeof t, "%lld", (long long)v);
    bputs(b, t);
}

static void sxstr(Buf *b, Str *s) {
    bputs(b, "-");
    bhex(b, s->p, (size_t)s->len);
}

// "B self op a": the same Big as every operand.
static void runself(void) {
    const char *op = field[2];
    Big *a = arg(field[3]), *r = NULL;
    if (!strcmp(op, "add")) r = bigAdd(a, a);
    else if (!strcmp(op, "sub")) r = bigSub(a, a);
    else if (!strcmp(op, "mul")) r = bigMul(a, a);
    else if (!strcmp(op, "div")) r = bigDiv(a, a);
    else if (!strcmp(op, "mod")) r = bigMod(a, a);
    else if (!strcmp(op, "quo")) r = bigQuo(a, a);
    else if (!strcmp(op, "rem")) r = bigRem(a, a);
    else if (!strcmp(op, "and")) r = bigAnd(a, a);
    else if (!strcmp(op, "or")) r = bigOr(a, a);
    else if (!strcmp(op, "xor")) r = bigXor(a, a);
    else if (!strcmp(op, "gcd")) r = bigGCD(a, a);
    else if (!strcmp(op, "lcm")) r = bigLCM(a, a);
    else if (!strcmp(op, "pow")) r = bigPow(a, a);
    else if (!strcmp(op, "powmod")) r = bigPowMod(a, a, a);
    else if (!strcmp(op, "cmp")) {
        putint(&got, cmpBig(a, a));
        return;
    } else {
        bputs(&got, "<unknown op>");
        return;
    }
    puthexbig(&got, r);
}

static void runbig(void) {
    const char *op = field[1];
    Big *r = NULL;
    if (!strcmp(op, "self")) {
        runself();
        return;
    }
    if (!strcmp(op, "add")) r = bigAdd(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "sub")) r = bigSub(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "mul")) r = bigMul(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "div")) r = bigDiv(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "mod")) r = bigMod(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "quo")) r = bigQuo(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "rem")) r = bigRem(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "pow")) r = bigPow(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "powmod")) r = bigPowMod(arg(field[2]), arg(field[3]), arg(field[4]));
    else if (!strcmp(op, "and")) r = bigAnd(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "or")) r = bigOr(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "xor")) r = bigXor(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "not")) r = bigNot(arg(field[2]));
    else if (!strcmp(op, "neg")) r = bigNeg(arg(field[2]));
    else if (!strcmp(op, "abs")) r = bigAbs(arg(field[2]));
    else if (!strcmp(op, "shl")) r = bigShl(arg(field[2]), strtoll(field[3], NULL, 10));
    else if (!strcmp(op, "shr")) r = bigShr(arg(field[2]), strtoll(field[3], NULL, 10));
    else if (!strcmp(op, "gcd")) r = bigGCD(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "lcm")) r = bigLCM(arg(field[2]), arg(field[3]));
    else if (!strcmp(op, "sqrt")) r = bigSqrt(arg(field[2]));
    else if (!strcmp(op, "fromfloat")) r = floatToBig(b2f(hexu64(field[2])));
    else if (!strcmp(op, "base") || !strcmp(op, "strtobig") || !strcmp(op, "lit")) {
        size_t n;
        unsigned char *t = unhex(field[2], &n);
        Str *s = str_new(t, (i64)n);
        free(t);
        if (!strcmp(op, "base")) r = bigBase(s, strtoll(field[3], NULL, 10));
        else if (!strcmp(op, "strtobig")) r = strToBig(s);
        else r = bigLit(s);
    } else if (!strcmp(op, "toint")) {
        putint(&got, bigToInt(arg(field[2])));
        return;
    } else if (!strcmp(op, "wrap")) {
        putint(&got, wrap64(arg(field[2])));
        return;
    } else if (!strcmp(op, "sign")) {
        putint(&got, bigSign(arg(field[2])));
        return;
    } else if (!strcmp(op, "cmp")) {
        putint(&got, cmpBig(arg(field[2]), arg(field[3])));
        return;
    } else if (!strcmp(op, "tofloat")) {
        putbits(&got, bigToFloat(arg(field[2])));
        return;
    } else if (!strcmp(op, "text")) {
        sxstr(&got, bigText(arg(field[2]), strtoll(field[3], NULL, 10)));
        return;
    } else if (!strcmp(op, "show")) {
        sxstr(&got, showBig(arg(field[2])));
        return;
    } else {
        bputs(&got, "<unknown op>");
        return;
    }
    puthexbig(&got, r);
}

static void runcase(int kind) {
    switch (kind) {
    case KF: {
        Str *s = formatFloat(b2f(hexu64(field[1])), field[2][0], strtoll(field[3], NULL, 10));
        putstr(&got, s);
        break;
    }
    case KS: putstr(&got, showFloat(b2f(hexu64(field[1])))); break;
    case KR: putbits(&got, roundTo(b2f(hexu64(field[1])), strtoll(field[2], NULL, 10))); break;
    case KP: {
        size_t n;
        unsigned char *t = unhex(field[1], &n);
        // a block of exactly n bytes, so reading past the text shows up under the sanitizer
        unsigned char *c = rawalloc(n);
        memcpy(c, t, n);
        free(t);
        f64 out;
        i64 code = rt_parse_float(c, (i64)n, &out);
        putint(&got, code);
        bputs(&got, " ");
        putbits(&got, out);
        break;
    }
    case KB: runbig(); break;
    }
}

static const char *expected(int kind) {
    static Buf e;
    if (kind == KP) {
        e.n = 0;
        bputs(&e, field[2]);
        bputs(&e, " ");
        bputs(&e, field[3]);
        return e.p;
    }
    return field[nfield - 1];
}

static void check(char *line) {
    int kind;
    switch (line[0]) {
    case 'F': kind = KF; break;
    case 'S': kind = KS; break;
    case 'R': kind = KR; break;
    case 'P': kind = KP; break;
    case 'B': kind = KB; break;
    default: fprintf(stderr, "bad line: %.80s\n", line); exit(2);
    }
    static Buf copy;
    copy.n = 0;
    bputs(&copy, line);
    nfield = 0;
    for (char *p = line; nfield < 8;) {
        field[nfield++] = p;
        p = strchr(p, ' ');
        if (!p) break;
        *p++ = 0;
    }
    arena_reset();
    got.n = 0;
    bputs(&got, "");
    jmp_buf jb;
    failjmp = &jb;
    if (setjmp(jb) == 0) {
        runcase(kind);
    } else {
        got.n = 0;
        bputs(&got, "!");
        bhex(&got, failmsg, failmsglen);
    }
    failjmp = NULL;
    int changed = argschanged();
    ncases[kind]++;
    const char *want = expected(kind);
    if (changed || strcmp(got.p, want) != 0) {
        if (nbad[kind]++ < 10) {
            printf("MISMATCH %s: %.300s\n   got: %.300s%s\n", kindname[kind], copy.p, got.p,
                   changed ? "  (an argument was changed)" : "");
        }
    }
}

static void selftest(long *bad) {
    // bigHash: equal values give equal hashes whatever the computation
    unsigned long long x = 88172645463325252ULL;
    for (int i = 0; i < 20000; i++) {
        arena_reset();
        Big *a = bigOf(0);
        for (int k = 0; k < i % 40; k++) {
            x ^= x << 13, x ^= x >> 7, x ^= x << 17;
            a = bigAdd(bigShl(a, 64), bigOf((i64)(x >> 1)));
        }
        if (x & 1) a = bigNeg(a);
        x ^= x << 13, x ^= x >> 7, x ^= x << 17;
        Big *b = bigShl(bigOf((i64)(x >> 2)), (i64)(x % 700));
        Big *c = bigSub(bigAdd(a, b), b);
        if (bigHash(a) != bigHash(c) || cmpBig(a, c) != 0) (*bad)++;
    }
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}

static int perf(void) {
    enum { N = 1000000 };
    static f64 xs[N];
    unsigned long long s = 0x2545F4914F6CDD1DULL;
    for (int i = 0; i < N; i++) {
        s ^= s << 13, s ^= s >> 7, s ^= s << 17;
        // ordinary values: magnitudes from 1e-10 to 1e10, and short decimals
        if (i % 2) {
            xs[i] = (f64)(long long)(s % 100000000) / 1000.0;
        } else {
            u64 e = 1023 - 33 + (s >> 58) % 67;
            xs[i] = b2f((s & ((1ULL << 52) - 1)) | e << 52);
        }
    }
    struct {
        const char *name;
        int fmt, prec;
    } fs[] = {{"shortest 'e' (-1)", 'e', -1}, {"shortest 'f' (-1)", 'f', -1}, {"'e' prec 6", 'e', 6},
              {"'f' prec 2", 'f', 2},         {"'e' prec 25", 'e', 25},       {"'f' prec 30", 'f', 30}};
    static char *texts[N];
    for (size_t k = 0; k < sizeof fs / sizeof fs[0]; k++) {
        double t0 = now();
        for (int i = 0; i < N; i++) {
            if (i % 10000 == 0) arena_reset();
            formatFloat(xs[i], fs[k].fmt, fs[k].prec);
        }
        printf("perf: formatFloat %-18s %6.0f ns\n", fs[k].name, (now() - t0) * 1e9 / N);
    }
    double t0 = now();
    for (int i = 0; i < N; i++) {
        if (i % 10000 == 0) arena_reset();
        showFloat(xs[i]);
    }
    printf("perf: showFloat                    %6.0f ns\n", (now() - t0) * 1e9 / N);
    arena_reset();
    for (int i = 0; i < N; i++) {
        char b[40];
        snprintf(b, sizeof b, "%.17g", xs[i]);
        texts[i] = strdup(b);
    }
    t0 = now();
    f64 sum = 0;
    for (int i = 0; i < N; i++) {
        f64 out;
        rt_parse_float((const u8 *)texts[i], (i64)strlen(texts[i]), &out);
        sum += out;
    }
    printf("perf: rt_parse_float (17 digits)   %6.0f ns (%g)\n", (now() - t0) * 1e9 / N, sum);
    for (int i = 0; i < N; i++) free(texts[i]);
    // big: 10000 decimal digits
    arena_reset();
    char *digits = malloc(10001);
    for (int i = 0; i < 10000; i++) {
        s ^= s << 13, s ^= s >> 7, s ^= s << 17;
        digits[i] = (char)('1' + s % 9);
    }
    t0 = now();
    Big *a = strToBig(str_new((const u8 *)digits, 10000));
    double tparse = now() - t0;
    t0 = now();
    Str *txt = showBig(a);
    double tshow = now() - t0;
    t0 = now();
    Big *p = bigMul(a, a);
    double tmul = now() - t0;
    t0 = now();
    Big *q = bigQuo(p, bigAdd(a, bigOf(1)));
    double tdiv = now() - t0;
    printf("perf: 10000 digits: parse %.2f ms, show %.2f ms, square %.2f ms, divide %.2f ms\n", tparse * 1e3,
           tshow * 1e3, tmul * 1e3, tdiv * 1e3);
    int ok = txt->len == 10000 && memcmp(txt->p, digits, 10000) == 0 && q->n > 0;
    free(digits);
    if (!ok) printf("perf: showBig(strToBig(s)) != s\n");
    return ok ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc > 1 && !strcmp(argv[1], "perf")) return perf();
    long selfbad = 0;
    selftest(&selfbad);
    if (selfbad) printf("MISMATCH selftest: %ld bigHash/cmpBig failures\n", selfbad);
    char *line = NULL;
    size_t cap = 0;
    ssize_t len;
    long lines = 0, end = -1;
    while ((len = getline(&line, &cap, stdin)) > 0) {
        if (line[len - 1] == '\n') line[--len] = 0;
        lines++;
        if (!strncmp(line, "END ", 4)) {
            end = atol(line + 4);
            break;
        }
        check(line);
    }
    long total = 0, bad = selfbad;
    for (int k = 0; k < NKINDS; k++) {
        printf("%-10s %9ld cases, %ld mismatches\n", kindname[k], ncases[k], nbad[k]);
        total += ncases[k];
        bad += nbad[k];
    }
    if (end != lines) {
        printf("the input ended early: %ld lines, END said %ld\n", lines, end);
        bad++;
    }
    if (nonatomic) {
        printf("%ld rt_alloc calls were not ATOMIC\n", nonatomic);
        bad++;
    }
    printf("total      %9ld cases, %ld mismatches\n", total, bad);
    return bad ? 1 : 0;
}
