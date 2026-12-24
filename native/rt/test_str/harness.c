// Checks native/rt/strings.c and fmt.c against the answers of Go in cases.gz, read from stdin:
//
//	gzip -dc cases.gz | ./harness    compare every case, exit 1 on any mismatch
//
// The first part is a hosted stand-in for the rest of the runtime (memory, lists, errors).
#define _GNU_SOURCE
#include <math.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "rt.h"
#include "strings.h"

// --- shim ---

// rt.h declares these hidden, so libc cannot provide them (run.sh builds this file with
// -fno-tree-loop-distribute-patterns, so that the loops stay loops).
void *memcpy(void *d, const void *s, size_t n) {
    unsigned char *p = d;
    const unsigned char *q = s;
    while (n--) *p++ = *q++;
    return d;
}

void *memmove(void *d, const void *s, size_t n) {
    unsigned char *p = d;
    const unsigned char *q = s;
    if (p < q) {
        while (n--) *p++ = *q++;
    } else {
        while (n--) p[n] = q[n];
    }
    return d;
}

void *memset(void *d, int c, size_t n) {
    unsigned char *p = d;
    while (n--) *p++ = (unsigned char)c;
    return d;
}

int memcmp(const void *a, const void *b, size_t n) {
    const unsigned char *p = a, *q = b;
    for (; n--; p++, q++)
        if (*p != *q) return *p < *q ? -1 : 1;
    return 0;
}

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

// strings.c keeps the buffers of s += x (ATOMIC blocks) across cases, as the collector would:
// ATOMIC blocks live outside the arena and are never freed.
bool rt_arena_on = true;
#include "no_places.h"
void *rt_alloc(u64 size, int kind) {
    if (kind == ATOMIC || !rt_arena_on) {
        void *p = calloc(1, size ? size : 1);
        if (!p) abort();
        return p;
    }
    return rawalloc(size);
}

Str *str_buf(i64 len, u8 **p) {
    Str *s = rt_alloc(sizeof(Str), SCAN);
    u8 *b = rt_arena_on ? rawalloc((size_t)len) : rt_alloc((u64)len, ATOMIC);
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

List *list_new(i64 len, i64 esz, int kind) {
    (void)kind;
    List *l = rawalloc(sizeof(List));
    l->len = len;
    l->cap = len < 4 ? 4 : len;
    l->esz = esz;
    l->data = rawalloc((size_t)(l->cap * esz));
    return l;
}

void list_push(List *l, u64 w) {
    if (l->len == l->cap) {
        void *d = rawalloc((size_t)(2 * l->cap * 8));
        memcpy(d, l->data, (size_t)(l->len * 8));
        l->data = d;
        l->cap *= 2;
    }
    ((u64 *)l->data)[l->len++] = w;
}

bool rt_same_bytes(const u8 *a, const u8 *b, i64 n) { return memcmp(a, b, (size_t)n) == 0; }
i64 strEq(Str *a, Str *b) { return a->len == b->len && rt_same_bytes(a->p, b->p, a->len); }

void *rt_box(u64 w) {
    u64 *p = rawalloc(8);
    *p = w;
    return p;
}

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

_Noreturn void overflow(void) { failc("integer overflow (use big for larger values)"); }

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

// --- text helpers ---

typedef struct {
    char *p;
    size_t n, cap;
} Buf;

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
    return 0;
}

// The bytes of a hex string of n digits, as a Str in the arena.
static Str *unhex(const char *s, size_t n) {
    u8 *b;
    Str *r = str_buf((i64)(n / 2), &b);
    for (size_t i = 0; i < n / 2; i++) b[i] = (u8)(hexval(s[2 * i]) << 4 | hexval(s[2 * i + 1]));
    return r;
}

static Str *sarg(const char *f) { return unhex(f + 1, strlen(f + 1)); } // "-hex"
static i64 iarg(const char *f) { return strtoll(f, NULL, 10); }

static List *larg(const char *f) { // "L" hex,hex,...
    List *l = list_new(0, 8, SCAN);
    f++;
    if (!*f) return l;
    for (;;) {
        const char *c = strchr(f, ',');
        size_t n = c ? (size_t)(c - f) : strlen(f);
        list_push(l, (u64)unhex(f, n));
        if (!c) return l;
        f = c + 1;
    }
}

static f64 farg(const char *f) {
    u64 u = strtoull(f, NULL, 16);
    f64 x;
    memcpy(&x, &u, 8);
    return x;
}

static Buf got;

static void rs(Str *s) {
    bputs(&got, "s");
    bhex(&got, s->p, (size_t)s->len);
}
static void ri(i64 n) {
    char b[32];
    snprintf(b, sizeof b, "i%lld", (long long)n);
    bputs(&got, b);
}
static void rf(f64 x) {
    u64 u;
    memcpy(&u, &x, 8);
    char b[32];
    snprintf(b, sizeof b, "f%016llx", (unsigned long long)u);
    bputs(&got, b);
}
static void rl(Str **a, i64 n) {
    bputs(&got, "l");
    for (i64 i = 0; i < n; i++) {
        if (i) bputs(&got, ",");
        bhex(&got, a[i]->p, (size_t)a[i]->len);
    }
}
static void rlist(List *l) { rl(l->data, l->len); }

// --- cases ---

#define OP(name) (strcmp(op, name) == 0)

static void run(const char *op, char **a, int na) {
    (void)na;
    if (OP("quote")) rs(quote(sarg(a[0])));
    else if (OP("strAt")) rs(strAt(sarg(a[0]), iarg(a[1])));
    else if (OP("byteAt")) ri(byteAt(sarg(a[0]), iarg(a[1])));
    else if (OP("strBack")) rs(strBack(sarg(a[0]), iarg(a[1])));
    else if (OP("strSlice")) rs(strSlice(sarg(a[0]), iarg(a[1]), iarg(a[2]), iarg(a[3]), iarg(a[4]), iarg(a[5])));
    else if (OP("strChars")) rlist(strChars(sarg(a[0])));
    else if (OP("strCat")) rs(strCat(sarg(a[0]), sarg(a[1])));
    else if (OP("catTwice")) {
        Str *s = sarg(a[0]), *t = sarg(a[1]), *u = sarg(a[2]);
        Str *x = strCat(s, t);
        Str *y = strCat(x, u);
        Str *z = strCat(x, rt_cat(t, u));
        Str *w = strCat(y, u);
        Str *r[4] = {x, y, z, w};
        rl(r, 4);
    } else if (OP("strRepeat")) rs(strRepeat(sarg(a[0]), iarg(a[1])));
    else if (OP("strHasLower")) ri(strHasLower(sarg(a[0]), sarg(a[1])));
    else if (OP("strHas")) ri(strHas(sarg(a[0]), sarg(a[1])));
    else if (OP("ord")) ri(ord(sarg(a[0])));
    else if (OP("chr")) rs(chr(iarg(a[0])));
    else if (OP("hex")) rs(hex(iarg(a[0])));
    else if (OP("bin")) rs(bin(iarg(a[0])));
    else if (OP("oct")) rs(oct(iarg(a[0])));
    else if (OP("str_split")) rlist(str_split(sarg(a[0])));
    else if (OP("str_split_")) rlist(str_split_(sarg(a[0]), sarg(a[1])));
    else if (OP("str_split__")) rlist(str_split__(sarg(a[0]), sarg(a[1]), iarg(a[2])));
    else if (OP("str_splitlines")) rlist(str_splitlines(sarg(a[0])));
    else if (OP("str_strip")) rs(str_strip(sarg(a[0])));
    else if (OP("str_lstrip")) rs(str_lstrip(sarg(a[0])));
    else if (OP("str_rstrip")) rs(str_rstrip(sarg(a[0])));
    else if (OP("str_strip_")) rs(str_strip_(sarg(a[0]), sarg(a[1])));
    else if (OP("str_lstrip_")) rs(str_lstrip_(sarg(a[0]), sarg(a[1])));
    else if (OP("str_rstrip_")) rs(str_rstrip_(sarg(a[0]), sarg(a[1])));
    else if (OP("str_join")) rs(str_join(sarg(a[0]), larg(a[1])));
    else if (OP("str_replace")) rs(str_replace(sarg(a[0]), sarg(a[1]), sarg(a[2])));
    else if (OP("str_replace_")) rs(str_replace_(sarg(a[0]), sarg(a[1]), sarg(a[2]), iarg(a[3])));
    else if (OP("str_find")) ri(str_find(sarg(a[0]), sarg(a[1])));
    else if (OP("str_rfind")) ri(str_rfind(sarg(a[0]), sarg(a[1])));
    else if (OP("str_find_")) ri(str_find_(sarg(a[0]), sarg(a[1]), iarg(a[2])));
    else if (OP("str_count")) ri(str_count(sarg(a[0]), sarg(a[1])));
    else if (OP("str_startswith")) ri(str_startswith(sarg(a[0]), sarg(a[1])));
    else if (OP("str_endswith")) ri(str_endswith(sarg(a[0]), sarg(a[1])));
    else if (OP("str_removeprefix")) rs(str_removeprefix(sarg(a[0]), sarg(a[1])));
    else if (OP("str_removesuffix")) rs(str_removesuffix(sarg(a[0]), sarg(a[1])));
    else if (OP("str_upper")) rs(str_upper(sarg(a[0])));
    else if (OP("str_lower")) rs(str_lower(sarg(a[0])));
    else if (OP("str_capitalize")) rs(str_capitalize(sarg(a[0])));
    else if (OP("str_partition")) rl((Str **)str_partition(sarg(a[0]), sarg(a[1])), 3);
    else if (OP("str_bytes")) {
        List *l = str_bytes(sarg(a[0]));
        bputs(&got, "b");
        for (i64 i = 0; i < l->len; i++) {
            char b[16];
            snprintf(b, sizeof b, i ? ",%lld" : "%lld", (long long)((i64 *)l->data)[i]);
            bputs(&got, b);
        }
    } else if (OP("str_isdigit")) ri(str_isdigit(sarg(a[0])));
    else if (OP("str_isalpha")) ri(str_isalpha(sarg(a[0])));
    else if (OP("str_isalnum")) ri(str_isalnum(sarg(a[0])));
    else if (OP("str_isspace")) ri(str_isspace(sarg(a[0])));
    else if (OP("str_isupper")) ri(str_isupper(sarg(a[0])));
    else if (OP("str_islower")) ri(str_islower(sarg(a[0])));
    else if (OP("str_ljust")) rs(str_ljust(sarg(a[0]), iarg(a[1])));
    else if (OP("str_rjust")) rs(str_rjust(sarg(a[0]), iarg(a[1])));
    else if (OP("str_center")) rs(str_center(sarg(a[0]), iarg(a[1])));
    else if (OP("str_zfill")) rs(str_zfill(sarg(a[0]), iarg(a[1])));
    else if (OP("str_ljust_")) rs(str_ljust_(sarg(a[0]), iarg(a[1]), sarg(a[2])));
    else if (OP("str_rjust_")) rs(str_rjust_(sarg(a[0]), iarg(a[1]), sarg(a[2])));
    else if (OP("str_center_")) rs(str_center_(sarg(a[0]), iarg(a[1]), sarg(a[2])));
    else if (OP("strRuneLen")) ri(strRuneLen(sarg(a[0]), iarg(a[1])));
    else if (OP("strToInt")) ri(strToInt(sarg(a[0])));
    else if (OP("intBase")) ri(intBase(sarg(a[0]), iarg(a[1])));
    else if (OP("parse_int")) {
        i64 *o = parse_int(sarg(a[0]));
        if (o) ri(*o);
        else bputs(&got, "n");
    } else if (OP("parse_float")) {
        u64 *o = parse_float(sarg(a[0]));
        if (o) {
            f64 x;
            memcpy(&x, o, 8);
            rf(x);
        } else {
            bputs(&got, "n");
        }
    } else if (OP("strToFloat")) rf(strToFloat(sarg(a[0])));
    else if (OP("fmtStr")) rs(fmtStr(sarg(a[0]), sarg(a[1]), iarg(a[2]), iarg(a[3]), iarg(a[4])));
    else if (OP("fmtInt")) rs(fmtInt(iarg(a[0]), sarg(a[1]), iarg(a[2]), iarg(a[3]), iarg(a[4])));
    else if (OP("fmtBig")) rs(fmtBig(strToBig(sarg(a[0])), sarg(a[1]), iarg(a[2]), iarg(a[3]), iarg(a[4])));
    else if (OP("fmtFloat")) rs(fmtFloat(farg(a[0]), sarg(a[1]), iarg(a[2]), iarg(a[3]), iarg(a[4])));
    else {
        fprintf(stderr, "unknown function %s\n", op);
        exit(3);
    }
}

#define MAXF 16

typedef struct {
    char name[16];
    long cases, bad;
} Group;

static Group groups[16];
static int ng, ended;
static long total, bad, shown;

// one case; the answer goes to got
static void one(char **f, int nf) {
    jmp_buf jb;
    failjmp = &jb;
    if (setjmp(jb) == 0) {
        run(f[1], f + 2, nf - 3);
    } else {
        got.n = 0;
        bputs(&got, "!");
        bhex(&got, failmsg, failmsglen);
    }
    failjmp = NULL;
}

int main(void) {
    char *line = NULL;
    size_t cap = 0;
    ssize_t len;
    while ((len = getline(&line, &cap, stdin)) > 0) {
        if (line[len - 1] == '\n') line[--len] = 0;
        if (strcmp(line, "END") == 0) {
            ended = 1;
            break;
        }
        char *f[MAXF];
        int nf = 0;
        for (char *p = line;;) {
            f[nf++] = p;
            char *t = strchr(p, '\t');
            if (!t || nf == MAXF) break;
            *t = 0;
            p = t + 1;
        }
        if (nf < 3) {
            fprintf(stderr, "bad line\n");
            return 3;
        }
        int g;
        for (g = 0; g < ng && strcmp(groups[g].name, f[0]) != 0; g++) {
        }
        if (g == ng) {
            snprintf(groups[ng].name, sizeof groups[ng].name, "%s", f[0]);
            groups[ng].cases = groups[ng].bad = 0;
            ng++;
        }
        const char *want = f[nf - 1];
        got.n = 0;
        bputs(&got, "");
        one(f, nf);
        arena_reset();
        groups[g].cases++;
        total++;
        if (strcmp(got.p, want) != 0) {
            groups[g].bad++;
            bad++;
            if (shown++ < 20) {
                fprintf(stdout, "MISMATCH %s %s", f[0], f[1]);
                for (int i = 2; i < nf - 1; i++) fprintf(stdout, " %s", f[i]);
                fprintf(stdout, "\n   want %s\n    got %s\n", want, got.p);
            }
        }
    }
    for (int g = 0; g < ng; g++) printf("%-8s %ld cases, %ld mismatches\n", groups[g].name, groups[g].cases, groups[g].bad);
    printf("total %ld cases, %ld mismatches\n", total, bad);
    if (!ended) {
        printf("the input ended early\n");
        return 1;
    }
    return bad != 0;
}
