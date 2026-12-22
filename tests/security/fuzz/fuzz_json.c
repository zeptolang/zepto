// Fuzzer of json.c: parse_json by the fast parser and by the tree, the body of a request, and the writer: what is
// written must be read back as the same value. The first byte picks the type.
// Built with OLD=DIR (build.sh) it also asks another version of json.c and compares.
#include "desc.h"
#include "host.h"
#include "json.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void *json_request(Str *body, bool form, List *keys, List *values);
u64 json_parse(Str *text, Desc *d);
Str *json_write(Desc *d, u64 v, i64 indent);
void *map_new(Desc *kd, i64 kkind, i64 vkind);
i64 strEq(Str *a, Str *b);
#ifdef OLD
void *old_json_request(Str *body, bool form, List *keys, List *values);
u64 old_json_parse(Str *text, Desc *d);
u64 old_json_conv(void *n, Desc *d);
#endif

static u64 no_text(void) { return (u64)S(""); }
static u64 zero(void) { return 0; }
static u64 no_list(void) { return (u64)list_new(0, 8, SCAN); }
static Str *small(u64 v) { return (i64)v > 1000 ? S("is too large") : 0; }

static Desc *make(i64 kind, i64 n, Desc *a, Desc *b, Desc *c) {
    Desc *d = rt_alloc((2 + 4) * 8, SCAN);
    d->kind = kind, d->n = n;
    if (a) d->args[0] = a;
    if (b) d->args[1] = b;
    if (c) d->args[2] = c;
    return d;
}

// struct T { a: str = "", n: int, f: float = 0.0, b: bool = false, o: str?, l: [int] = [], m: {str: [float]}?, s: {str}?, t: (int, str)?, g: big?, kids: [T] = [] }
static Desc *type(int which) {
    Desc *i = make(K_INT, 0, 0, 0, 0), *f = make(K_FLOAT, 0, 0, 0, 0), *b = make(K_BOOL, 0, 0, 0, 0), *s = make(K_STR, 0, 0, 0, 0), *g = make(K_BIG, 0, 0, 0, 0);
    enum { N = 11 };
    u64 *t = rt_alloc((3 + 4 * N) * 8, SCAN);
    static const char *names[N] = {"a", "n", "f", "b", "o", "l", "m", "s", "t", "g", "kids"};
    Desc *of[N] = {s, i, f, b, make(K_OPT, 1, s, 0, 0), make(K_LIST, 1, i, 0, 0), make(K_OPT, 1, make(K_MAP, 2, s, make(K_LIST, 1, f, 0, 0), 0), 0, 0),
                   make(K_OPT, 1, make(K_SET, 1, s, 0, 0), 0, 0), make(K_OPT, 1, make(K_TUPLE, 2, i, s, 0), 0, 0), make(K_OPT, 1, g, 0, 0), make(K_LIST, 1, (Desc *)t, 0, 0)};
    t[0] = K_STRUCT, t[1] = N, t[2] = (u64)S("T");
    for (int k = 0; k < N; k++) t[3 + 2 * k] = (u64)str_c(names[k]), t[4 + 2 * k] = (u64)of[k], t[3 + 2 * N + k] = (u64)zero;
    t[3 + 2 * N] = (u64)no_text, t[3 + 2 * N + 1] = 0, t[3 + 2 * N + 5] = t[3 + 2 * N + 10] = (u64)no_list;
    t[3 + 3 * N + 1] = (u64)small;
    switch (which) {
    case 0: return (Desc *)t;
    case 1: return make(K_LIST, 1, (Desc *)t, 0, 0);
    case 2: return make(K_MAP, 2, i, g, 0);
    case 3: return make(K_LIST, 1, make(K_LIST, 1, make(K_LIST, 1, f, 0, 0), 0, 0), 0, 0);
    case 4: return make(K_LIST, 1, s, 0, 0);
    case 5: return make(K_SET, 1, make(K_TUPLE, 3, i, b, s), 0, 0);
    case 6: return f;
    default: return make(K_LIST, 1, make(K_OPT, 1, i, 0, 0), 0, 0);
    }
}

typedef struct In {
    const u8 *p;
    i64 n;
    int which, how;
    char out[1 << 16]; // what it came to: the JSON of the value
    i64 nout;
} In;

static void put(In *in, Str *s) {
    in->nout = s->len < (i64)sizeof in->out ? s->len : (i64)sizeof in->out;
    memcpy(in->out, s->p, in->nout);
}

static void parse(void *arg) {
    In *in = arg;
    Desc *d = type(in->which);
    Str *s = str_new(in->p, in->n);
    u64 v;
    switch (in->how) {
#ifdef OLD
    case 2: v = old_json_parse(s, d); break;
    case 3: v = old_json_conv(old_json_request(s, false, 0, 0), d); break;
#endif
    case 0: v = json_parse(s, d); break;
    default: v = json_conv(json_request(s, false, 0, 0), d);
    }
    Str *w = json_write(d, v, 0);
    if (in->how == 0) { // read again: the same value, the same text
        Str *again = json_write(d, json_parse(w, d), 0), *pretty = json_write(d, json_parse(json_write(d, v, 2), d), 0);
        if (!strEq(w, again) || !strEq(w, pretty)) {
            fprintf(stderr, "%.*s\n%.*s\n%.*s\n", (int)w->len, w->p, (int)again->len, again->p, (int)pretty->len, pretty->p);
            host_bug("JSON that is written is not read as the same value");
        }
    }
    put(in, w);
}

static void go(In *in, int how) {
    in->how = how;
    Str *e = host_run(parse, in);
    if (e) in->out[0] = '!', memcpy(in->out + 1, e->p, e->len), in->nout = 1 + e->len;
}

static void same(In *a, In *b, const char *what) {
    if (a->nout == b->nout && !memcmp(a->out, b->out, a->nout)) return;
    fprintf(stderr, "--- %.*s\n--- %.*s\n", (int)a->nout, a->out, (int)b->nout, b->out);
    host_bug(what);
}

int LLVMFuzzerTestOneInput(const u8 *data, size_t size) {
    static In a, b;
    if (size < 1) return 0;
    u8 *copy = malloc(size);
    memcpy(copy, data + 1, size - 1);
    a.p = b.p = copy, a.n = b.n = (i64)size - 1, a.which = b.which = data[0] % 8;
    go(&a, 0), go(&b, 1);
    // the body of a request differs only in what it refuses: ints beyond 2^53
    if (!(b.out[0] == '!' && memmem(b.out, b.nout, "too large: whole numbers", 24))) same(&a, &b, "parse_json and a request read different values");
#ifdef OLD
    static In c;
    c = b, go(&c, 3), same(&c, &b, "the versions differ (request)");
    go(&c, 2), same(&c, &a, "the versions differ (parse_json)");
#endif
    free(copy);
    return 0;
}
