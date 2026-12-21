// Fuzzer of fetch.c: what a server sends as its answer (heads, chunks, trailers, gzip) and what is made of an address.
// The first byte: bits 0-2 how the answer is cut, bits 3-4 how it ends (0 orderly, 1 cut, 2 a reset), bit 5 the
// request is a HEAD, bit 6 the input is an address. An answer is read whole and in pieces: the same must come out.
#include "fetch.c"

#include "host.h"
#include <stdio.h>
#include <stdlib.h>

Str *showInt(i64 v);

typedef struct Memory {
    const u8 *p;
    i64 n, at;
    u32 seed;
    int cut, end;
    bool turn;
} Memory;

static i64 mem_start(Wire *w) { (void)w; return 0; }
static i64 mem_read(Wire *w, u8 *p, i64 n) {
    Memory *m = w->state;
    if (m->at == m->n) return m->end == 1 ? WIRE_CUT : m->end == 2 ? -104 : 0;
    if (m->cut >= 0 && (m->turn = !m->turn)) return WIRE_WANT_READ;
    m->seed = m->seed * 1664525 + 1013904223;
    i64 k = m->cut < 0 ? m->n : m->cut == 0 ? 1 : 1 + (m->seed >> 8) % (1u << 2 * m->cut);
    if (k > n) k = n;
    if (k > m->n - m->at) k = m->n - m->at;
    memcpy(p, m->p + m->at, k);
    m->at += k;
    return k;
}
static i64 mem_write(Wire *w, const u8 *p, i64 n) { (void)w, (void)p; return n; }
static void mem_close(Wire *w) { (void)w; }
static i64 no_wait(FdWait *w, i64 n, i64 ms) {
    (void)ms;
    for (i64 i = 0; i < n; i++) w[i].ready = w[i].want;
    return n;
}

typedef struct In {
    Memory m;
    bool head;
    char *out;
    i64 nout;
} In;

static void put(In *in, Str *s) {
    in->out = realloc(in->out, in->nout + s->len + 1);
    memcpy(in->out + in->nout, s->p, s->len);
    in->nout += s->len;
}

static void read_it(void *arg) {
    In *in = arg;
    rt_wait_loop = no_wait;
    Http *h = rt_alloc(sizeof(Http), SCAN);
    h->until = rt_now() + 20000000000, h->local = S("L"), h->remote = S("R");
    h->w = (Wire){.fd = -1, .state = &in->m, .start = mem_start, .read = mem_read, .write = mem_write, .close = mem_close};
    Response *a = 0;
    Str *why = 0;
    i64 r = converse(h, S("GET / HTTP/1.1\r\n\r\n"), S(""), in->head, false, !in->head, &a, &why);
    if (r != 1) {
        put(in, S("error: ")), put(in, why ? why : showInt(r));
        return;
    }
    put(in, showInt(a->status)), put(in, a->type), put(in, S("\n"));
    void *hs = a->headers;
    i64 n = *(i64 *)hs;
    for (i64 i = map_next(hs, 0, n); i >= 0; i = map_next(hs, i + 1, n)) put(in, (Str *)map_key(hs, i)), put(in, S("=")), put(in, (Str *)map_val(hs, i)), put(in, S("\n"));
    put(in, a->body); // not h->keep: whether bytes behind the end have come already is chance, pool_take looks again
}

static void ask_url(void *arg) { // whatever the address is made of, the request has one line for the target and no other
    In *in = arg;
    Address *a = address_parse(str_new(in->m.p, in->m.n));
    if (!a) return;
    static const Desc sd = {K_STR, 0};
    void *m = map_new((Desc *)&sd, SCAN, SCAN);
    bool gz;
    Str *s = build_request(a, S("GET"), S(""), m, 0, 0, &gz);
    i64 lines = 0, spaces = 0;
    for (i64 i = 0; i < s->len; i++) {
        if (s->p[i] == '\n') lines++;
        if (!lines && s->p[i] == ' ') spaces++;
        if ((s->p[i] < ' ' && s->p[i] != '\r' && s->p[i] != '\n') || s->p[i] == 0x7f) host_bug("a control character in a request");
        if (s->p[i] == '\r' && (i + 1 == s->len || s->p[i + 1] != '\n')) host_bug("a lone CR in a request");
    }
    if (lines != 5 || spaces != 2) fprintf(stderr, "%.*s", (int)s->len, s->p), host_bug("an address changes the lines of a request");
}

int LLVMFuzzerTestOneInput(const u8 *data, size_t size) {
    if (size < 1) return 0;
    u8 *copy = malloc(size), o = data[0];
    memcpy(copy, data + 1, size - 1);
    In a = {{copy, (i64)size - 1, 0, 1, -1, (o >> 3) % 4 % 3, false}, o & 32, 0, 0}, b = a;
    if (o & 64) {
        host_run(ask_url, &a);
        free(copy);
        return 0;
    }
    b.m.cut = o & 7;
    Str *e = host_run(read_it, &a);
    if (e) host_bug("an answer raised an error");
    if (host_peak > (u64)120 << 20) host_bug("more than 120 MB for one answer");
    e = host_run(read_it, &b);
    if (e) host_bug("an answer in pieces raised an error");
    if (a.nout != b.nout || memcmp(a.out, b.out, a.nout)) {
        fprintf(stderr, "--- at once\n%.*s\n--- in pieces\n%.*s\n", (int)a.nout, a.out, (int)b.nout, b.out);
        host_bug("the answer depends on how it arrives");
    }
    free(a.out), free(b.out), free(copy);
    return 0;
}
