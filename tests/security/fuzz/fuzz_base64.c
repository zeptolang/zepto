// Fuzzer of base64.c. The first byte says what the rest is: bytes to encode and decode again, or a text to decode. What the
// decoder takes must be exactly what the encoder writes for the result, but for the padding that may be missing with url=true;
// what it refuses is looked at by a slow decoder of its own. The vector loops and the plain ones (plain64.c) must agree.
#include "host.h"
#include <stdlib.h>
#include <string.h>

Str *base64_encode_(Str *s, i64 url), *base64_decode_(Str *s, i64 url);
Str *plain_encode_(Str *s, i64 url), *plain_decode_(Str *s, i64 url);

typedef struct In {
    Str *s;
    i64 url;
    Str *(*f)(Str *, i64);
    u8 *out;
    i64 n;
} In;

static void call(void *arg) { // the result is copied out: host_run frees what f has made
    In *in = arg;
    Str *r = in->f(in->s, in->url);
    in->out = malloc((size_t)r->len + 1), in->n = r->len;
    memcpy(in->out, r->p, (size_t)r->len);
}

static Str *run(In *in, const u8 *p, i64 n, i64 url, Str *(*f)(Str *, i64)) { // in a block of exactly n bytes, for ASan
    u8 *copy = malloc((size_t)n);
    memcpy(copy, p, (size_t)n);
    Str s = {.p = copy, .len = n};
    *in = (In){&s, url, f, 0, 0};
    Str *msg = host_run(call, in);
    free(copy);
    return msg;
}

static bool right(const u8 *p, i64 n, i64 url) { // is p a text that the decoder has to take?
    i64 pad = 0;
    while (n > 0 && p[n - 1] == '=') n--, pad++;
    int last = 0;
    for (i64 i = 0; i < n; i++) {
        u8 c = p[i];
        last = c >= 'A' && c <= 'Z' ? c - 'A' : c >= 'a' && c <= 'z' ? c - 'a' + 26 : c >= '0' && c <= '9' ? c - '0' + 52 : c == (url ? '-' : '+') ? 62 : c == (url ? '_' : '/') ? 63 : -1;
        if (last < 0) return false;
    }
    if (n % 4 == 1 || (n % 4 == 2 && last % 16) || (n % 4 == 3 && last % 4)) return false;
    return (url && pad == 0) || (n + pad) % 4 == 0 ? pad < 3 : false;
}

int LLVMFuzzerTestOneInput(const u8 *data, size_t size) {
    if (size < 1) return 0;
    i64 url = data[0] & 1, n = (i64)size - 1;
    const u8 *p = data + 1;
    In a, b;
    if (data[0] & 2) {
        if (run(&a, p, n, url, base64_encode_) || run(&b, p, n, url, plain_encode_)) host_bug("the encoder refuses something");
        if (a.n != b.n || memcmp(a.out, b.out, (size_t)a.n)) host_bug("two encoders disagree");
        if (!right(a.out, a.n, url)) host_bug("the encoder writes a text that is not Base64");
        In back;
        if (run(&back, a.out, a.n, url, base64_decode_)) host_bug("the decoder refuses what the encoder wrote");
        if (back.n != n || memcmp(back.out, p, (size_t)n)) host_bug("something else comes back");
        free(back.out);
    } else {
        char said[200] = "";
        Str *m = run(&a, p, n, url, base64_decode_);
        if (m) memcpy(said, m->p, m->len < 199 ? (size_t)m->len : 199);
        Str *k = run(&b, p, n, url, plain_decode_);
        if (!m != !k || (k && (k->len != (i64)strlen(said) || memcmp(k->p, said, (size_t)k->len)))) host_bug("two decoders disagree");
        if (!m != right(p, n, url)) host_bug(m ? "the decoder refuses a right text" : "the decoder takes a wrong text");
        if (!m) {
            In again;
            if (a.n != b.n || memcmp(a.out, b.out, (size_t)a.n)) host_bug("two decoders give different bytes");
            run(&again, a.out, a.n, url, base64_encode_);
            if (again.n > n || memcmp(again.out, p, (size_t)again.n)) host_bug("two texts for the same bytes");
            free(again.out);
        }
    }
    free(a.out), free(b.out);
    return 0;
}
