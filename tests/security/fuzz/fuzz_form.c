// Fuzzer of form.c: media types, multipart forms, cookies. The first byte says what the rest is.
// Built with -DOLD="old_form.c" (build.sh, OLD=DIR) it also asks another version of form.c and compares.
#include "form.c"

#include "host.h"
#include <stdio.h>
#include <stdlib.h>
#ifdef OLD
#define media_type_of old_media_type_of
#define multipart_form old_multipart_form
#define cookie_ old_cookie_
#define set_cookie_ old_set_cookie_
Str *old_media_type_of(Str *v, Str **boundary);
bool old_multipart_form(Str *body, Str *boundary, i64 maxMemory, List *keys, List *vals, List *fnames, List *files);
Str *old_cookie_(void *headers, Str *name);
#undef media_type_of
#undef multipart_form
#undef cookie_
#undef set_cookie_
#endif

typedef struct In {
    const u8 *p;
    i64 n;
    int kind;
} In;

static void add_text(Buf *b, Str *s) {
    if (!s) {
        buf_c(b, "none;");
        return;
    }
    buf_str(b, showInt(s->len)), buf_c(b, ":"), buf_str(b, s), buf_c(b, ";");
}

typedef Str *(*Media)(Str *, Str **);
typedef bool (*Multi)(Str *, Str *, i64, List *, List *, List *, List *);
typedef Str *(*Cookie)(void *, Str *);

static Str *ask(In *in, Media media, Multi multi, Cookie cookie) {
    Str *s = str_new(in->p, in->n), *bound;
    Buf b = {0};
    if (in->kind == 0) {
        add_text(&b, media(s, &bound)), add_text(&b, bound);
    } else if (in->kind == 1) {
        List *k = list_new(0, 8, SCAN), *v = list_new(0, 8, SCAN), *f = list_new(0, 8, SCAN), *u = list_new(0, 8, SCAN);
        if (!multi(s, S("XX"), in->n & 1 ? 3000 : 1 << 20, k, v, f, u)) buf_c(&b, "no form");
        for (i64 i = 0; i < k->len; i++) {
            add_text(&b, ((Str **)k->data)[i]);
            List *l = ((List **)v->data)[i];
            for (i64 j = 0; j < l->len; j++) add_text(&b, ((Str **)l->data)[j]);
        }
        for (i64 i = 0; i < f->len; i++) {
            Str **x = ((Str ***)u->data)[i];
            add_text(&b, ((Str **)f->data)[i]), add_text(&b, x[0]), add_text(&b, x[1]), add_text(&b, x[2]);
        }
    } else {
        void *h = text_map();
        map_set(h, (u64)S("cookie"), (u64)s);
        add_text(&b, cookie(h, S("a"))), add_text(&b, cookie(h, S("s")));
    }
    return buf_done(&b);
}

static void set(void *arg) { // a cookie that is set can never end its line, whatever it is made of
    In *in = arg;
    void *h = text_map();
    i64 at = 0, age = in->n;
    while (at < in->n && in->p[at] != '=') at++;
    set_cookie_(h, str_new(in->p, at), str_new(in->p + at, in->n - at), &age);
    u64 *c = map_find(h, (u64)S("Set-Cookie"));
    if (!c) host_bug("no Set-Cookie");
    Str *s = (Str *)*c;
    for (i64 i = 0; i < s->len; i++)
        if (s->p[i] < ' ' || s->p[i] == 0x7f) host_bug("a control character in Set-Cookie");
}

static void run(void *arg) {
    In *in = arg;
    Str *now = ask(in, media_type_of, multipart_form, cookie_);
#ifdef OLD
    Str *old = ask(in, old_media_type_of, old_multipart_form, old_cookie_);
    if (!strEq(old, now)) {
        fprintf(stderr, "--- old\n%.*s\n--- new\n%.*s\n", (int)old->len, old->p, (int)now->len, now->p);
        host_bug("the versions differ");
    }
#endif
    (void)now;
}

int LLVMFuzzerTestOneInput(const u8 *data, size_t size) {
    if (size < 1) return 0;
    u8 *copy = malloc(size);
    memcpy(copy, data + 1, size - 1);
    In in = {copy, (i64)size - 1, data[0] % 4};
    host_run(in.kind == 3 ? set : run, &in);
    free(copy);
    return 0;
}
