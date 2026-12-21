// A value as one block (store.h).
//
// The block is put together in a buffer that is used again and again. While it grows there, pointers into it are offsets,
// and a list remembers where they stand; when the size is known the block is allocated, the buffer copied, and they become
// addresses. The value itself is the beginning of the block. What is inside of what is a list of jobs and no recursion,
// so a value may be as deep as it likes.
#include "store.h"
#include "strings.h"

u64 map_packed(void *m); // map.c
void map_pack(void *m, u8 *out);

typedef struct MapHead { // the beginning of the struct in map.c
    i64 count, n, cap;
    u64 *es;
    u32 *idx;
} MapHead;

typedef struct Job { // a value whose word belongs at an offset
    Desc *d;
    u64 v, at;
} Job;

static struct {
    u8 *p;
    u64 n, cap;
} image;
static struct {
    u64 *p;
    u64 n, cap;
} links; // offsets of the words that hold offsets
static struct {
    Job *p;
    u64 n, cap;
} jobs;

static bool grow(void **p, u64 *cap, u64 used, u64 need) { // in bytes
    u64 c = *cap ? *cap * 2 : 4000;
    while (c < used + need) c *= 2;
    c = store_size(c);
    void *b = store_alloc(c);
    if (!b) return false;
    if (used) memcpy(b, *p, used);
    if (*p) store_free(*p);
    *p = b, *cap = c;
    return true;
}

// The buffers do not stay large for one large value.
static void shrink(void **p, u64 *cap) {
    if (*cap > 1 << 20) store_free(*p), *p = 0, *cap = 0;
}

static bool scalar(Desc *d) { return d->kind == K_INT || d->kind == K_FLOAT || d->kind == K_BOOL || d->kind == K_FN; }
static bool boxed(Desc *d) { return d->kind == K_INT || d->kind == K_FLOAT || d->kind == K_BOOL || d->kind == K_OPT; }

static u64 take(u64 size) { // an offset, or -1
    size = (size + 7) & ~(u64)7;
    if (image.n + size > image.cap && !grow((void **)&image.p, &image.cap, image.n, size)) return -1;
    u64 at = image.n;
    image.n += size;
    return at;
}

static bool link(u64 at, u64 to) { // the word at `at` points to the offset `to`
    if ((links.n + 1) * 8 > links.cap && !grow((void **)&links.p, &links.cap, links.n * 8, 8)) return false;
    *(u64 *)(image.p + at) = to;
    links.p[links.n++] = at;
    return true;
}

static bool later(Desc *d, u64 v, u64 at) {
    if (scalar(d)) {
        *(u64 *)(image.p + at) = v;
        return true;
    }
    if ((jobs.n + 1) * sizeof(Job) > jobs.cap && !grow((void **)&jobs.p, &jobs.cap, jobs.n * sizeof(Job), sizeof(Job))) return false;
    jobs.p[jobs.n++] = (Job){d, v, at};
    return true;
}

static void put_text(u8 *to, u8 *stands, Str *s) { // the struct at `to`; its block is, or will be, at `stands`
    Str *r = (Str *)to;
    r->len = s->len, r->p = (u8 *)((u64)stands + sizeof(Str));
    u64 end = (sizeof(Str) + (u64)s->len + 7) & ~(u64)7;
    *(u64 *)(to + end - 8) = 0; // the bytes behind the text
    memcpy(to + sizeof(Str), s->p, s->len);
}

#define ROOT (~(u64)0)

// Writes v to the end of the buffer and its offset to the word at `at`; or v itself if it needs no block.
static bool put(Desc *d, u64 v, u64 at) {
    u64 o;
#define PLAIN(w) do { *(u64 *)(image.p + at) = (w); return true; } while (0)
#define TAKE(size) do { if ((o = take(size)) == (u64)-1 || (at != ROOT && !link(at, o))) return false; } while (0)
    while (d->kind == K_OPT && v && !boxed(d->args[0])) d = d->args[0];
    switch (d->kind) {
    case K_STR: {
        Str *s = (Str *)v;
        if (s->len <= 1) PLAIN((u64)str_new(s->p, s->len));
        TAKE(sizeof(Str) + (u64)s->len);
        put_text(image.p + o, 0, s);
        return link(o + offsetof(Str, p), o + sizeof(Str));
    }
    case K_BIG:
        TAKE(sizeof(Big) + 8 * (u64)((Big *)v)->n);
        memcpy(image.p + o, (void *)v, sizeof(Big) + 8 * ((Big *)v)->n);
        return true;
    case K_OPT:
        if (!v) PLAIN(0);
        TAKE(8);
        return later(d->args[0], *(u64 *)v, o);
    case K_LIST: {
        List *l = (List *)v;
        u64 size = (u64)(l->len * l->esz);
        TAKE(sizeof(List) + size);
        List *r = (List *)(image.p + o);
        if (size & 7) *(u64 *)(image.p + image.n - 8) = 0;
        *r = *l, r->cap = l->len, r->data = 0;
        o += sizeof(List);
        if (!l->len) return true;
        memcpy(image.p + o, l->data, size);
        if (!link(o - sizeof(List) + offsetof(List, data), o)) return false;
        if (scalar(d->args[0])) return true;
        for (i64 i = l->len - 1; i >= 0; i--)
            if (!later(d->args[0], ((u64 *)l->data)[i], o + 8 * (u64)i)) return false;
        return true;
    }
    case K_SET:
    case K_MAP: {
        TAKE(map_packed((void *)v));
        map_pack((void *)v, image.p + o);
        MapHead *m = (MapHead *)(image.p + o);
        u64 es = (u64)((u8 *)m->es - image.p), idx = (u64)((u8 *)m->idx - image.p);
        i64 n = m->n, step = d->kind == K_MAP ? 2 : 1;
        if (m->idx && !link(o + offsetof(MapHead, idx), idx)) return false;
        m = (MapHead *)(image.p + o);
        if (n == 0) m->es = 0;
        else if (!link(o + offsetof(MapHead, es), es)) return false;
        for (i64 i = n - 1; i >= 0; i--)
            for (i64 k = step - 1; k >= 0; k--) {
                if (scalar(d->args[k])) continue;
                u64 w = es + 8 * (u64)(i * step + k);
                if (!later(d->args[k], *(u64 *)(image.p + w), w)) return false;
            }
        return true;
    }
    case K_TUPLE:
    case K_STRUCT:
        TAKE(8 * (u64)(d->n ? d->n : 1));
        if (!d->n) *(u64 *)(image.p + o) = 0;
        for (i64 i = d->n - 1; i >= 0; i--)
            if (!later(d->kind == K_TUPLE ? d->args[i] : d->args[2 + 2 * i], ((u64 *)v)[i], o + 8 * (u64)i)) return false;
        return true;
    case K_ENUM: {
        u64 *e = (u64 *)v;
        Variant *k = (Variant *)d->args[1 + e[0]];
        if (k->n == 0) PLAIN(v); // the one object of the variant
        TAKE(8 * (1 + (u64)k->n));
        *(u64 *)(image.p + o) = e[0];
        for (i64 i = k->n - 1; i >= 0; i--)
            if (!later(k->args[i], e[1 + i], o + 8 * (u64)(1 + i))) return false;
        return true;
    }
    }
    PLAIN(v);
#undef PLAIN
#undef TAKE
}

void *store_block(Desc *d, u64 v) {
    while (d->kind == K_OPT) {
        if (!v || boxed(d->args[0])) return (void *)v;
        d = d->args[0];
    }
    switch (d->kind) {
    case K_STR:
        return ((Str *)v)->len <= 1 ? 0 : (void *)v;
    case K_ENUM:
        return ((Variant *)d->args[1 + *(u64 *)v])->n == 0 ? 0 : (void *)v;
    case K_INT: case K_FLOAT: case K_BOOL: case K_FN:
        return 0;
    }
    return (void *)v;
}

bool store_pack(Desc *d, u64 v, u64 *out) {
    while (d->kind == K_OPT && v && !boxed(d->args[0])) d = d->args[0];
    if (scalar(d) || (d->kind == K_OPT && !v)) {
        *out = v;
        return true;
    }
    if (d->kind == K_STR) {
        Str *s = (Str *)v;
        if (s->len <= 1) {
            *out = (u64)str_new(s->p, s->len);
            return true;
        }
        u8 *b = store_alloc((sizeof(Str) + (u64)s->len + 7) & ~(u64)7);
        if (!b) return false;
        put_text(b, b, s);
        *out = (u64)b;
        return true;
    }
    if (d->kind == K_ENUM && !store_block(d, v)) {
        *out = v;
        return true;
    }
    image.n = links.n = jobs.n = 0;
    bool ok = put(d, v, ROOT);
    while (ok && jobs.n) {
        Job j = jobs.p[--jobs.n];
        ok = put(j.d, j.v, j.at);
    }
    u8 *b = ok ? store_alloc(image.n) : 0;
    if (b) {
        memcpy(b, image.p, image.n);
        for (u64 i = 0; i < links.n; i++) *(u64 *)(b + links.p[i]) += (u64)b;
        *out = (u64)b;
    }
    shrink((void **)&image.p, &image.cap), shrink((void **)&links.p, &links.cap), shrink((void **)&jobs.p, &jobs.cap);
    return b != 0;
}
