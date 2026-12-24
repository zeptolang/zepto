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
        Map *m = (Map *)(image.p + o);
        i64 n = m->count, step = d->kind == K_MAP ? 2 : 1;
        if (!n) return true;
        u64 es = (u64)((u8 *)map_entries(m) - image.p), idx = (u64)((u8 *)m->idx - image.p);
        bool second = m->rest & (MAP_LARGE | MAP_FAR), one = m->rest & MAP_ONE;
        if ((m->more & MAP_PAIR) != step - 1) failc("internal error: a set with the entries of a map"); // its keys would stay in the heap unseen
        if ((!one && !link(o + offsetof(Map, es), es)) || (second && !link(o + offsetof(Map, idx), idx))) return false;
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

// A list of texts, without the buffer: the size is easy to find, and texts that stand one behind the other in a block, as
// they do in a list that was read from a row, are copied together.
static bool pack_texts(List *l, u64 *out) {
    Str **e = l->data;
    i64 n = l->len;
    u64 size = sizeof(List) + 8 * (u64)n;
#define ROOM(s) ((sizeof(Str) + (u64)(s)->len + 7) & ~(u64)7)
    for (i64 i = 0; i < n; i++)
        if (e[i]->len > 1) size += ROOM(e[i]);
    u8 *b = store_alloc(size);
    if (!b) return false;
    List *r = (List *)b;
    *r = *l, r->cap = n, r->data = n ? r + 1 : 0;
    Str **to = (Str **)(r + 1);
    u8 *at = (u8 *)(to + n);
    for (i64 i = 0; i < n;) {
        Str *s = e[i];
        if (s->len <= 1) {
            to[i++] = str_new(s->p, s->len);
            continue;
        }
        u64 run = ROOM(s);
        i64 k = i + 1;
        if (s->p == (u8 *)(s + 1))
            for (; k < n && (u8 *)e[k] == (u8 *)s + run && e[k]->len > 1 && e[k]->p == (u8 *)(e[k] + 1); k++) run += ROOM(e[k]);
        if (k > i + 1) memcpy(at, s, (u64)((u8 *)e[k - 1] - (u8 *)s));
        put_text(at + ((u8 *)e[k - 1] - (u8 *)s), at + ((u8 *)e[k - 1] - (u8 *)s), e[k - 1]);
        for (; i < k; i++) {
            Str *t = (Str *)(at + ((u8 *)e[i] - (u8 *)s));
            t->p = (u8 *)(t + 1), to[i] = t;
        }
        at += run;
    }
#undef ROOM
    *out = (u64)b;
    return true;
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
    if (d->kind == K_LIST && d->args[0]->kind == K_STR) return pack_texts((List *)v, out);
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

// The end of the buffer from `from` on is the value of a column, and `at` the word that leads there. It moves to a block of its own.
static bool move_out(u64 from, u64 at, u64 first_link, void *(*take_block)(u64 size), i64 shift, u64 *size) {
    u64 n = image.n - from;
    u64 *b = take_block ? take_block(8 + n) : 0;
    if (take_block && !b) return false;
    *size += 8 + n;
    if (b) memcpy(b + 1, image.p + from, n); // the first word belongs to who gave the block
    for (u64 i = first_link; b && i < links.n; i++) {
        u64 to = *(u64 *)(image.p + links.p[i]) - from + (u64)(b + 1) + (u64)shift;
        if (links.p[i] == at) *(u64 *)(image.p + at) = to;
        else *(u64 *)((u8 *)(b + 1) + links.p[i] - from) = to;
    }
    image.n = from, links.n = first_link;
    return true;
}

bool store_pack_row(Desc *row, const u64 *r, i64 head, const u64 *(*kept)(i64 c), void *(*take_block)(u64 size), i64 shift, u64 *size, u64 **out) {
    i64 ncols = row->n;
    image.n = links.n = jobs.n = 0;
    u64 begin = take(8 * (u64)(head + ncols));
    bool ok = begin == 0;
    if (ok) memset(image.p, 0, 8 * (u64)head), memcpy(image.p + 8 * head, r, 8 * (u64)ncols);
    for (i64 c = 0; ok && c < ncols; c++) {
        u64 at = 8 * (u64)(head + c), from = image.n, first_link = links.n;
        const u64 *same = kept(c);
        if (same) {
            *(u64 *)(image.p + at) = (u64)same;
            continue;
        }
        ok = later(row->args[2 + 2 * c], r[c], at);
        while (ok && jobs.n) {
            Job j = jobs.p[--jobs.n];
            ok = put(j.d, j.v, j.at);
        }
        if (ok && image.n - from > ROW_FAR) ok = move_out(from, at, first_link, take_block, shift, size);
    }
    u8 *b = ok && take_block ? take_block(image.n) : 0;
    if (ok) *size += image.n;
    if (b) {
        u64 first = *(u64 *)b;
        memcpy(b, image.p, image.n);
        *(u64 *)b = first; // it belongs to who gave the block
        for (u64 i = 0; i < links.n; i++) *(u64 *)(b + links.p[i]) += (u64)b + (u64)shift;
        *out = (u64 *)b;
    }
    shrink((void **)&image.p, &image.cap), shrink((void **)&links.p, &links.cap), shrink((void **)&jobs.p, &jobs.cap);
    return ok && (b || !take_block);
}

// --- copies of packed values ---
// A clone has everything at the same offsets as the block that it was made from, so one walk through the clone serves both:
// it moves the pointers when the clone is made, and later it compares them with those that the program could change.

typedef struct Twins {
    u8 *b, *c; // the block that was cloned, and its clone
    u64 size;
    bool compare;
} Twins;

#define AT(base, o) (*(u64 *)((base) + (o)))

// The word at the offset o of the clone is a pointer or something that needs none. The offset that it points to, 0 if it does
// not point into the block (at 0 stands the value itself, and nothing points to that), -1 if the program has changed it.
static i64 follow(Twins *t, u64 o) {
    u64 w = AT(t->c, o);
    if (t->compare) {
        u64 in = w - (u64)t->c;
        if (in >= t->size) return AT(t->b, o) == w ? 0 : -1;
        return AT(t->b, o) == (u64)t->b + in ? (i64)in : -1;
    }
    u64 in = w - (u64)t->b;
    if (in >= t->size) return 0;
    AT(t->c, o) = (u64)t->c + in;
    return (i64)in;
}

static bool text_at(Twins *t, u64 o) {
    if (!t->compare) ((Str *)(t->c + o))->p = t->c + o + sizeof(Str);
    return true;
}

static bool words(Twins *t, u64 o, u64 size) { return !t->compare || memcmp(t->b + o, t->c + o, size) == 0; }

// n values of one type, `step` words apart. What has something inside becomes a job.
static bool twins(Twins *t, Desc *d, u64 o, i64 n, i64 step) {
    while (d->kind == K_OPT && !boxed(d->args[0])) d = d->args[0];
    if (scalar(d)) {
        if (step == 1) return words(t, o, 8 * (u64)n);
        for (i64 i = 0; i < n; i++, o += 8 * (u64)step)
            if (!words(t, o, 8)) return false;
        return true;
    }
    for (i64 i = 0; i < n; i++, o += 8 * (u64)step) {
        i64 to = follow(t, o);
        if (to < 0) return false;
        if (to == 0) continue;
        if (d->kind != K_BIG && !(d->kind == K_STR ? text_at(t, (u64)to) : later(d, (u64)to, 0))) return false;
    }
    return true;
}

static bool inside(Twins *t, Desc *d, u64 o) {
    switch (d->kind) {
    case K_STR:
        return text_at(t, o);
    case K_OPT:
        return twins(t, d->args[0], o, 1, 1);
    case K_LIST: {
        List *l = (List *)(t->c + o);
        if (!words(t, o + offsetof(List, len), 8)) return false;
        i64 data = follow(t, o + offsetof(List, data));
        if (data <= 0) return data == 0;
        if (l->esz != 8) return words(t, (u64)data, (u64)(l->len * l->esz));
        return twins(t, d->args[0], (u64)data, l->len, 1);
    }
    case K_SET:
    case K_MAP: {
        Map *m = (Map *)(t->c + o);
        if (!words(t, o, offsetof(Map, es)) || !words(t, o + offsetof(Map, rest), 8)) return false;
        i64 es = m->rest & MAP_ONE ? (i64)(o + offsetof(Map, one)) : follow(t, o + offsetof(Map, es)), step = d->kind == K_MAP ? 2 : 1;
        if (es <= 0) return es == 0;
        if (!t->compare && m->rest & (MAP_LARGE | MAP_FAR)) follow(t, o + offsetof(Map, idx)); // the index and the tags follow from the entries
        for (i64 k = 0; k < step; k++)
            if (!twins(t, d->args[k], (u64)es + 8 * (u64)k, m->count, step)) return false;
        return true;
    }
    case K_TUPLE:
    case K_STRUCT:
        for (i64 i = 0; i < d->n; i++)
            if (!twins(t, d->kind == K_TUPLE ? d->args[i] : d->args[2 + 2 * i], o + 8 * (u64)i, 1, 1)) return false;
        return true;
    case K_ENUM: {
        if (!words(t, o, 8)) return false;
        Variant *k = (Variant *)d->args[1 + AT(t->c, o)];
        for (i64 i = 0; i < k->n; i++)
            if (!twins(t, k->args[i], o + 8 * (u64)(1 + i), 1, 1)) return false;
        return true;
    }
    }
    return true;
}

static bool all_of(Twins *t, Desc *d) {
    while (d->kind == K_OPT && !boxed(d->args[0])) d = d->args[0];
    jobs.n = 0;
    bool ok = inside(t, d, 0);
    while (ok && jobs.n) {
        Job j = jobs.p[--jobs.n];
        ok = inside(t, j.d, j.v);
    }
    shrink((void **)&jobs.p, &jobs.cap);
    return ok;
}

bool store_clone(Desc *d, u64 v, u64 *out) {
    Twins t = {.b = store_block(d, v)};
    if (!t.b) {
        *out = v;
        return true;
    }
    if (!(t.c = store_alloc(t.size = store_room(t.b)))) return false;
    memcpy(t.c, t.b, t.size);
    if (!all_of(&t, d)) {
        store_free(t.c);
        return false;
    }
    *out = (u64)t.c;
    return true;
}

bool store_same(Desc *d, u64 v, u64 clone) {
    Twins t = {.b = store_block(d, v), .c = store_block(d, clone), .compare = true};
    if (!t.b || !t.c) return v == clone;
    t.size = store_room(t.c);
    return all_of(&t, d);
}
