// Finding rows (index.h). Tables that lie in the shared memory have trees instead: vindex.c.
#include "index.h"
#include "store.h"
#include "view.h"

u64 rt_hash(Desc *d, u64 v);

// --- by id ---

#define LEAF 64
#define LEAVES 512
#define LEAF_BITS 6
#define SPAN_BITS 15

static void *zeroed(u64 size) {
    void *p = store_alloc(size);
    if (p) memset(p, 0, size);
    return p;
}

// The first range that is not below at.
static i64 span_from(Ids *x, i64 at) {
    if (x->n == 0 || at <= x->spans[0].at) return 0;
    u64 guess = (u64)at - (u64)x->spans[0].at;
    if (guess < (u64)x->n && x->spans[guess].at == at) return (i64)guess; // there is no gap before it
    i64 lo = 0, hi = x->n;
    while (lo < hi) {
        i64 m = lo + (hi - lo) / 2;
        if (x->spans[m].at < at) lo = m + 1;
        else hi = m;
    }
    return lo;
}

static Row *leaf_of(Ids *x, i64 id) {
    i64 at = id >> SPAN_BITS, i = span_from(x, at);
    if (i == x->n || x->spans[i].at != at) return 0;
    return x->spans[i].leaves[id >> LEAF_BITS & (LEAVES - 1)];
}

Row flat_get(Ids *x, i64 id) {
    Row *leaf = leaf_of(x, id);
    return leaf ? leaf[id & (LEAF - 1)] : 0;
}

bool ids_room(Ids *x, i64 id) {
    if (UNLIKELY(view_on)) return vids_room(&x->tree, id);
    i64 at = id >> SPAN_BITS, i = span_from(x, at);
    if (i == x->n || x->spans[i].at != at) {
        if (x->n == x->cap) {
            i64 cap = (i64)(store_size((x->cap ? 2 * (u64)x->cap : 4) * sizeof(Span)) / sizeof(Span));
            Span *b = store_alloc((u64)cap * sizeof(Span));
            if (!b) return false;
            if (x->n) memcpy(b, x->spans, x->n * sizeof(Span));
            if (x->spans) store_free(x->spans);
            x->spans = b, x->cap = cap;
        }
        Row **leaves = zeroed(LEAVES * 8);
        if (!leaves) return false;
        memmove(x->spans + i + 1, x->spans + i, (x->n - i) * sizeof(Span));
        x->spans[i] = (Span){at, leaves}, x->n++;
    }
    Row **leaf = &x->spans[i].leaves[id >> LEAF_BITS & (LEAVES - 1)];
    if (!*leaf) *leaf = zeroed(LEAF * 8);
    return *leaf != 0;
}

bool ids_place(Ids *x, i64 id) { return view_on ? byid_place(&x->tree, id) : leaf_of(x, id) != 0; }

void ids_set(Ids *x, i64 id, Row r) {
    if (UNLIKELY(view_on)) return vids_set(&x->tree, id, r);
    leaf_of(x, id)[id & (LEAF - 1)] = r;
}

static bool all_zero(const void *p, i64 words) {
    for (i64 i = 0; i < words; i++)
        if (((const u64 *)p)[i]) return false;
    return true;
}

void ids_trim(Ids *x, i64 id) {
    if (UNLIKELY(view_on)) return; // the places go with the view
    i64 at = id >> SPAN_BITS, i = span_from(x, at);
    if (i == x->n || x->spans[i].at != at) return;
    Row **leaves = x->spans[i].leaves, **leaf = &leaves[id >> LEAF_BITS & (LEAVES - 1)];
    if (!*leaf || !all_zero(*leaf, LEAF)) return;
    store_free(*leaf), *leaf = 0;
    if (!all_zero(leaves, LEAVES)) return;
    store_free(leaves);
    memmove(x->spans + i, x->spans + i + 1, (x->n - i - 1) * sizeof(Span));
    if (--x->n == 0) store_free(x->spans), x->spans = 0, x->cap = 0;
}

Row ids_after(Ids *x, i64 id, bool first) {
    if (first) id = INT64_MIN;
    else if (id == INT64_MAX) return 0;
    else id++;
    if (UNLIKELY(view_on)) return vids_after(&x->tree, id);
    i64 at = id >> SPAN_BITS, i = span_from(x, at), k = 0, m = 0;
    if (i < x->n && x->spans[i].at == at) k = id >> LEAF_BITS & (LEAVES - 1), m = id & (LEAF - 1);
    for (; i < x->n; i++, k = 0)
        for (; k < LEAVES; k++, m = 0) {
            Row *leaf = x->spans[i].leaves[k];
            for (; leaf && m < LEAF; m++)
                if (leaf[m]) return leaf[m];
        }
    return 0;
}

void ids_all(Ids *x, i64 n, const void **out) {
    if (UNLIKELY(view_on)) return byid_all(&x->tree, out);
    for (i64 i = 0; n; i++)
        for (i64 k = 0; n && k < LEAVES; k++) {
            Row *leaf = x->spans[i].leaves[k];
            for (i64 m = 0; leaf && n && m < LEAF; m++)
                if (leaf[m]) *out++ = leaf[m], n--;
        }
}

void ids_free(Ids *x) {
    if (UNLIKELY(view_on)) {
        byid_free(space_view(), &x->tree, 0, 0, 0), *x = (Ids){0};
        return;
    }
    for (i64 i = 0; i < x->n; i++) {
        for (i64 k = 0; k < LEAVES; k++)
            if (x->spans[i].leaves[k]) store_free(x->spans[i].leaves[k]);
        store_free(x->spans[i].leaves);
    }
    if (x->spans) store_free(x->spans);
    *x = (Ids){0};
}

// --- the rows with one value ---
// One row stands in the slot itself. A few are an array. Many are a list of such arrays, so that none is long: a row that
// comes or goes moves at most PART others, however many there are.

enum { T_ROW, T_FEW, T_MANY, TAG = 3 };
#define PART 510 // rows: with its head a part is 4 KB

typedef struct Few {
    i64 n, cap;
    Row rows[];
} Few;

typedef struct Part {
    i64 first; // the id of its first row, or a lower one
    Few *few;
} Part;

typedef struct Many {
    i64 n, nparts, cap; // n: rows
    Part parts[];
} Many;

#define FEW(ref) ((Few *)((ref) & ~(u64)TAG))
#define MANY(ref) ((Many *)((ref) & ~(u64)TAG))

static i64 rows_n(u64 ref) { return (ref & TAG) == T_ROW ? ref != 0 : (ref & TAG) == T_FEW ? FEW(ref)->n : MANY(ref)->n; }

static Row rows_first(u64 ref) {
    return (ref & TAG) == T_ROW ? (Row)ref : (ref & TAG) == T_FEW ? FEW(ref)->rows[0] : MANY(ref)->parts[0].few->rows[0];
}

static i64 position(Few *f, i64 id) { // of the first row whose id is not below
    if (f->n == 0 || (i64)f->rows[f->n - 1][0] < id) return f->n;
    i64 lo = 0, hi = f->n - 1;
    while (lo < hi) {
        i64 m = lo + (hi - lo) / 2;
        if ((i64)f->rows[m][0] < id) lo = m + 1;
        else hi = m;
    }
    return lo;
}

static i64 part_of(Many *m, i64 id) { // the last part that begins at or before id, or the first
    i64 lo = 0, hi = m->nparts - 1;
    if (m->parts[hi].first <= id) return hi;
    while (lo < hi) {
        i64 k = lo + (hi - lo + 1) / 2;
        if (m->parts[k].first <= id) lo = k;
        else hi = k - 1;
    }
    return lo;
}

static Few *few_new(i64 need) {
    u64 size = store_size(sizeof(Few) + 8 * (u64)need);
    Few *f = store_alloc(size);
    if (f) f->n = 0, f->cap = (i64)((size - sizeof(Few)) / 8);
    return f;
}

static void few_put(Few *f, i64 at, Row r) {
    memmove(f->rows + at + 1, f->rows + at, (f->n - at) * 8);
    f->rows[at] = r, f->n++;
}

static Few *few_resized(Few *f, i64 cap) { // or 0, and f stays
    Few *b = few_new(cap);
    if (!b) return 0;
    memcpy(b->rows, f->rows, f->n * 8), b->n = f->n;
    store_free(f);
    return b;
}

static bool many_room(Many **m) { // for one more part
    Many *x = *m;
    if (x->nparts < x->cap) return true;
    u64 size = store_size(sizeof(Many) + 2 * (u64)x->cap * sizeof(Part));
    Many *b = store_alloc(size);
    if (!b) return false;
    memcpy(b, x, sizeof(Many) + x->nparts * sizeof(Part));
    b->cap = (i64)((size - sizeof(Many)) / sizeof(Part));
    store_free(x);
    *m = b;
    return true;
}

static bool many_add(u64 *ref, Row r) {
    Many *m = MANY(*ref);
    i64 id = (i64)r[0], k = part_of(m, id);
    Few *f = m->parts[k].few;
    i64 at = position(f, id);
    if (at < f->n && f->rows[at] == r) return true;
    if (f->n == f->cap && f->n < PART) {
        if (!(f = few_resized(f, PART))) return false;
        m->parts[k].few = f;
    }
    if (f->n >= PART) {
        if (!many_room(&m)) return false;
        *ref = (u64)m | T_MANY;
        i64 keep = k == m->nparts - 1 && at == f->n ? f->n : f->n / 2; // rows that come in the order of their ids fill the parts
        Few *g = few_new(PART);
        if (!g) return false;
        memcpy(g->rows, f->rows + keep, (f->n - keep) * 8), g->n = f->n - keep, f->n = keep;
        memmove(m->parts + k + 2, m->parts + k + 1, (m->nparts - k - 1) * sizeof(Part));
        m->parts[k + 1] = (Part){g->n ? (i64)g->rows[0][0] : id, g}, m->nparts++;
        if (at > keep || g->n == 0) f = g, at -= keep, k++;
    }
    few_put(f, at, r);
    if (at == 0) m->parts[k].first = id;
    m->n++;
    return true;
}

static bool rows_add(u64 *ref, Row r) {
    if ((*ref & TAG) == T_MANY) return many_add(ref, r);
    if ((*ref & TAG) == T_ROW) {
        Row one = (Row)*ref;
        if (one == r) return true;
        Few *f = few_new(2);
        if (!f) return false;
        bool before = (i64)one[0] < (i64)r[0];
        f->rows[0] = before ? one : r, f->rows[1] = before ? r : one, f->n = 2;
        *ref = (u64)f | T_FEW;
        return true;
    }
    Few *f = FEW(*ref);
    i64 at = position(f, (i64)r[0]);
    if (at < f->n && f->rows[at] == r) return true;
    if (f->n >= PART) {
        Many *m = store_alloc(sizeof(Many) + 4 * sizeof(Part));
        if (!m) return false;
        m->n = f->n, m->nparts = 1, m->cap = 4, m->parts[0] = (Part){(i64)f->rows[0][0], f};
        u64 many = (u64)m | T_MANY;
        if (!many_add(&many, r)) {
            store_free(MANY(many));
            return false;
        }
        *ref = many;
        return true;
    }
    if (f->n == f->cap) {
        i64 cap = f->cap + f->cap / 2 + 1;
        if (!(f = few_resized(f, cap < PART ? cap : PART))) return false;
        *ref = (u64)f | T_FEW;
    }
    few_put(f, at, r);
    return true;
}

static bool rows_have(u64 ref, Row r) {
    if ((ref & TAG) == T_ROW) return (Row)ref == r;
    Few *f = (ref & TAG) == T_FEW ? FEW(ref) : MANY(ref)->parts[part_of(MANY(ref), (i64)r[0])].few;
    i64 at = position(f, (i64)r[0]);
    return at < f->n && f->rows[at] == r;
}

bool rows_hold(const Rows *rows, Row r) { return rows->n && rows_have(rows->ref, r); }

static void many_cut(u64 *ref, Row r) {
    Many *m = MANY(*ref);
    i64 k = part_of(m, (i64)r[0]);
    Few *f = m->parts[k].few;
    i64 at = position(f, (i64)r[0]);
    memmove(f->rows + at, f->rows + at + 1, (f->n - at - 1) * 8);
    f->n--, m->n--;
    i64 gone = f->n == 0 ? k : -1;
    if (f->n && f->n < PART / 4) { // a part that has become small joins a neighbour if the two leave room for others
        i64 into = k > 0 && m->parts[k - 1].few->n + f->n <= PART * 3 / 4 ? k - 1
                 : k + 1 < m->nparts && m->parts[k + 1].few->n + f->n <= PART * 3 / 4 ? k : -1;
        if (into >= 0 && m->parts[into].few->cap >= PART) {
            Few *a = m->parts[into].few, *b = m->parts[into + 1].few;
            memcpy(a->rows + a->n, b->rows, b->n * 8), a->n += b->n;
            gone = into + 1;
        }
    }
    if (gone >= 0) {
        store_free(m->parts[gone].few);
        memmove(m->parts + gone, m->parts + gone + 1, (m->nparts - gone - 1) * sizeof(Part)), m->nparts--;
    }
    if (m->nparts == 1) {
        *ref = (u64)m->parts[0].few | T_FEW;
        store_free(m);
    }
}

static void few_cut(u64 *ref, Row r) {
    Few *f = FEW(*ref);
    i64 at = position(f, (i64)r[0]);
    memmove(f->rows + at, f->rows + at + 1, (f->n - at - 1) * 8);
    if (--f->n == 1) {
        *ref = (u64)f->rows[0];
        store_free(f);
    } else if (f->n < f->cap / 4 && f->cap > 8) {
        Few *b = few_resized(f, f->cap / 2);
        if (b) *ref = (u64)b | T_FEW;
    }
}

static void rows_free(u64 ref) {
    if ((ref & TAG) == T_FEW) store_free(FEW(ref));
    if ((ref & TAG) != T_MANY) return;
    Many *m = MANY(ref);
    for (i64 i = 0; i < m->nparts; i++) store_free(m->parts[i].few);
    store_free(m);
}

Row walk_next(Walk *w) {
    if (UNLIKELY(view_on)) return vwalk_next(w);
    u64 ref = w->rows.ref;
    if ((ref & TAG) == T_ROW) return w->at++ == 0 ? (Row)ref : 0;
    Few *f = (ref & TAG) == T_FEW ? FEW(ref) : MANY(ref)->parts[w->part].few;
    if (w->at == f->n) {
        if ((ref & TAG) == T_FEW || w->part + 1 == MANY(ref)->nparts) return 0;
        f = MANY(ref)->parts[++w->part].few, w->at = 0;
    }
    return f->rows[w->at++];
}

void rows_copy(const Rows *rows, u64 *out) {
    if (UNLIKELY(view_on)) return vrows_copy(rows, out);
    if ((rows->ref & TAG) == T_MANY) {
        Many *m = MANY(rows->ref);
        for (i64 i = 0; i < m->nparts; out += m->parts[i++].few->n) memcpy(out, m->parts[i].few->rows, m->parts[i].few->n * 8);
    } else if ((rows->ref & TAG) == T_FEW) memcpy(out, FEW(rows->ref)->rows, rows->n * 8);
    else if (rows->ref) *out = rows->ref;
}

// --- values ---

static bool boxed(Desc *d) { return d->kind == K_INT || d->kind == K_FLOAT || d->kind == K_BOOL || d->kind == K_OPT; }

u64 hash_of(Desc *d, u64 v) {
    while (d->kind == K_OPT) {
        if (v == 0) return 0x9E3779B97F4A7C15;
        d = d->args[0], v = boxed(d) ? *(u64 *)v : v;
    }
    return rt_hash(d, v);
}

// Reports whether v == v (false for NaN and any value holding NaN, or a function).
// Such values can never match a lookup or unique check, so indexes never store them.
bool reflexive(Desc *d, u64 v) {
    switch (d->kind) {
    case K_INT: case K_BOOL: case K_STR: case K_BIG: case K_STRUCT:
        return true;
    case K_FLOAT: {
        f64 f = bits_float(v);
        return f == f;
    }
    case K_OPT:
        return v == 0 || reflexive(d->args[0], boxed(d->args[0]) ? *(u64 *)v : v);
    case K_TUPLE:
        for (i64 i = 0; i < d->n; i++)
            if (!reflexive(d->args[i], ((u64 *)v)[i])) return false;
        return true;
    case K_ENUM: {
        u64 *e = (u64 *)v;
        Variant *k = (Variant *)d->args[1 + e[0]];
        for (i64 i = 0; i < k->n; i++)
            if (!reflexive(k->args[i], e[1 + i])) return false;
        return true;
    }
    case K_LIST: {
        List *l = (List *)v;
        for (i64 i = 0; i < l->len; i++)
            if (!reflexive(d->args[0], list_get(l, i))) return false;
        return true;
    }
    case K_FN:
        return false;
    default:
        return rt_eq(d, v, v) != 0;
    }
}

// --- the table of values ---
// The last bits of a hash choose the segment, the first ones the place in it. The slots after that place are searched one
// after the other; when one becomes empty, those behind it move up, so nothing is left of a value that is gone.

#define SEG_MAX 1023 // slots: a segment is a page then
#define SEG_MIN 15

static u64 home(Seg *g, u64 h) { return (h >> 32) * g->size >> 32; }

static Seg *seg_new(u32 size, u32 bits) {
    Seg *g = zeroed(sizeof(Seg) + size * sizeof(Slot));
    if (g) g->size = size, g->bits = bits;
    return g;
}

static void seg_put(Seg *g, Slot s) {
    u64 i = home(g, s.h);
    while (g->s[i].rows) i = i + 1 == g->size ? 0 : i + 1;
    g->s[i] = s, g->n++;
}

static void seg_cut(Seg *g, u64 i) {
    for (u64 j = i;;) {
        j = j + 1 == g->size ? 0 : j + 1;
        if (!g->s[j].rows) break;
        u64 k = home(g, g->s[j].h);
        if (i <= j ? i < k && k <= j : i < k || k <= j) continue; // it stands behind its place, but not before the hole
        g->s[i] = g->s[j], i = j;
    }
    g->s[i] = (Slot){0, 0}, g->n--;
}

Index *index_new(Desc *d, i64 col, Ids *rows) {
    if (UNLIKELY(view_on)) return vindex_new(d, col, &rows->tree);
    Index *x = zeroed(sizeof(Index));
    if (!x) return 0;
    x->d = d, x->col = col;
    x->dir = store_alloc(8);
    Seg *g = seg_new(SEG_MIN, 0);
    if (!x->dir || !g) {
        if (x->dir) store_free(x->dir);
        if (g) store_free(g);
        store_free(x);
        return 0;
    }
    x->dir[0] = g;
    return x;
}

void index_free(Index *x) {
    if (UNLIKELY(view_on)) return vindex_free(x);
    for (i64 i = 0; i < (i64)1 << x->bits; i++) {
        Seg *g = x->dir[i];
        if (i >> g->bits) continue; // it was met before
        for (u64 k = 0; k < g->size; k++) rows_free(g->s[k].rows);
    }
    for (i64 i = ((i64)1 << x->bits) - 1; i >= 0; i--)
        if (!(i >> x->dir[i]->bits)) store_free(x->dir[i]); // the entries behind it have been looked at
    store_free(x->dir);
    store_free(x);
}

static Seg *seg_of(Index *x, u64 h) { return x->dir[h & (((u64)1 << x->bits) - 1)]; }

static void point(Index *x, u64 low, Seg *g) { // all entries that end with these bits
    for (u64 i = low & (((u64)1 << g->bits) - 1); i < (u64)1 << x->bits; i += (u64)1 << g->bits) x->dir[i] = g;
}

// Makes room in a full segment: a larger one while it is small, two of the same size after that.
static bool seg_grow(Index *x, u64 h) {
    Seg *g = seg_of(x, h);
    // (Values whose hashes do not differ would split for ever: a segment then grows beyond a page.)
    if (g->size < SEG_MAX || ((i64)1 << x->bits) > 64 + x->n / 8) {
        Seg *b = seg_new(g->size * 2 + 1, g->bits);
        if (!b) return false;
        for (u64 i = 0; i < g->size; i++)
            if (g->s[i].rows) seg_put(b, g->s[i]);
        point(x, h, b);
        store_free(g);
        return true;
    }
    if (g->bits == x->bits) {
        Seg **dir = store_alloc((u64)16 << x->bits);
        if (!dir) return false;
        memcpy(dir, x->dir, (u64)8 << x->bits), memcpy(dir + ((u64)1 << x->bits), x->dir, (u64)8 << x->bits);
        store_free(x->dir);
        x->dir = dir, x->bits++;
    }
    Seg *a = seg_new(g->size, g->bits + 1), *b = seg_new(g->size, g->bits + 1);
    if (!a || !b) {
        if (a) store_free(a);
        if (b) store_free(b);
        return false;
    }
    for (u64 i = 0; i < g->size; i++)
        if (g->s[i].rows) seg_put(g->s[i].h >> g->bits & 1 ? b : a, g->s[i]);
    u64 low = h & (((u64)1 << g->bits) - 1);
    point(x, low, a), point(x, low | (u64)1 << g->bits, b);
    store_free(g);
    return true;
}

// Two halves that are nearly empty become one again.
static void seg_shrink(Index *x, u64 h) {
    Seg *g = seg_of(x, h);
    if (g->n >= g->size / 8) return;
    if (g->bits == 0) {
        if (g->size <= SEG_MIN) return;
    } else {
        Seg *o = seg_of(x, h ^ (u64)1 << (g->bits - 1));
        if (o->bits != g->bits || o->n + g->n >= o->size / 2) return;
        for (u64 i = 0; i < g->size; i++)
            if (g->s[i].rows) seg_put(o, g->s[i]);
        o->bits--;
        point(x, h, o);
        store_free(g);
        return;
    }
    Seg *b = seg_new(g->size / 2, 0); // the only one
    if (!b) return;
    for (u64 i = 0; i < g->size; i++)
        if (g->s[i].rows) seg_put(b, g->s[i]);
    point(x, h, b);
    store_free(g);
}

// The slot of a value, or 0. The value of a slot is that of its first row.
static Slot *slot_of(Index *x, u64 v, u64 h) {
    Seg *g = seg_of(x, h);
    for (u64 i = home(g, h); g->s[i].rows; i = i + 1 == g->size ? 0 : i + 1) {
        if (g->s[i].h != h) continue;
        u64 there = filed(rows_first(g->s[i].rows), x->col);
        if (there == v || rt_eq(x->d, there, v)) return &g->s[i]; // both equal themselves
    }
    return 0;
}

void index_rows(Index *x, u64 v, Rows *out) {
    if (UNLIKELY(view_on)) return vindex_rows(x, v, out);
    out->n = 0, out->ref = 0;
    if (x->d->kind != K_INT && !reflexive(x->d, v)) return; // most columns that are searched have numbers
    Slot *s = slot_of(x, v, hash_of(x->d, v));
    if (s) out->n = rows_n(s->rows), out->ref = s->rows;
}

bool index_add(Index *x, u64 v, Row r) {
    if (UNLIKELY(view_on)) return index_add_in(space_view(), x, v, r);
    if (!reflexive(x->d, v)) return true;
    u64 h = hash_of(x->d, v);
    Slot *s = slot_of(x, v, h);
    if (s) return rows_add(&s->rows, r);
    Seg *g = seg_of(x, h);
    while (g->n >= g->size - g->size / 4) {
        if (!seg_grow(x, h)) {
            if (g->n + 1 < g->size) break; // full, but there is a place
            return false;
        }
        g = seg_of(x, h);
    }
    seg_put(g, (Slot){h, (u64)r}), x->n++;
    return true;
}

void index_cut(Index *x, u64 v, Row r) {
    if (UNLIKELY(view_on)) return vindex_cut(x, v, r);
    if (!reflexive(x->d, v)) return;
    u64 h = hash_of(x->d, v);
    Seg *g = seg_of(x, h);
    for (u64 i = home(g, h); g->s[i].rows; i = i + 1 == g->size ? 0 : i + 1) {
        Slot *s = &g->s[i];
        if (s->h != h || !rows_have(s->rows, r)) continue;
        if ((s->rows & TAG) == T_ROW) {
            seg_cut(g, i), x->n--;
            seg_shrink(x, h);
            return;
        }
        // While a row moves it stands under two values, and their hashes may be the same: another row tells which this is.
        Walk w;
        walk(&w, &(Rows){.ref = s->rows});
        Row o = walk_next(&w);
        if (o == r) o = walk_next(&w);
        if (!rt_eq(x->d, filed(o, x->col), v)) continue;
        if ((s->rows & TAG) == T_FEW) few_cut(&s->rows, r);
        else many_cut(&s->rows, r);
        return;
    }
}

bool index_single(Index *x, i64 rows) { return view_on ? byval_single(x->ids) : x->n == rows; }
