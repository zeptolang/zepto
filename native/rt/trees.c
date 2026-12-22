// Trees that keep their old versions (trees.h).
#include "trees.h"

// Where the node in *slot may be written; it becomes a copy if somebody else may look at it.
static inline void *own(Space *s, const void **slot, u64 size) {
    const u64 *n = *slot;
    if (n[0] >= s->since) return (u8 *)n + s->shift;
    u64 *w = s->take(s, size);
    memcpy(w, n, size);
    w[0] = s->now;
    *slot = (const u8 *)w - s->shift;
    s->drop(s, n);
    return w;
}

// --- by id ---

#define FAN 64
#define BITS 6

typedef struct INode {
    u64 made;
    u64 n; // children
    const void *p[FAN];
} INode;

static inline u64 key(i64 id) { return (u64)id ^ (u64)1 << 63; } // in the order of ids, also of negative ones

static inline bool covers(const ById *x, u64 k) { return x->top && k >> x->shift >> BITS == x->prefix; }

const void *byid_get(const ById *x, i64 id) {
    u64 k = key(id);
    if (!covers(x, k)) return 0;
    const INode *n = x->top;
    for (i64 b = x->shift; b; b -= BITS)
        if (!(n = n->p[k >> b & (FAN - 1)])) return 0;
    return n->p[k & (FAN - 1)];
}

static const void **all_below(const INode *n, i64 b, const void **out) {
    if (!b && n->n == FAN) return (const void **)memcpy(out, n->p, sizeof(n->p)) + FAN;
    for (u64 i = 0; i < FAN; i++) {
        if (!n->p[i]) continue;
        if (b) out = all_below(n->p[i], b - BITS, out);
        else *out++ = n->p[i];
    }
    return out;
}

void byid_all(const ById *x, const void **out) {
    if (x->top) all_below(x->top, x->shift, out);
}

static INode *fresh(Space *s, const void **slot) {
    INode *w = s->take(s, sizeof(INode));
    memset(w, 0, sizeof(INode));
    w->made = s->now;
    *slot = (const u8 *)w - s->shift;
    return w;
}

// The leaf for an id, to be written, with all nodes above it.
static INode *leaf_for(Space *s, ById *x, u64 k) {
    if (!x->top) x->shift = 0, x->prefix = k >> BITS, fresh(s, &x->top);
    while (!covers(x, k)) {
        const void *below = x->top;
        INode *w = fresh(s, &x->top);
        w->p[x->prefix & (FAN - 1)] = below, w->n = 1;
        x->prefix >>= BITS, x->shift += BITS;
    }
    INode *w = own(s, &x->top, sizeof(INode));
    for (i64 b = x->shift; b; b -= BITS) {
        const void **slot = &w->p[k >> b & (FAN - 1)];
        if (*slot) w = own(s, slot, sizeof(INode));
        else w->n++, w = fresh(s, slot);
    }
    return w;
}

void byid_room(Space *s, ById *x, i64 id) { leaf_for(s, x, key(id)); }

bool byid_place(const ById *x, i64 id) {
    u64 k = key(id);
    if (!covers(x, k)) return false;
    const INode *n = x->top;
    for (i64 b = x->shift; b; b -= BITS)
        if (!(n = n->p[k >> b & (FAN - 1)])) return false;
    return true;
}

void byid_set(Space *s, ById *x, i64 id, const void *row) {
    if (!row && !byid_get(x, id)) return;
    INode *w = leaf_for(s, x, key(id));
    const void **slot = &w->p[(u64)id & (FAN - 1)];
    w->n += (u64)(row != 0) - (u64)(*slot != 0);
    *slot = row;
}

void byid_trim(Space *s, ById *x, i64 id) {
    u64 k = key(id);
    if (!covers(x, k)) return;
    const INode *path[BYID_TALL];
    i64 d = 0, b = x->shift;
    path[0] = x->top;
    for (; b; b -= BITS, d++)
        if (!(path[d + 1] = path[d]->p[k >> b & (FAN - 1)])) return;
    i64 gone = 0; // so many nodes at the end of the path are empty, or have only the empty one below them
    while (gone <= d && path[d - gone]->n == (gone ? 1 : 0)) gone++;
    if (!gone) return;
    for (i64 i = d; i > d - gone; i--) s->drop(s, path[i]);
    if (gone > d) {
        x->top = 0;
        return;
    }
    INode *w = own(s, &x->top, sizeof(INode));
    for (b = x->shift, d -= gone; d > 0; d--, b -= BITS) w = own(s, &w->p[k >> b & (FAN - 1)], sizeof(INode));
    w->p[k >> b & (FAN - 1)] = 0, w->n--;
    while (x->shift && ((const INode *)x->top)->n == 1) { // one child is enough: the tree gets lower
        const INode *t = x->top;
        u64 i = 0;
        while (!t->p[i]) i++;
        x->top = t->p[i], x->prefix = x->prefix << BITS | i, x->shift -= BITS;
        s->drop(s, t);
    }
}

static void drop_below(Space *s, const INode *n, i64 b, void (*row)(void *, const void *), void *arg) {
    for (u64 i = 0; (b || row) && i < FAN; i++) {
        if (!n->p[i]) continue;
        if (b) drop_below(s, n->p[i], b - BITS, row, arg);
        else row(arg, n->p[i]);
    }
    s->drop(s, n);
}

void byid_free(Space *s, ById *x, void (*row)(void *, const void *), void *arg) {
    if (x->top) drop_below(s, x->top, x->shift, row, arg);
    *x = (ById){0};
}

void byid_scan(ByIdScan *c, const ById *x, i64 from) {
    u64 k = key(from);
    c->d = -1, c->leaf = (i32)(x->shift / BITS);
    if (!x->top || k >> x->shift >> BITS > x->prefix) return;
    if (!covers(x, k)) k = 0; // it is below all of them
    const INode *n = x->top;
    for (i64 b = x->shift; n; b -= BITS) {
        u32 i = (u32)(k >> b & (FAN - 1));
        c->node[++c->d] = n, c->at[c->d] = i;
        if (!b || !n->p[i]) break;
        c->at[c->d]++; // this child is entered now
        n = n->p[i];
    }
}

const void *byid_next(ByIdScan *c) {
    while (c->d >= 0) {
        const INode *n = c->node[c->d];
        u32 i = c->at[c->d];
        while (i < FAN && !n->p[i]) i++;
        c->at[c->d] = i + 1;
        if (i >= FAN) c->d--;
        else if (c->d == c->leaf) return n->p[i];
        else c->node[++c->d] = n->p[i], c->at[c->d] = 0;
    }
    return 0;
}

// --- by the hash of a value ---
// A key of an inner node is not above the lowest pair of its child, and above all pairs of the child before.

enum { LEAF = BYVAL_RUN, INNER = 29 };

typedef struct BNode {
    u64 made;
    u32 n, leaf;
    Pair k[]; // LEAF pairs; or INNER keys, then INNER children, then INNER numbers of pairs
} BNode;

#define SIZE(leaf) (sizeof(BNode) + ((leaf) ? LEAF * sizeof(Pair) : (INNER * (sizeof(Pair) + 12) + 7) / 8 * 8))
#define KID(b, i) (((const BNode *const *)((b)->k + INNER))[i])
#define KIDS(w) ((const void **)((w)->k + INNER))
#define PAIRS(b) ((u32 *)((const void **)((b)->k + INNER) + INNER))
#define READ(w) ((const void *)((const u8 *)(w) - s->shift))

static inline u128 whole(Pair k) { return (u128)k.h << 64 | key(k.id); }
static inline bool same(Pair a, Pair b) { return a.h == b.h && a.id == b.id; }

static inline u32 lower(const BNode *b, Pair k) { // how many keys are below k; without a jump that depends on them
    u32 lo = 0, n = b->n;
    u128 x = whole(k);
    if (!n) return 0;
    for (; n > 1; n -= n / 2) lo += whole(b->k[lo + n / 2 - 1]) < x ? n / 2 : 0;
    return lo + (whole(b->k[lo]) < x);
}

static inline u32 child(const BNode *b, Pair k) { // the one in which k belongs
    u32 i = lower(b, k);
    return i < b->n && same(b->k[i], k) ? i : i ? i - 1 : 0;
}

static u32 total(const BNode *b) {
    u32 sum = b->leaf ? b->n : 0;
    for (u32 i = 0; !b->leaf && i < b->n; i++) sum += PAIRS(b)[i];
    return sum;
}

static BNode *new_node(Space *s, u32 leaf) {
    BNode *w = s->take(s, SIZE(leaf));
    w->made = s->now, w->n = 0, w->leaf = leaf;
    return w;
}

static BNode *own_node(Space *s, const void **slot) { return own(s, slot, SIZE(((const BNode *)*slot)->leaf)); }

static void open_at(BNode *w, u32 i) {
    memmove(w->k + i + 1, w->k + i, (w->n - i) * sizeof(Pair));
    if (!w->leaf) {
        memmove(KIDS(w) + i + 1, KIDS(w) + i, (w->n - i) * 8);
        memmove(PAIRS(w) + i + 1, PAIRS(w) + i, (w->n - i) * 4);
    }
    w->n++;
}

static void close_at(BNode *w, u32 i) {
    w->n--;
    memmove(w->k + i, w->k + i + 1, (w->n - i) * sizeof(Pair));
    if (w->leaf) return;
    memmove(KIDS(w) + i, KIDS(w) + i + 1, (w->n - i) * 8);
    memmove(PAIRS(w) + i, PAIRS(w) + i + 1, (w->n - i) * 4);
}

static void append(BNode *w, const BNode *from, u32 at) { // what from has from there on
    u32 n = from->n - at;
    memcpy(w->k + w->n, from->k + at, n * sizeof(Pair));
    if (!w->leaf) memcpy(KIDS(w) + w->n, &KID(from, at), n * 8), memcpy(PAIRS(w) + w->n, PAIRS(from) + at, n * 4);
    w->n += n;
}

// Room at *i in a full node: the second part goes into a new one to the right. Pairs that come in their order (rows that are
// added with a value that many have) leave full nodes behind. *w becomes the node to which *i belongs now.
static BNode *split(Space *s, BNode **w, u32 *i, u32 most) {
    BNode *l = *w, *r = new_node(s, l->leaf);
    u32 at = *i == most ? most - 1 : *i > most / 2 && l->leaf && l->k[*i - 1].h != l->k[*i].h ? *i : most / 2;
    append(r, l, at), l->n = at;
    if (*i > at) *w = r, *i -= at;
    return r;
}

static BNode *add_below(Space *s, const void **slot, Pair k, bool *did, bool *mates) { // the new node to its right, if it had to be split
    BNode *w = own_node(s, slot), *r = 0;
    if (w->leaf) {
        u32 i = lower(w, k);
        *mates = i == 0 || i == w->n || w->k[i - 1].h == k.h || w->k[i].h == k.h; // at an end: the next leaf may have one
        if (i < w->n && same(w->k[i], k)) return 0;
        if (w->n == LEAF) r = split(s, &w, &i, LEAF);
        open_at(w, i);
        w->k[i] = k, *did = true;
        return r;
    }
    u32 i = child(w, k);
    if (i == 0 && whole(k) < whole(w->k[0])) w->k[0] = k;
    BNode *x = add_below(s, &KIDS(w)[i], k, did, mates);
    PAIRS(w)[i] += *did;
    if (!x) return 0;
    u32 n = total(x);
    PAIRS(w)[i++] -= n;
    if (w->n == INNER) r = split(s, &w, &i, INNER);
    open_at(w, i);
    w->k[i] = x->k[0], KIDS(w)[i] = READ(x), PAIRS(w)[i] = n;
    return r;
}

bool byval_add(Space *s, ByVal *x, Pair k, bool *mates) {
    bool did = false;
    if (!*x) *x = READ(new_node(s, true));
    BNode *r = add_below(s, x, k, &did, mates);
    if (!r) return did;
    BNode *w = new_node(s, false);
    const BNode *l = *x;
    w->n = 2, w->k[0] = l->k[0], w->k[1] = r->k[0];
    KIDS(w)[0] = l, KIDS(w)[1] = READ(r), PAIRS(w)[0] = total(l), PAIRS(w)[1] = total(r);
    *x = READ(w);
    return did;
}

static bool cut_below(Space *s, const void **slot, Pair k) {
    BNode *w = own_node(s, slot);
    if (w->leaf) {
        u32 i = lower(w, k);
        if (i == w->n || !same(w->k[i], k)) return false;
        close_at(w, i);
        return true;
    }
    u32 i = child(w, k);
    if (!cut_below(s, &KIDS(w)[i], k)) return false;
    PAIRS(w)[i]--;
    const BNode *c = KID(w, i);
    u32 most = c->leaf ? LEAF : INNER;
    if (c->n == 0) {
        s->drop(s, c);
        close_at(w, i);
    } else if (c->n < most / 4) { // a small one joins a neighbour, if there is still room for others then
        if (i > 0 && KID(w, i - 1)->n + c->n <= most * 3 / 4) i--;
        else if (i + 1 == w->n || KID(w, i + 1)->n + c->n > most * 3 / 4) return true;
        BNode *l = own_node(s, &KIDS(w)[i]);
        const BNode *r = KID(w, i + 1);
        append(l, r, 0);
        PAIRS(w)[i] += PAIRS(w)[i + 1];
        s->drop(s, r);
        close_at(w, i + 1);
    }
    return true;
}

bool byval_cut(Space *s, ByVal *x, Pair k) {
    if (!*x || !cut_below(s, x, k)) return false;
    for (const BNode *b; !(b = *x)->leaf && b->n == 1;) {
        *x = KID(b, 0);
        s->drop(s, b);
    }
    const BNode *b = *x;
    if (b->n == 0) *x = 0, s->drop(s, b);
    return true;
}

static i64 below(const BNode *b, Pair k) { // how many pairs are below k
    i64 sum = 0;
    for (; !b->leaf; ) {
        u32 i = child(b, k);
        for (u32 j = 0; j < i; j++) sum += PAIRS(b)[j];
        b = KID(b, i);
    }
    return sum + lower(b, k);
}

i64 byval_all(ByVal x) { return x ? total(x) : 0; }

i64 byval_count(ByVal x, u64 h, i64 *first) {
    const BNode *b = x;
    if (!b) return 0;
    Pair low = {h, INT64_MIN};
    while (!b->leaf) b = KID(b, child(b, low));
    u32 i = lower(b, low), n = 0;
    if (i < b->n) {
        if (b->k[i].h != h) return 0;
        if (first) *first = b->k[i].id;
    } else if (first) {
        ByValScan c;
        Pair k;
        byval_scan(&c, x, low);
        if (byval_next(&c, &k)) *first = k.id;
    }
    while (i + n < b->n && b->k[i + n].h == h) n++;
    if (i + n < b->n) return n; // most values have few rows: they end in this leaf
    return (h == ~(u64)0 ? byval_all(x) : below(x, (Pair){h + 1, INT64_MIN})) - below(x, low);
}

void byval_scan(ByValScan *c, ByVal x, Pair from) {
    c->d = -1;
    for (const BNode *b = x; b;) {
        u32 i = b->leaf ? lower(b, from) : child(b, from);
        c->node[++c->d] = b, c->at[c->d] = b->leaf ? i : i + 1;
        b = b->leaf ? 0 : KID(b, i);
    }
}

bool byval_next(ByValScan *c, Pair *k) {
    while (c->d >= 0) {
        const BNode *b = c->node[c->d];
        u32 i = c->at[c->d]++;
        if (i >= b->n) c->d--;
        else if (b->leaf) return *k = b->k[i], true;
        else c->node[++c->d] = KID(b, i), c->at[c->d] = 0;
    }
    return false;
}

static u32 run(ByValScan *c, u64 h, const Pair **k) { // the next pairs with this hash that lie side by side
    while (c->d >= 0) {
        const BNode *b = c->node[c->d];
        u32 i = c->at[c->d], n = b->n;
        if (i >= n) c->d--;
        else if (!b->leaf) c->at[c->d]++, c->node[++c->d] = KID(b, i), c->at[c->d] = 0;
        else {
            if (b->k[n - 1].h != h)
                for (n = i; b->k[n].h == h;) n++;
            c->at[c->d] = n, *k = b->k + i;
            return n - i;
        }
    }
    return 0;
}

u32 byval_rows(ByValScan *c, u64 h, const ById *rows, const void **out) {
    const Pair *k;
    u32 n = run(c, h, &k);
    for (const Pair *end = k + n; n && k < end;) { // rows that were added one after another share a leaf
        const INode *leaf = rows->top;
        for (i64 b = rows->shift; b; b -= BITS) leaf = leaf->p[key(k->id) >> b & (FAN - 1)];
        u64 at = (u64)k->id & (FAN - 1), m = FAN - at < (u64)(end - k) ? FAN - at : (u64)(end - k);
        if ((u64)k[m - 1].id - (u64)k->id == m - 1) { // no gap: ids ascend
            memcpy(out, leaf->p + at, m * 8);
            out += m, k += m;
            continue;
        }
        i64 last = k->id | (FAN - 1);
        do *out++ = leaf->p[(u64)k->id & (FAN - 1)];
        while (++k < end && k->id <= last);
    }
    return n;
}

void byval_free(Space *s, ByVal *x) {
    const BNode *b = *x;
    if (!b) return;
    for (u32 i = 0; !b->leaf && i < b->n; i++) {
        const void *c = KID(b, i);
        byval_free(s, &c);
    }
    s->drop(s, b);
    *x = 0;
}

// --- for tests ---

static const char *check_ids(const INode *n, i64 b, u64 prefix, i64 *rows, i64 *nodes) {
    u64 have = 0;
    ++*nodes;
    for (u64 i = 0; i < FAN; i++) {
        if (!n->p[i]) continue;
        have++;
        const char *bad = 0;
        if (b) bad = check_ids(n->p[i], b - BITS, prefix << BITS | i, rows, nodes);
        else ++*rows;
        if (bad) return bad;
    }
    return have != n->n ? "the number of children is wrong" : !have ? "a node is empty" : 0;
}

const char *byid_check(const ById *x, i64 *rows, i64 *nodes) {
    *rows = *nodes = 0;
    if (!x->top) return 0;
    if (x->shift && ((const INode *)x->top)->n < 2) return "the tree is higher than it needs to be";
    return check_ids(x->top, x->shift, x->prefix, rows, nodes);
}

static const char *check_pairs(const BNode *b, i64 depth, i64 *leaves, const Pair *low, const Pair *high, i64 *pairs, i64 *nodes) {
    ++*nodes;
    if (!b->n) return "a node is empty";
    if (b->n > (b->leaf ? LEAF : INNER)) return "a node is too full";
    if (low && whole(b->k[0]) < whole(*low)) return "a pair is below the key of its node";
    for (u32 i = 1; i < b->n; i++)
        if (whole(b->k[i - 1]) >= whole(b->k[i])) return "pairs are not in order";
    if (high && whole(b->k[b->n - 1]) >= whole(*high)) return "a pair is not below the next key";
    if (b->leaf) {
        *pairs += b->n;
        if (*leaves < 0) *leaves = depth;
        return *leaves != depth ? "leaves have different depths" : 0;
    }
    for (u32 i = 0; i < b->n; i++) {
        i64 had = *pairs;
        const char *bad = check_pairs(KID(b, i), depth + 1, leaves, &b->k[i], i + 1 < b->n ? &b->k[i + 1] : high, pairs, nodes);
        if (bad) return bad;
        if (*pairs - had != PAIRS(b)[i]) return "the number of pairs below a node is wrong";
    }
    return 0;
}

const char *byval_check(ByVal x, i64 *pairs, i64 *nodes) {
    i64 leaves = -1;
    *pairs = *nodes = 0;
    return x ? check_pairs(x, 0, &leaves, 0, 0, pairs, nodes) : 0;
}
