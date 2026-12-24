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

static void drop_below(Space *s, const INode *n, i64 b, u64 since, void (*row)(void *, const void *), void *arg) {
    if (n->made < since) return; // a node is never older than one below it
    for (u64 i = 0; (b || row) && i < FAN; i++) {
        if (!n->p[i]) continue;
        if (b) drop_below(s, n->p[i], b - BITS, since, row, arg);
        else row(arg, n->p[i]);
    }
    s->drop(s, n);
}

void byid_free(Space *s, const ById *x, u64 since, void (*row)(void *, const void *), void *arg) {
    if (x->top) drop_below(s, x->top, x->shift, since, row, arg);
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

// --- nodes that are as large as they need to be ---

#define READ(w) ((const void *)((const u8 *)(w) - s->shift))

static inline u64 block(u64 words) { // the size of a node with so many words: some have room for a few more
    u64 up = words > 16 ? 63 : 31;
    return (8 * words + up) & ~up;
}

// Makes the node in *slot longer by `by` words at this place, or shorter, and gives it to be written. It has so many words now, and
// its block has room for `room`. What makes it shorter in place needs no memory.
static u64 *stretch(Space *s, const void **slot, u64 words, u64 room, u64 at, i64 by) {
    const u64 *n = *slot;
    u64 from = by < 0 ? at - (u64)by : at, to = by < 0 ? at : at + (u64)by;
    if (n[0] >= s->since && words + (u64)by <= room) {
        u64 *w = (u64 *)((u8 *)n + s->shift);
        memmove(w + to, w + from, 8 * (words - from));
        return w;
    }
    u64 *w = s->take(s, block(words + (u64)by));
    memcpy(w, n, 8 * at);
    memcpy(w + to, n + from, 8 * (words - from));
    w[0] = s->now;
    *slot = READ(w);
    s->drop(s, n);
    return w;
}

// --- the ids of one value ---
// A key of an inner node is not above the lowest id of its child, and above all ids of the child before.

enum { LEAF = LIST_RUN, INNER = 40 };

typedef struct LNode {
    u64 made;
    u32 n;
    u16 leaf, room; // room: of a leaf, in words
    i64 k[]; // ids; or INNER keys, then INNER children, then INNER numbers of ids
} LNode;

#define KIDS(w) ((const void **)((w)->k + INNER))
#define NUMBERS(b) ((u32 *)((b)->k + 2 * INNER))
#define INNER_SIZE (sizeof(LNode) + INNER * 20)

static inline const LNode *kid(const LNode *b, u32 i) { return ((const void *const *)(b->k + INNER))[i]; }

static inline u32 lower(const LNode *b, i64 id) { // how many keys are below id; without a jump that depends on them
    u32 lo = 0, n = b->n;
    if (n && b->k[n - 1] < id) return n; // mostly the new ones
    for (; n > 1; n -= n / 2) lo += b->k[lo + n / 2 - 1] < id ? n / 2 : 0;
    return lo + (n && b->k[lo] < id);
}

static inline u32 child(const LNode *b, i64 id) { // the one in which id belongs
    u32 i = lower(b, id);
    return i < b->n && b->k[i] == id ? i : i ? i - 1 : 0;
}

static i64 total(const LNode *b) {
    i64 sum = b->leaf ? b->n : 0;
    for (u32 i = 0; !b->leaf && i < b->n; i++) sum += NUMBERS(b)[i];
    return sum;
}

static LNode *own_inner(Space *s, const void **slot) { return own(s, slot, INNER_SIZE); }

static LNode *stretch_leaf(Space *s, const void **slot, u32 i, i64 by) { // room for more ids at i, or fewer from there on
    const LNode *b = *slot;
    u64 n = b->n + (u64)by;
    LNode *w = (LNode *)stretch(s, slot, 2 + b->n, b->room, 2 + i, by);
    if (*slot != b) w->room = (u16)(block(2 + n) / 8);
    w->n = (u32)n;
    return w;
}

static void open_at(LNode *w, u32 i) { // in an inner node
    memmove(w->k + i + 1, w->k + i, (w->n - i) * 8);
    memmove(KIDS(w) + i + 1, KIDS(w) + i, (w->n - i) * 8);
    memmove(NUMBERS(w) + i + 1, NUMBERS(w) + i, (w->n++ - i) * 4);
}

static void close_at(LNode *w, u32 i) {
    w->n--;
    memmove(w->k + i, w->k + i + 1, (w->n - i) * 8);
    memmove(KIDS(w) + i, KIDS(w) + i + 1, (w->n - i) * 8);
    memmove(NUMBERS(w) + i, NUMBERS(w) + i + 1, (w->n - i) * 4);
}

static void append(LNode *w, const LNode *from, u32 at) { // what the inner node from has from there on
    u32 n = from->n - at;
    memcpy(w->k + w->n, from->k + at, n * 8);
    memcpy(KIDS(w) + w->n, (const void *const *)(from->k + INNER) + at, n * 8);
    memcpy(NUMBERS(w) + w->n, NUMBERS(from) + at, n * 4);
    w->n += n;
}

static LNode *new_list(Space *s, bool leaf, const i64 *ids, u32 n) {
    LNode *w = s->take(s, leaf ? block(2 + n) : INNER_SIZE);
    w->made = s->now, w->n = n, w->leaf = leaf, w->room = leaf ? (u16)(block(2 + n) / 8) : 0;
    if (leaf) memcpy(w->k, ids, 8 * n);
    return w;
}

// Where a full node is parted when something comes in at i. Ids mostly come in their order: that leaves full nodes behind.
static u32 middle(u32 i, u32 most) { return i == most ? most - 1 : most / 2; }

static LNode *add_below(Space *s, const void **slot, i64 id, bool *did) { // the new node to its right, if it had to be parted
    const LNode *b = *slot;
    LNode *r = 0;
    if (b->leaf) {
        u32 i = lower(b, id);
        if (i < b->n && b->k[i] == id) return 0;
        if (b->n == LEAF) {
            u32 at = middle(i, LEAF);
            r = new_list(s, true, b->k + at, LEAF - at);
            stretch_leaf(s, slot, at, (i64)at - LEAF);
            if (i > at) {
                const void *right = READ(r);
                r = stretch_leaf(s, &right, i - at, 1);
                r->k[i - at] = id, *did = true;
                return r;
            }
        }
        stretch_leaf(s, slot, i, 1)->k[i] = id, *did = true;
        return r;
    }
    LNode *w = own_inner(s, slot);
    u32 i = child(w, id);
    if (i == 0 && id < w->k[0]) w->k[0] = id;
    LNode *x = add_below(s, &KIDS(w)[i], id, did);
    NUMBERS(w)[i] += *did;
    if (!x) return 0;
    u32 n = (u32)total(x);
    NUMBERS(w)[i++] -= n;
    if (w->n == INNER) {
        u32 at = middle(i, INNER);
        r = new_list(s, false, 0, 0);
        append(r, w, at), w->n = at;
        if (i > at) w = r, i -= at;
    }
    open_at(w, i);
    w->k[i] = x->k[0], KIDS(w)[i] = READ(x), NUMBERS(w)[i] = n;
    return r;
}

static bool list_add(Space *s, const void **x, i64 id) {
    bool did = false;
    LNode *r = add_below(s, x, id, &did);
    if (!r) return did;
    LNode *w = new_list(s, false, 0, 0);
    const LNode *l = *x;
    w->n = 2, w->k[0] = l->k[0], w->k[1] = r->k[0];
    KIDS(w)[0] = l, KIDS(w)[1] = READ(r), NUMBERS(w)[0] = (u32)total(l), NUMBERS(w)[1] = (u32)total(r);
    *x = READ(w);
    return did;
}

static bool list_has(const LNode *b, i64 id) {
    while (!b->leaf) b = kid(b, child(b, id));
    u32 i = lower(b, id);
    return i < b->n && b->k[i] == id;
}

static void cut_below(Space *s, const void **slot, i64 id) { // it is there
    const LNode *b = *slot;
    if (b->leaf) {
        stretch_leaf(s, slot, lower(b, id), -1);
        return;
    }
    LNode *w = own_inner(s, slot);
    u32 i = child(w, id);
    cut_below(s, &KIDS(w)[i], id);
    NUMBERS(w)[i]--;
    const LNode *c = kid(w, i);
    u32 most = c->leaf ? LEAF : INNER;
    if (c->n == 0) {
        s->drop(s, c);
        close_at(w, i);
    } else if (c->n < most / 4) { // a small one joins a neighbour, if there is still room for others then
        if (i > 0 && kid(w, i - 1)->n + c->n <= most * 3 / 4) i--;
        else if (i + 1 == w->n || kid(w, i + 1)->n + c->n > most * 3 / 4) return;
        const LNode *l = kid(w, i), *r = kid(w, i + 1);
        if (!l->leaf) append(own_inner(s, &KIDS(w)[i]), r, 0);
        else if (!s->since && 2 + l->n + r->n > l->room) return; // that would take a node
        else {
            u32 n = l->n;
            memcpy(stretch_leaf(s, &KIDS(w)[i], n, r->n)->k + n, r->k, 8 * r->n);
        }
        NUMBERS(w)[i] += NUMBERS(w)[i + 1];
        s->drop(s, r);
        close_at(w, i + 1);
    }
}

static void list_cut(Space *s, const void **x, i64 id) {
    cut_below(s, x, id);
    for (const LNode *b; !(b = *x)->leaf && b->n == 1;) {
        *x = kid(b, 0);
        s->drop(s, b);
    }
}

static void list_free(Space *s, const LNode *b, u64 since) {
    if (b->made < since) return;
    for (u32 i = 0; !b->leaf && i < b->n; i++) list_free(s, kid(b, i), since);
    s->drop(s, b);
}

void list_scan(ListScan *c, const void *list) { c->d = 0, c->node[0] = list, c->at[0] = 0; }

static u32 run(ListScan *c, const i64 **k) { // the next ids that lie side by side
    while (c->d >= 0) {
        const LNode *b = c->node[c->d];
        u32 i = c->at[c->d];
        if (i >= b->n) c->d--;
        else if (b->leaf) return c->at[c->d] = b->n, *k = b->k, b->n;
        else c->at[c->d]++, c->node[++c->d] = kid(b, i), c->at[c->d] = 0;
    }
    return 0;
}

u32 list_rows(ListScan *c, const ById *rows, const void **out) {
    const i64 *k;
    u32 n = run(c, &k);
    for (const i64 *end = k + n; n && k < end;) { // rows that were added one after another share a leaf
        const INode *leaf = rows->top;
        for (i64 b = rows->shift; b; b -= BITS) leaf = leaf->p[key(*k) >> b & (FAN - 1)];
        u64 at = (u64)*k & (FAN - 1), m = FAN - at < (u64)(end - k) ? FAN - at : (u64)(end - k);
        if ((u64)k[m - 1] - (u64)*k == m - 1) { // no gap: ids ascend
            memcpy(out, leaf->p + at, m * 8);
            out += m, k += m;
            continue;
        }
        i64 last = *k | (FAN - 1);
        do *out++ = leaf->p[(u64)*k & (FAN - 1)];
        while (++k < end && *k <= last);
    }
    return n;
}

// --- by the hash of a value ---
// Six bits of the hash choose one of 64 places in a node, the lowest bits first. At a place there is nothing, or one hash
// with its id or its list, or the node for all hashes with these bits. A node has words only for the places that are taken.

typedef union Word { // never written as the one and read as the other: the compiler counts on that
    u64 u;
    const void *p;
} Word;

typedef struct HNode {
    u64 made;
    u64 one, many, deeper; // which places have one id, a list, a node
    Word w[];              // a word for each in deeper, then hash and id or list for each in one and many
} HNode;

static inline u64 taken(u64 set) { // how many places
#if defined(__aarch64__) || defined(__POPCNT__)
    return (u64)__builtin_popcountll(set);
#else
    set -= set >> 1 & 0x5555555555555555;
    set = (set & 0x3333333333333333) + (set >> 2 & 0x3333333333333333);
    return ((set + (set >> 4)) & 0x0F0F0F0F0F0F0F0F) * 0x0101010101010101 >> 56;
#endif
}

static inline u64 place(u64 h, i64 depth) { return (u64)1 << (h >> depth * BITS & (FAN - 1)); }
static inline u64 words(const HNode *n) { return 4 + taken(n->deeper) + 2 * taken(n->one | n->many); }
static inline u64 node_at(const HNode *n, u64 p) { return taken(n->deeper & (p - 1)); }
static inline u64 hash_at(const HNode *n, u64 p) { return taken(n->deeper) + 2 * taken((n->one | n->many) & (p - 1)); }
static HNode *own_node(Space *s, const void **slot) { return own(s, slot, block(words(*slot))); }

static HNode *stretch_node(Space *s, const void **slot, u64 at, i64 by) {
    u64 n = words(*slot);
    return (HNode *)stretch(s, slot, n, block(n) / 8, 4 + at, by);
}

static i64 first_of(const LNode *b) {
    while (!b->leaf) b = kid(b, 0);
    return b->k[0];
}

Found byval_find(ByVal x, u64 h) {
    const HNode *n = x;
    for (i64 d = 0; n; d++) {
        u64 p = place(h, d);
        if (n->deeper & p) {
            n = n->w[node_at(n, p)].p;
            continue;
        }
        if (!((n->one | n->many) & p)) break;
        const Word *e = n->w + hash_at(n, p);
        if (e[0].u != h) break;
        if (n->one & p) return (Found){1, (i64)e[1].u, 0};
        const LNode *l = e[1].p;
        return (Found){total(l), first_of(l), l};
    }
    return (Found){0};
}

static HNode *new_node(Space *s, u64 p, bool many, u64 h, Word ref) { // with one hash
    HNode *w = s->take(s, block(6));
    *w = (HNode){.made = s->now, .one = many ? 0 : p, .many = many ? p : 0};
    w->w[0].u = h, w->w[1] = ref;
    return w;
}

int byval_add(Space *s, ByVal *x, u64 h, i64 id, i64 *other) {
    if (!*x) {
        *x = READ(new_node(s, place(h, 0), false, h, (Word){(u64)id}));
        return ALONE;
    }
    const void **slot = x;
    for (i64 d = 0;; d++) {
        const HNode *n = *slot;
        HNode *w;
        u64 p = place(h, d);
        if (n->deeper & p) {
            w = own_node(s, slot);
            slot = &w->w[node_at(w, p)].p;
            continue;
        }
        u64 at = hash_at(n, p);
        if (!((n->one | n->many) & p)) {
            w = stretch_node(s, slot, at, 2);
            w->one |= p, w->w[at].u = h, w->w[at + 1].u = (u64)id;
            return ALONE;
        }
        u64 there = n->w[at].u;
        Word ref = n->w[at + 1];
        bool many = n->many & p;
        if (there == h && !many) {
            if ((i64)ref.u == id) return WAS_THERE;
            *other = (i64)ref.u;
            i64 two[2] = {id < *other ? id : *other, id < *other ? *other : id};
            w = own_node(s, slot);
            w->one ^= p, w->many |= p, w->w[at + 1].p = READ(new_list(s, true, two, 2));
            return WITH_OTHERS;
        }
        if (there == h) {
            *other = first_of(ref.p); // before id comes in
            w = own_node(s, slot);
            return list_add(s, &w->w[at + 1].p, id) ? WITH_OTHERS : WAS_THERE;
        }
        w = stretch_node(s, slot, at, -2); // two hashes with the same bits so far: both go deeper
        w->one &= ~p, w->many &= ~p;
        at = node_at(w, p);
        w = stretch_node(s, slot, at, 1);
        w->deeper |= p, w->w[at].p = READ(new_node(s, place(there, d + 1), many, there, ref));
        slot = &w->w[at].p;
    }
}

#define DEEPEST 11 // 64 bits, six at a time

bool byval_cut(Space *s, ByVal *x, u64 h, i64 id) {
    i64 d = 0;
    const HNode *n = *x;
    if (!n) return false;
    while (n->deeper & place(h, d)) n = n->w[node_at(n, place(h, d))].p, d++;
    u64 p = place(h, d), at = hash_at(n, p);
    if (!((n->one | n->many) & p) || n->w[at].u != h) return false;
    if (n->many & p ? !list_has(n->w[at + 1].p, id) : (i64)n->w[at + 1].u != id) return false;
    const void **slot[DEEPEST] = {x};
    for (i64 i = 0; i < d; i++) {
        HNode *w = own_node(s, slot[i]);
        slot[i + 1] = &w->w[node_at(w, place(h, i))].p;
    }
    HNode *w;
    if (n->many & p) {
        w = own_node(s, slot[d]);
        const void **list = &w->w[at + 1].p;
        list_cut(s, list, id);
        const LNode *l = *list;
        if (l->leaf && l->n == 1) {
            w->many ^= p, w->one |= p, w->w[at + 1].u = (u64)l->k[0];
            s->drop(s, l);
        }
        return true;
    }
    w = stretch_node(s, slot[d], at, -2);
    w->one ^= p;
    for (; d > 0 && !w->deeper && taken(w->one | w->many) < 2; d--) { // a node with nothing goes, one hash alone moves up
        HNode *up = (HNode *)((u8 *)*slot[d - 1] + s->shift);
        bool many = w->many, none = !(w->one | w->many);
        Word e[2] = {{0}, {0}};
        if (!none) e[0] = w->w[0], e[1] = w->w[1];
        if (!none && !s->since && block(words(up) + 1) != block(words(up) - 1)) break; // that would take a node
        const void *was = *slot[d];
        p = place(h, d - 1), at = node_at(up, p);
        up = stretch_node(s, slot[d - 1], at, -1);
        up->deeper ^= p;
        s->drop(s, was);
        if (!none) {
            at = hash_at(up, p);
            up = stretch_node(s, slot[d - 1], at, 2);
            *(many ? &up->many : &up->one) |= p, up->w[at] = e[0], up->w[at + 1] = e[1];
        }
        w = up;
    }
    if (!(w->one | w->many | w->deeper)) {
        n = *x, *x = 0;
        s->drop(s, n);
    }
    return true;
}

bool byval_single(ByVal x) {
    const HNode *n = x;
    if (n && n->many) return false;
    for (u64 i = 0; n && i < taken(n->deeper); i++)
        if (!byval_single(n->w[i].p)) return false;
    return true;
}

void byval_free(Space *s, ByVal x, u64 since) {
    const HNode *n = x;
    if (!n || n->made < since) return;
    for (u64 i = 0; i < taken(n->deeper); i++) byval_free(s, n->w[i].p, since);
    for (u64 left = n->many; left; left &= left - 1) list_free(s, n->w[hash_at(n, left & -left) + 1].p, since);
    s->drop(s, n);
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

static const char *check_list(const LNode *b, i64 depth, i64 *leaves, const i64 *low, const i64 *high, i64 *ids, i64 *nodes) {
    ++*nodes;
    if (!b->n) return "a list has an empty node";
    if (b->n > (b->leaf ? LEAF : INNER)) return "a node of a list is too full";
    if (low && b->k[0] < *low) return "an id is below the key of its node";
    for (u32 i = 1; i < b->n; i++)
        if (b->k[i - 1] >= b->k[i]) return "ids are not in order";
    if (high && b->k[b->n - 1] >= *high) return "an id is not below the next key";
    if (b->leaf) {
        *ids += b->n;
        if (*leaves < 0) *leaves = depth;
        return *leaves != depth ? "leaves have different depths" : 0;
    }
    for (u32 i = 0; i < b->n; i++) {
        i64 had = *ids;
        const char *bad = check_list(kid(b, i), depth + 1, leaves, &b->k[i], i + 1 < b->n ? &b->k[i + 1] : high, ids, nodes);
        if (bad) return bad;
        if (*ids - had != NUMBERS(b)[i]) return "the number of ids below a node is wrong";
    }
    return 0;
}

static const char *check_node(const HNode *n, i64 d, u64 bits, i64 *ids, i64 *nodes) {
    ++*nodes;
    if (n->one & n->many || (n->one | n->many) & n->deeper) return "a place is taken twice";
    if (!(n->one | n->many | n->deeper)) return "a node is empty";
    for (u64 i = 0; i < FAN; i++) {
        u64 p = (u64)1 << i, below = bits | i << d * BITS;
        const char *bad = 0;
        if (n->deeper & p) bad = d + 1 == DEEPEST ? "a node is too deep" : check_node(n->w[node_at(n, p)].p, d + 1, below, ids, nodes);
        if (bad) return bad;
        if (!((n->one | n->many) & p)) continue;
        const Word *e = n->w + hash_at(n, p);
        if (d + 1 < DEEPEST ? e[0].u << (64 - BITS * (d + 1)) != below << (64 - BITS * (d + 1)) : e[0].u != below) return "a hash is at the wrong place";
        if (n->one & p) {
            ++*ids;
            continue;
        }
        i64 leaves = -1, had = *ids;
        bad = check_list(e[1].p, 0, &leaves, 0, 0, ids, nodes);
        if (bad) return bad;
        if (*ids - had < 2) return "a list for one id";
    }
    return 0;
}

const char *byval_check(ByVal x, i64 *ids, i64 *nodes) {
    *ids = *nodes = 0;
    return x ? check_node(x, 0, 0, ids, nodes) : 0;
}
