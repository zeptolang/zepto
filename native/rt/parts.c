// The parts of a row that is open: the lists, maps and structs in it that the program can change and may hold.
//
// A method of a part of a row may change the row itself (r.box.put(r)): a change inside of a change. When the inner one is
// over the method goes on with its part, so the parts must stay the same objects, in the same places. But what the inner
// change has put into the row must not be what the program has in a variable: a row gets a copy. And if it is refused,
// every part gets back what was in it. For both the runtime remembers which parts the row had, and where, when the inner
// change began (Parts); what is in the row at its end and was not there has been put in.
#include "gc.h"
#include "index.h"
#include "store.h"
#include "strings.h"

void map_spread(void *m, const u64 *dead, i64 n); // map.c

typedef struct Part {
    u64 p;       // the list, map, set, struct, tuple or enum itself
    Desc *d;
    i64 no, len; // its place in the one around it; how many places it has itself, if it is a list, map or set
    i32 up, col; // the one around it, or -1 if it is the value of the column
    i32 kids;    // the first one in it; the others come next
    i32 also;    // the same part at another place, where a method has put it too, or -1
    bool placed;
    u64 *slot;   // parts_apart: the word that holds it now, 0 if its column has not changed. parts_back: its double
    u64 *dead;   // of a map or set: a bit for every place whose entry was removed, or 0 if there are none
} Part;

struct Parts {
    i64 n, refs;
    bool dead; // there are parts with removed entries
    u64 mask;
    u32 *first; // a table to find a part by its address: the number of the part + 1
    u32 *todo;  // room for the numbers of all
    Part a[];
};

static struct {
    Part *p;
    i64 n, cap;
} found; // while they are collected

// --- what is inside of a part ---

typedef struct Kids {
    Desc *d;
    u64 *at;
    i64 i, n;
    Map *holes; // a map with removed entries
} Kids;

static Desc *plain(Desc *d) { // an option of these is a pointer to them, or 0
    while (d->kind == K_OPT) {
        i64 k = d->args[0]->kind;
        if (k == K_INT || k == K_FLOAT || k == K_BOOL || k == K_OPT) break;
        d = d->args[0];
    }
    return d;
}

static Kids kids_of(Desc *d, u64 v) {
    Kids k = {.d = d, .at = (u64 *)v};
    switch (d->kind) {
    case K_LIST:
        if (value_changes(d->args[0])) k.at = ((List *)v)->data, k.n = ((List *)v)->len;
        break;
    case K_MAP: { // keys cannot be changed
        Map *m = (Map *)v;
        if (m->count && value_changes(d->args[1])) k.at = map_entries(m), k.n = map_places(m), k.holes = m->gone ? m : 0;
        break;
    }
    case K_STRUCT: case K_TUPLE:
        k.n = d->n;
        break;
    case K_ENUM:
        k.at++, k.n = ((Variant *)d->args[1 + *(u64 *)v])->n;
        break;
    case K_OPT:
        k.n = 1;
    }
    return k;
}

// The next part inside: the word that holds it, 0 at the end; k->i - 1 is its place.
static u64 *next_kid(Kids *k, Desc **d) {
    while (k->i < k->n) {
        i64 i = k->i++;
        u64 *slot = k->at + i;
        Desc *x;
        switch (k->d->kind) {
        case K_MAP:
            if (k->holes && map_is_gone(k->holes, i)) continue;
            slot = k->at + 2 * i + 1, x = k->d->args[1];
            break;
        case K_STRUCT: x = k->d->args[2 + 2 * i]; break;
        case K_TUPLE: x = k->d->args[i]; break;
        case K_ENUM: x = ((Variant *)k->d->args[1 + k->at[-1]])->args[i]; break;
        default: x = k->d->args[0];
        }
        if (!value_changes(x) || !store_block(x = plain(x), *slot)) continue;
        *d = x;
        return slot;
    }
    return 0;
}

// --- all of a row ---

static i64 places(Desc *d, u64 p) { return d->kind == K_LIST ? ((List *)p)->len : d->kind == K_MAP || d->kind == K_SET ? map_places((Map *)p) : 0; }

static bool note(Desc *d, u64 p, i64 up, i64 col, i64 no) {
    if (found.n == found.cap) {
        i64 cap = found.cap ? 2 * found.cap : 64;
        Part *more = store_alloc((u64)cap * sizeof(Part));
        if (!more) return false;
        if (found.n) memcpy(more, found.p, (u64)found.n * sizeof(Part));
        if (found.p) store_free(found.p);
        found.p = more, found.cap = cap;
    }
    found.p[found.n++] = (Part){.p = p, .d = d, .no = no, .len = places(d, p), .up = (i32)up, .col = (i32)col};
    return true;
}

static u64 spread(u64 p) { return (p >> 3) * 0x9E3779B97F4A7C15u >> 20; }

static Part *part(Parts *x, u64 p) {
    for (u64 h = spread(p) & x->mask; x->first[h]; h = (h + 1) & x->mask)
        if (x->a[x->first[h] - 1].p == p) return &x->a[x->first[h] - 1];
    return 0;
}

static bool note_dead(Part *a) { // the double of a map is without its removed entries
    if ((a->d->kind != K_MAP && a->d->kind != K_SET) || !((Map *)a->p)->gone) return true;
    u64 size = (u64)(a->len + 63) / 64 * 8;
    if (!(a->dead = store_alloc(size))) return false;
    memset(a->dead, 0, size);
    for (i64 i = 0; i < a->len; i++) a->dead[i >> 6] |= (u64)map_is_gone((Map *)a->p, i) << (i & 63);
    return true;
}

Parts *parts_of(Desc *row, i64 ncols, const u64 *r) {
    found.n = 0;
    bool ok = true;
    for (i64 c = 1; ok && c < ncols; c++) {
        Desc *d = row->args[2 + 2 * c];
        if (value_changes(d) && store_block(d = plain(d), r[c])) ok = note(d, r[c], -1, c, 0);
    }
    for (i64 i = 0; ok && i < found.n; i++) { // those that stand in one part come one after another
        found.p[i].kids = (i32)found.n;
        Kids k = kids_of(found.p[i].d, found.p[i].p);
        Desc *d;
        for (u64 *slot; ok && (slot = next_kid(&k, &d));) ok = note(d, *slot, i, found.p[i].col, k.i - 1);
    }
    u64 slots = 8, n = (u64)found.n;
    while (slots < 2 * n) slots *= 2;
    Parts *x = ok ? store_alloc(sizeof(Parts) + n * sizeof(Part) + 4 * slots + 4 * n) : 0;
    if (x) {
        x->n = found.n, x->refs = 1, x->mask = slots - 1, x->dead = false;
        x->first = (u32 *)(x->a + n), x->todo = x->first + slots;
        if (n) memcpy(x->a, found.p, n * sizeof(Part));
        memset(x->first, 0, 4 * slots);
        for (i64 i = 0; i < x->n; i++) {
            Part *same = part(x, x->a[i].p);
            x->a[i].also = -1;
            if (same) {
                x->a[i].also = same->also, same->also = (i32)i;
                continue;
            }
            u64 h = spread(x->a[i].p) & x->mask;
            while (x->first[h]) h = (h + 1) & x->mask;
            x->first[h] = (u32)i + 1;
        }
        for (i64 i = 0; ok && i < x->n; i++) ok = note_dead(&x->a[i]), x->dead = x->dead || x->a[i].dead;
        if (!ok) parts_drop(x), x = 0;
    }
    if (found.cap > 1 << 14) store_free(found.p), found.p = 0, found.cap = 0;
    return x;
}

Parts *parts_keep(Parts *x) {
    if (x) x->refs++;
    return x;
}

Parts *parts_share(Parts *x, Parts *around) {
    if (!x || !around || x->n != around->n || x->dead || around->dead) return x;
    for (i64 i = 0; i < x->n; i++) {
        Part *a = &x->a[i], *b = &around->a[i];
        if (a->p != b->p || a->no != b->no || a->len != b->len || a->up != b->up || a->col != b->col || a->kids != b->kids) return x;
    }
    parts_drop(x);
    return parts_keep(around);
}

void parts_drop(Parts *x) {
    if (!x || --x->refs) return;
    for (i64 i = 0; x->dead && i < x->n; i++)
        if (x->a[i].dead) store_free(x->a[i].dead);
    store_free(x);
}

void parts_roots(Parts *x) { // another one must not come to the address of a part that has left the row meanwhile
    if (x) rt_gc_scan(x->a, x->a + x->n);
}

#define PLACES(b, p) for (Part *b = part(x, p); b; b = b->also < 0 ? 0 : &x->a[b->also])

// A word of the row holds a part: it stays if it is one of the row and has no other place, else the row gets a copy.
static void put_in(Parts *x, i64 *n, Desc *d, u64 *slot) {
    bool placed = false;
    PLACES(b, *slot) {
        if (b->slot == slot) return;
        placed = placed || b->placed;
    }
    Part *a = part(x, *slot);
    if (a && !placed) a->placed = true, a->slot = slot, x->todo[(*n)++] = (u32)(a - x->a); // it has moved
    else *slot = value_copy(d, *slot);
}

void parts_apart(Parts *x, Desc *row, i64 ncols, u64 *r, const u64 *before, const u64 *now) {
#define CHANGED(c) (!now || before[c] != now[c])
    i64 n = 0;
    for (i64 i = 0; i < x->n; i++) {
        Part *a = &x->a[i];
        a->placed = !CHANGED(a->col), a->slot = 0;
        if (a->up < 0 && !a->placed && r[a->col] == a->p) a->placed = true, a->slot = &r[a->col];
    }
    // Those that stand where they stood. In a list that is longer or shorter now this can also be counted from its end.
    for (i64 i = 0; i < x->n; i++) {
        Part *a = &x->a[i];
        if (!a->slot) continue;
        x->todo[n++] = (u32)i;
        i64 moved = a->d->kind == K_LIST ? ((List *)a->p)->len - a->len : 0;
        Kids k = kids_of(a->d, a->p);
        Desc *d;
        for (u64 *slot; (slot = next_kid(&k, &d));) {
            PLACES(b, *slot)
                if (!b->placed && b->up == i && (b->no == k.i - 1 || b->no == k.i - 1 - moved)) {
                    b->placed = true, b->slot = slot;
                    break;
                }
        }
    }
    for (i64 c = 1; c < ncols; c++) {
        Desc *d = row->args[2 + 2 * c];
        if (CHANGED(c) && value_changes(d) && store_block(d = plain(d), r[c])) put_in(x, &n, d, &r[c]);
    }
    for (i64 i = 0; i < n; i++) {
        Part *a = &x->a[x->todo[i]];
        Kids k = kids_of(a->d, a->p);
        Desc *d;
        for (u64 *slot; (slot = next_kid(&k, &d));) put_in(x, &n, d, slot);
    }
#undef CHANGED
}

static i64 top_of(Parts *x, i64 col) { // the part that is the value of the column, or -1 for a value without parts
    for (i64 i = 0; i < x->n && x->a[i].up < 0; i++)
        if (x->a[i].col == col) return i;
    return -1;
}

void parts_ready(Parts *x, i64 col, u64 v) { // finds the double of every part, and makes it what the part was
    i64 top = top_of(x, col);
    if (top < 0) return;
    x->a[top].slot = (u64 *)v;
    for (i64 i = top; i < x->n; i++) {
        Part *a = &x->a[i];
        if (a->col != col) continue;
        if (a->dead) map_spread(a->slot, a->dead, a->len); // a loop over the map goes on where it was
        Kids k = kids_of(a->d, (u64)a->slot);
        Desc *d;
        i64 kid = a->kids;
        for (u64 *slot; (slot = next_kid(&k, &d)); kid++) {
            if (kid >= x->n || x->a[kid].up != i) failc("internal error: the parts of a row are not those that it had");
            x->a[kid].slot = (u64 *)*slot;
        }
    }
}

u64 parts_back(Parts *x, i64 col, u64 v) { // the parts become what their doubles are, but hold each other
    i64 top = top_of(x, col);
    if (top < 0) return v;
    for (i64 i = top; i < x->n; i++) {
        Part *a = &x->a[i];
        if (a->col != col) continue;
        Kids k = kids_of(a->d, (u64)a->slot);
        Desc *d;
        i64 kid = a->kids;
        for (u64 *slot; (slot = next_kid(&k, &d)); kid++) *slot = x->a[kid].p;
        u64 size = 8 * (u64)a->d->n;
        switch (a->d->kind) {
        case K_LIST: size = sizeof(List); break;
        case K_SET: case K_MAP: size = sizeof(Map); break;
        case K_ENUM: size = 8 * (1 + (u64)((Variant *)a->d->args[1 + *a->slot])->n); break;
        case K_OPT: size = 8;
        }
        memcpy((void *)a->p, a->slot, size);
    }
    return x->a[top].p;
}
