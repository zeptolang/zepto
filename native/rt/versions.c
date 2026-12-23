// Versions of the shared data (versions.h). The lock-free steps are models: tests/workers/records.py.
#include "versions.h"
#include <stdatomic.h>

typedef struct Gone { // a block that is needed by the versions from made to until - 1
    const void *block; // 0: a hole, stepping back has made it live again
    u64 made, until;
} Gone;

#ifndef GONES // a test has short ones
#define GONES ((CHUNK - 8) / sizeof(Gone))
#endif
enum { CHUNK = 4096, GONE = GONES };
typedef struct Chunk {
    const struct Chunk *next;
    Gone g[GONE];
} Chunk;

typedef struct Queue { // first in, first out
    u64 used;        // the first chunk that is used up; they go up to `first`, and tidy() gives them back
    u64 first, last; // all three are addresses of chunks: numbers, because they are noted as such
    u64 at, end;     // the next one in first, and behind the last one in last
    u64 count, bytes;
} Queue;

typedef struct State {
    Queue due;  // in the order of until, but for what the disk has already
    Queue slow; // what only slow runs still hold
    u64 oldest; // the oldest version that was held when the last look at slow began
    u64 left;   // how many that look still has to see
    u64 kept;   // bytes in slow when it ended
    u64 seen;   // who held what when all was given back for want of memory: while that is so, there is nothing more to find
} State;

typedef struct Holder { // each in cache lines of his own. He holds all versions from first to last
    _Alignas(128) const Version *_Atomic first;
    const Version *_Atomic last;
    const Version *_Atomic coming; // announced, but he may still have to look whether it was too late
} Holder;

typedef struct Area {
    const Version *_Atomic cur;
    _Alignas(128) const Version *_Atomic stored;
    _Atomic u64 disk; // the journal is on the disk up to here
    _Alignas(128) State state;
    const Version *before; // the newest one, but between the publishing of a version and what must follow it: the one before
    const u8 *nowhere;     // for the nodes of a tree that there is no memory for
    i64 nholders;
    Holder holder[];
} Area;

static Area *area; // to be written; all have it from the start

// Of the commit that goes on:
static State st;    // written back when it is published
static u64 now;     // the number that it makes
static u64 dropped; // how many blocks it has dropped
static bool failed; // there was no memory somewhere: it will not count
static i64 astray;  // nodes that have gone nowhere

#ifdef SHARED_TEST
void shared_step(void);
void versions_walk(void); // while somebody without the lock looks at the next version
extern u64 LITTLE;        // so that a test with little data comes to all that is done when much waits
#else
#define shared_step() ((void)0)
#define versions_walk() ((void)0)
enum { LITTLE = 8 << 20 };
#endif

// --- holding ---

static const Version *announce(const Version *_Atomic *from, Holder *h) {
    const Version *v = atomic_load_explicit(from, memory_order_acquire);
    while (true) {
        atomic_store_explicit(&h->coming, v, memory_order_release);
        atomic_thread_fence(memory_order_seq_cst);
        const Version *w = atomic_load_explicit(from, memory_order_acquire); // still? Then every commit from here on sees who holds it
        if (w == v) return v;
        v = w;
    }
}

const Version *version_hold(i64 me, bool newest) {
    Holder *h = &area->holder[me];
    const Version *v = announce(newest ? &area->cur : &area->stored, h);
    atomic_store_explicit(&h->last, v, memory_order_release);
    atomic_store_explicit(&h->first, v, memory_order_release);
    return v;
}

const Version *version_forward(i64 me) {
    Holder *h = &area->holder[me];
    const Version *v = announce(&area->cur, h);
    atomic_store_explicit(&h->last, v, memory_order_release);
    return v;
}

void version_leave(i64 me) {
    Holder *h = &area->holder[me];
    atomic_store_explicit(&h->first, 0, memory_order_release);
    atomic_store_explicit(&h->last, 0, memory_order_release);
    atomic_store_explicit(&h->coming, 0, memory_order_release);
}

// --- what is stored ---

// Moves `stored` to the last version that is on the disk. Who syncs does it when the disk has got further, and who commits when he has
// published a version: whoever comes last sees what the other one has done. h: 0 for who has the lock, nothing is given back meanwhile.
static void walk(Holder *h) {
    if (!h) atomic_thread_fence(memory_order_seq_cst); // between `next` and `disk`; in the other order it is in announce()
    u64 disk = atomic_load_explicit(&area->disk, memory_order_acquire);
    while (true) {
        const Version *v = h ? announce(&area->stored, h) : atomic_load_explicit(&area->stored, memory_order_acquire);
        const Version *n = atomic_load_explicit(&v->next, memory_order_acquire);
        if (!n) return;
        if (h) versions_walk();
        // n may be something else by now, with any number in it: then `stored` has gone on, and neither the number nor n counts.
        if (atomic_load_explicit((const _Atomic u64 *)&n->end, memory_order_acquire) <= disk) atomic_compare_exchange_strong_explicit(&area->stored, &v, n, memory_order_seq_cst, memory_order_relaxed);
        else if (atomic_load_explicit(&area->stored, memory_order_acquire) == v) return;
    }
}

void versions_synced(i64 me, u64 end) {
    version_leave(me); // walk() announces versions in his name, and what he held on to would hide them
    atomic_store_explicit(&area->disk, end, memory_order_release);
    walk(&area->holder[me]);
    version_leave(me);
}

// --- the queues of what is no longer needed ---

static const Chunk *chunk(u64 at) { return (const Chunk *)at; }

static bool add(Queue *q, Gone g) {
    if (q->end == GONE || !q->last) {
        Chunk *c = shared_take(CHUNK);
        if (!c) return false;
        u64 new = (u64)to_read(c);
        c->next = 0;
        if (q->last) ((Chunk *)to_write(chunk(q->last)))->next = chunk(new); // needs no note: nobody follows the last one
        else q->used = new;
        if (q->first == q->last && q->at == q->end) q->first = new, q->at = 0; // nothing is left in it
        q->last = new, q->end = 0;
    }
    ((Chunk *)to_write(chunk(q->last)))->g[q->end++] = g;
    q->count++, q->bytes += shared_size(g.block);
    return true;
}

static void skip(Queue *q, u64 size) { // the next one is done
    q->count--, q->bytes -= size;
    if (++q->at == GONE && q->first != q->last) q->first = (u64)chunk(q->first)->next, q->at = 0;
}

// Chunks that a commit has used up are needed until it counts: if it dies the queue is as before. A later one gives them back.
static void tidy(Queue *q) {
    while (q->used != q->first && !shared_busy()) {
        const Chunk *c = chunk(q->used);
        q->used = (u64)c->next;
        shared_note((u64 *)to_write(&c->next)); // the block may be something else before this commit counts
        shared_give(c);
    }
}

static u64 number(const Version *v) { return atomic_load_explicit((const _Atomic u64 *)&v->no, memory_order_relaxed); }

typedef struct Held { // all versions from first to last
    u64 first, last;
} Held;

static bool needed(const Gone *g, const Held *held, i64 n) {
    i64 at = 0, end = n;
    while (at < end) { // the first range that does not end before the block was made
        i64 mid = (at + end) / 2;
        if (held[mid].last < g->made) at = mid + 1;
        else end = mid;
    }
    return at < n && held[at].first < g->until;
}

// What the holders hold, from now on or longer: ranges in their order, with something between them. Who holds only the stored
// version or newer ones does not count: what is looked at was dropped by the stored one or before. Gives how many ranges there are,
// and the number of the stored version.
static i64 holders(Held *held, u64 *stored) {
    *stored = atomic_load_explicit(&area->stored, memory_order_acquire)->no; // before the fence, the holders after it
    atomic_thread_fence(memory_order_seq_cst);
    i64 n = 0;
    for (i64 i = 0; i < area->nholders; i++) {
        const Holder *h = &area->holder[i];
        const Version *c = atomic_load_explicit(&h->coming, memory_order_acquire), *b = atomic_load_explicit(&h->last, memory_order_acquire), *a = atomic_load_explicit(&h->first, memory_order_acquire);
        if (!c) continue;
        // `coming` may be a record that is something else by now, with any number in it. Then he will see that himself, and what is
        // given back here is older than all that he can still get. So it may only add to what he surely holds.
        u64 from = number(c), to = from;
        if (a && b) {
            from = number(a);
            if (to < number(b)) to = number(b);
        }
        if (from >= *stored) continue;
        if (to > *stored) to = *stored;
        if (to < from) to = from; // he is just moving on
        i64 at = n++;
        for (; at && held[at - 1].first > from; at--) held[at] = held[at - 1];
        held[at] = (Held){from, to};
    }
    i64 k = 0;
    for (i64 i = 0; i < n; i++)
        if (!k || held[i].first > held[k - 1].last + 1) held[k++] = held[i];
        else if (held[i].last > held[k - 1].last) held[k - 1].last = held[i].last;
    return k;
}

// Goes through the next ones of a queue, but no more than *most: they are given back, or join the slow ones. True: it had to
// stop because of the notes.
static bool look(Queue *q, u64 *most, u64 stored, const Held *held, i64 n) {
    bool slow = q == &st.slow;
    for (u64 may = slow ? st.left : q->count; may && *most; may--, --*most) { // what comes in meanwhile is not looked at
        if (shared_busy()) return true;
        Gone g = chunk(q->first)->g[q->at];
        if (g.until > stored) break;
        bool stays = g.block && needed(&g, held, n);
        if (stays && !slow && q->bytes < LITTLE) break; // most runs end soon: wait for them
        u64 size = g.block ? shared_size(g.block) : 0;
        if (stays ? !add(&st.slow, g) : g.block && !shared_give(g.block)) break; // no memory for a chunk: it waits here
        skip(q, size);
        st.left -= slow;
    }
    return false;
}

static bool give_back(u64 *slow, u64 *due, u64 stored, const Held *held, i64 n) {
    if (!st.left && st.slow.count && (!n || held->first != st.oldest || st.slow.bytes > st.kept + st.kept / 2 + LITTLE)) st.left = st.slow.count, st.oldest = n ? held->first : ~(u64)0;
    if (st.left) {
        if (look(&st.slow, slow, stored, held, n)) return true;
        if (!st.left) st.kept = st.slow.bytes;
    }
    return look(&st.due, due, stored, held, n);
}

typedef struct Place { // in a queue: how far it has been looked at. chunk 0: not at all
    u64 chunk, i;
} Place;

// There is no memory. Everything in the queue is looked at, and what nobody needs is given back. The next one of the queue, which is
// still needed, takes its place, so that the queue gets shorter at its beginning; this needs no memory at all. True: it had to stop
// because of the notes.
static bool close_up(Queue *q, Place *p, u64 stored, const Held *held, i64 n) {
    if (!p->chunk) *p = (Place){q->first, q->at};
    while (p->chunk != q->last || p->i < q->end) {
        if (p->i == GONE) {
            *p = (Place){(u64)chunk(p->chunk)->next, 0};
            continue;
        }
        if (shared_busy()) return true;
        const Gone *g = &chunk(p->chunk)->g[p->i], *next = &chunk(q->first)->g[q->at];
        if (g->until > stored) break;
        p->i++;
        if (g->block && needed(g, held, n)) continue;
        u64 size = g->block ? shared_size(g->block) : 0;
        if (g->block) shared_give(g->block); // it cannot fail: half of the room for notes is left
        if (g != next) {
            Gone *to = to_write(g);
            shared_note((u64 *)&to->block), shared_note(&to->made), shared_note(&to->until);
            shared_step();
            to->block = next->block;
            shared_step();
            to->made = next->made;
            shared_step();
            to->until = next->until;
        }
        skip(q, size);
    }
    *p = (Place){q->last, q->end};
    return false;
}

static u64 stir(u64 h, u64 v) {
    h = (h ^ v) * 0x9E3779B97F4A7C15;
    return h ^ h >> 32;
}

static void save(void) { // the queues, word by word
    u64 *to = (u64 *)&area->state;
    const u64 *from = (const u64 *)&st;
    _Static_assert(sizeof(State) == 18 * 8, "State has words only");
    for (u64 i = 0; i < sizeof(State) / 8 && !failed; i++) {
        if (to[i] == from[i]) continue;
        if (!shared_note(&to[i])) failed = true;
        shared_step();
        if (!failed) to[i] = from[i];
    }
}

static const Version *newest(void) { return atomic_load_explicit(&area->cur, memory_order_relaxed); } // only who has the lock changes it

// Gives back what nobody needs any more, in commits of their own, which publish nothing. So what is given back stays so, whatever
// becomes of the next commit. A commit does more here than it has dropped itself; a little more if much waits, so that a very large
// one, which waits for the disk at first, is worked off without a long pause. What waits is what runs hold, or held when the last look
// at slow ended, half as much again, what the last commits have dropped or what is not on the disk yet, and a few times LITTLE.
// all: there was no memory. Then everything is looked at once, unless nothing has changed since the last time.
static void clean(bool all) {
    const State *s = &area->state;
    u64 slow = 32 + dropped + s->slow.count / 256, due = GONE + 2 * dropped + s->due.count / 256, seen = 0;
    Place in_slow = {0}, in_due = {0};
    for (bool more = true, begins = true; more; begins = false) {
        Held held[area->nholders];
        u64 stored;
        shared_begin(newest()->no + 1);
        st = area->state, failed = false;
        tidy(&st.due), tidy(&st.slow);
        i64 n = holders(held, &stored);
        if (all) {
            u64 sum = stir(1, stored);
            for (i64 i = 0; i < n; i++) sum = stir(stir(sum, held[i].first), held[i].last);
            more = !begins || sum != st.seen;
            seen = begins || sum == seen ? sum : 0; // it has changed on the way: the next one looks again
            if (more) {
                more = close_up(&st.slow, &in_slow, stored, held, n) || close_up(&st.due, &in_due, stored, held, n) || st.due.used != st.due.first || st.slow.used != st.slow.first;
                if (begins) st.oldest = n ? held->first : ~(u64)0; // who leaves on the way makes the next commits look again
                st.left = in_slow.chunk == st.slow.last && in_slow.i == st.slow.end ? 0 : st.slow.count, st.kept = st.slow.bytes;
                if (!more) st.seen = seen; // not before it has ended: who dies on the way leaves the rest to the next one
            }
        } else more = give_back(&slow, &due, stored, held, n);
        if (st.due.first == st.due.last && st.due.at == st.due.end) st.due.at = st.due.end = 0; // empty: its chunk can be filled anew
        save(); // it cannot fail: half of the room for notes is left
        shared_done();
    }
}

// --- the commit ---

bool commit_drop(const void *block, u64 made) {
    bool good = !failed && (made == now ? shared_give(block) : add(&st.due, (Gone){block, made, now})); // made now: nobody has seen it
    dropped += made != now;
    failed |= !good;
    return good;
}

void *commit_take(u64 size) {
    u64 *p = failed ? 0 : shared_take(size);
    failed |= !p;
    if (p) *p = now;
    return p;
}

// A change of a tree cannot stop in the middle. If there is no memory for a node it goes on with one that nobody will ever see.
static bool ready(Space *s, i64 nodes) {
    (void)s, (void)nodes;
    return !failed;
}
static void *take(Space *s, u64 size) {
    (void)s;
    void *p = commit_take(size);
    return p ? p : (u8 *)to_write(area->nowhere) + TREE_MOST * (astray++ % TREE_NODES);
}
static void drop(Space *s, const void *node) {
    (void)s;
    commit_drop(node, *(const u64 *)node);
}

Version *commit_begin(Space *s) {
    const Version *v = newest();
    now = v->no + 1;
    shared_begin(now);
    st = area->state, dropped = 0, failed = false, astray = 0;
    u64 size = sizeof(Version) + 8 * v->nparts;
    Version *w = commit_take(size);
    if (!w || !commit_drop(v, v->no)) {
        commit_undo();
        return 0;
    }
    memcpy(w, v, size);
    w->no = now, w->back = 0;
    atomic_store_explicit(&w->next, 0, memory_order_relaxed);
    *s = (Space){now, now, shared_shift, take, drop, ready};
    return w;
}

void *commit_part(Version *w, i64 i, u64 size) {
    const u64 *was = w->part[i];
    if (was && *was == now) return to_write(was);
    u64 *p = commit_take(size);
    if (!p || (was && !commit_drop(was, *was))) return 0;
    if (was) memcpy(p, was, size);
    else memset(p, 0, size);
    *p = now;
    w->part[i] = to_read(p);
    return p;
}

// What must follow the publishing, also if the one who has published is dead. Nothing has been given back since.
static void settle(void) {
    const Version *v = newest(), *b = area->before;
    if (b == v) return;
    atomic_store_explicit(&((Version *)to_write(b))->next, v, memory_order_release);
    atomic_signal_fence(memory_order_seq_cst); // who looks at it after a death must see these stores in this order
    shared_step();
    if (v->back) atomic_store_explicit(&area->stored, v, memory_order_release);
    else walk(0);
    atomic_signal_fence(memory_order_seq_cst);
    shared_step();
    area->before = v;
}

bool commit_sound(void) {
    save();
    return !failed;
}

bool commit_publish(Version *w) {
    save();
    if (failed) {
        commit_undo();
        return false;
    }
    shared_step();
    atomic_store_explicit(&((Version *)to_write(newest()))->latest, atomic_load_explicit(&w->latest, memory_order_relaxed), memory_order_relaxed);
    atomic_store_explicit(&w->latest, INT64_MAX, memory_order_relaxed);
    atomic_store_explicit(&area->cur, to_read(w), memory_order_release);
    atomic_signal_fence(memory_order_seq_cst);
    shared_step();
    settle();
    shared_done();
    clean(false);
    return true;
}

void commit_undo(void) {
    shared_repair(now - 1);
    if (failed) clean(true);
}

void versions_clean(void) { clean(true); }

void versions_repair(void) {
    settle();
    shared_repair(newest()->no);
}

// What the stored version has and a later one no longer had is part of the newest version again: it must leave the queue.
static bool hole(Queue *q, const Gone *g) {
    if (!shared_note((u64 *)to_write(&g->block))) return false;
    q->bytes -= shared_size(g->block);
    shared_step();
    ((Gone *)to_write(g))->block = 0;
    return true;
}

static bool revive(const Version *stored) {
    u64 i = st.due.at;
    for (const Chunk *c = chunk(st.due.first); c; c = (u64)c == st.due.last ? 0 : c->next, i = 0)
        for (; i < ((u64)c == st.due.last ? st.due.end : GONE); i++) {
            const Gone *g = &c->g[i];
            if (g->block && g->block != stored && g->made <= stored->no && stored->no < g->until && !hole(&st.due, g)) return false; // (its record is not used again)
        }
    return true;
}

bool commit_back(u64 waits, void (*newer)(Space *s, i64 i, const void *part, u64 since, void *arg), void *arg) {
    const Version *v = newest(), *b = atomic_load_explicit(&area->stored, memory_order_relaxed);
    atomic_store_explicit(&area->disk, b->end, memory_order_release); // the journal goes on from here, with the same places once more
    if (b == v) return true;
    Space s;
    Version *w = commit_begin(&s);
    if (!w) return false;
    u64 since = b->no + 1;
    failed |= !revive(b);
    for (u64 i = 0; !failed && i < v->nparts; i++) {
        const u64 *part = v->part[i];
        w->part[i] = b->part[i];
        if (!part || *part < since) continue;
        newer(&s, (i64)i, part, since, arg);
        commit_drop(part, *part);
    }
    const Lost *was = v->lost;
    u64 first = 0, count = was ? was->n : 0;
    while (first < count && was->r[first].to < waits) first++;
    Lost *l = commit_take(sizeof(Lost) + (count - first + 1) * sizeof was->r[0]);
    if (!l || (was && !commit_drop(was, was->made))) {
        commit_undo();
        return false;
    }
    l->made = now, l->n = count - first + 1;
    for (u64 i = first; i < count; i++) l->r[i - first] = was->r[i];
    l->r[count - first].from = since, l->r[count - first].to = v->no;
    w->lost = to_read(l), w->end = b->end, w->back = b->no;
    atomic_store_explicit(&w->latest, INT64_MIN, memory_order_relaxed); // nobody is on what was not stored
    return commit_publish(w);
}

bool version_lost(const Version *stored, u64 no) {
    const Lost *l = stored->lost;
    for (u64 i = l ? l->n : 0; i-- > 0 && no <= l->r[i].to;)
        if (l->r[i].from <= no) return true;
    return false;
}

// --- the start ---

bool versions_open(i64 holders, i64 nparts) {
    _Static_assert(sizeof(Area) + 256 * sizeof(Holder) <= SHARED_AREA, "no room for 256 holders");
    if (holders < 1 || holders > 256) return false;
    area = shared_area();
    area->nholders = holders;
    shared_begin(1);
    u64 size = sizeof(Version) + 8 * (u64)nparts;
    Version *w = shared_take(size);
    void *nowhere = w ? shared_take(TREE_NODES * TREE_MOST) : 0;
    if (!nowhere) {
        shared_repair(0);
        return false;
    }
    memset(w, 0, size);
    w->no = 1, w->nparts = (u64)nparts, w->latest = INT64_MAX;
    area->nowhere = to_read(nowhere), area->before = to_read(w);
    atomic_store_explicit(&area->cur, to_read(w), memory_order_release);
    atomic_store_explicit(&area->stored, to_read(w), memory_order_release);
    shared_done();
    return true;
}

// --- for tests ---

void versions_blocks(void (*each)(void *arg, const void *p, bool given_back_later), void *arg) {
    each(arg, newest(), false);
    if (newest()->lost) each(arg, newest()->lost, false);
    each(arg, area->nowhere, false);
    for (i64 k = 0; k < 2; k++) {
        const Queue *q = k ? &area->state.slow : &area->state.due;
        for (const Chunk *c = chunk(q->used); c; c = (u64)c == q->last ? 0 : c->next) each(arg, c, false);
        u64 at = q->at;
        for (const Chunk *c = chunk(q->first); c; c = (u64)c == q->last ? 0 : c->next, at = 0)
            for (u64 i = at; i < ((u64)c == q->last ? q->end : GONE); i++)
                if (c->g[i].block) each(arg, c->g[i].block, true);
    }
}
