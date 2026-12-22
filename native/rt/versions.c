// Versions of the shared data (versions.h). The lock-free steps are models: tests/workers/records.py.
#include "versions.h"
#include <stdatomic.h>

typedef struct Gone { // a block that is needed by the versions from made to until - 1
    const void *block;
    u64 made, until;
} Gone;

enum { CHUNK = 4096, GONE = (CHUNK - 8) / sizeof(Gone) };
typedef struct Chunk {
    const struct Chunk *next;
    Gone g[GONE];
} Chunk;

typedef struct Queue { // first in, first out
    u64 first, last; // addresses of chunks: numbers, because they are noted as such
    u64 at, end;     // the next one in first, and behind the last one in last
    u64 count, bytes;
} Queue;

typedef struct State {
    Queue due;    // in the order of until
    Queue slow;   // what only slow runs still hold
    u64 dropped;  // how many the last commit added to due
    u64 oldest;   // the oldest version that was held when the last look at slow began
    u64 left;     // how many that look still has to see
    u64 kept;     // bytes in slow when it ended
} State;

typedef struct Holder { // each in cache lines of his own. He holds all versions from first to last
    _Alignas(128) const Version *_Atomic first;
    const Version *_Atomic last;
    const Version *_Atomic coming; // announced, but he may still have to look whether it was too late
} Holder;

typedef struct Area {
    const Version *_Atomic cur;
    _Alignas(128) const Version *_Atomic stored;
    _Alignas(128) State state;
    const Version *before; // the newest version when the last commit began
    i64 nholders;
    Holder holder[];
} Area;

static Area *area; // to be written; all have it from the start
static State st;   // of the commit that goes on; written back when it is published
static u64 now;    // the number that it makes
static bool failed; // it has run out of memory somewhere

#ifdef SHARED_TEST
void shared_step(void);
extern u64 LITTLE; // so that a test with little data comes to all that is done when much waits
#else
#define shared_step() ((void)0)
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

void versions_synced(i64 me, u64 end) {
    while (true) {
        const Version *v = me < 0 ? atomic_load_explicit(&area->stored, memory_order_acquire) : announce(&area->stored, &area->holder[me]);
        const Version *n = atomic_load_explicit(&v->next, memory_order_acquire);
        // If somebody else moves `stored` meanwhile, n may be used again and its end be anything; then the exchange fails.
        if (!n || atomic_load_explicit((const _Atomic u64 *)&n->end, memory_order_relaxed) > end) break;
        atomic_compare_exchange_strong_explicit(&area->stored, &v, n, memory_order_seq_cst, memory_order_relaxed);
    }
    if (me >= 0) version_leave(me);
}

// --- the lists of what is no longer needed ---

static const Chunk *chunk(u64 at) { return (const Chunk *)at; }

static bool add(Queue *q, Gone g) {
    u64 done = 0;
    if (!q->last || q->end == GONE) {
        Chunk *c = shared_take(sizeof(Chunk));
        if (!c) return false;
        c->next = 0;
        if (q->last) ((Chunk *)to_write(chunk(q->last)))->next = to_read(c); // needs no note: nobody follows the last one
        if (!q->first) q->first = (u64)to_read(c), q->at = 0;
        else if (q->at == GONE && q->first == q->last) done = q->first, q->first = (u64)to_read(c), q->at = 0;
        q->last = (u64)to_read(c), q->end = 0;
    }
    ((Chunk *)to_write(chunk(q->last)))->g[q->end++] = g;
    q->count++, q->bytes += shared_size(g.block);
    // If this commit dies the queue begins with the old chunk again. So that is not given back now, but like all others.
    return !done || add(&st.due, (Gone){chunk(done), now, now});
}

static Gone next_gone(const Queue *q) { return chunk(q->first)->g[q->at]; }

static bool skip(Queue *q, u64 size) { // the next one is done
    q->count--, q->bytes -= size;
    if (++q->at < GONE || q->first == q->last) return true;
    const Chunk *c = chunk(q->first);
    q->first = (u64)c->next, q->at = 0;
    return add(&st.due, (Gone){c, now, now});
}

static u64 number(const Version *v) { return atomic_load_explicit((const _Atomic u64 *)&v->no, memory_order_relaxed); }

typedef struct Held {
    u64 first, last;
} Held;

// Goes through the next ones of a queue. False: no memory.
static bool look(Queue *q, u64 most, u64 stored, const Held *held, i64 n) {
    bool slow = q == &st.slow;
    for (u64 may = slow ? st.left : q->count; may && most; may--, most--) { // what comes in meanwhile is not looked at
        Gone g = next_gone(q);
        if (g.until > stored) break;
        bool needed = false;
        for (i64 i = 0; i < n; i++) needed |= held[i].first < g.until && g.made <= held[i].last;
        if (needed && !slow && q->bytes < LITTLE) break; // most runs end soon: wait for them
        u64 size = shared_size(g.block);
        if (needed ? !add(&st.slow, g) : !shared_give(g.block)) return false;
        if (!skip(q, size)) return false;
        st.left -= slow;
    }
    return true;
}

// Gives back what nobody needs any more. In each commit more than the last one has dropped, so that it never gets behind, but not
// all at once. What waits is what runs hold, or held when the last look at slow ended, half as much again, what the last commits
// dropped or what is not on the disk yet, and a few times LITTLE.
static bool give_back(void) {
    u64 stored = atomic_load_explicit(&area->stored, memory_order_acquire)->no; // before the fence, the holders after it
    atomic_thread_fence(memory_order_seq_cst);
    Held held[area->nholders];
    u64 oldest = ~(u64)0, most = 32 + st.dropped;
    u64 more = 2 * most + st.due.count / 256; // after a very large commit much may wait until it is on the disk
    most += st.slow.count / 256;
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
        held[n++] = (Held){from, to};
        if (from < oldest) oldest = from;
    }
    if (!st.left && st.slow.count && (!n || oldest != st.oldest || st.slow.bytes > st.kept + st.kept / 2 + LITTLE)) st.left = st.slow.count, st.oldest = oldest;
    if (st.left) {
        if (!look(&st.slow, most, stored, held, n)) return false;
        if (!st.left) st.kept = st.slow.bytes;
    }
    return look(&st.due, more, stored, held, n);
}

bool commit_drop(const void *block, u64 made) {
    bool good = made == now ? shared_give(block) : add(&st.due, (Gone){block, made, now}); // made now: nobody has seen it
    st.dropped += made != now;
    failed |= !good;
    return good;
}

// --- the commit ---

static bool ready(Space *s, i64 nodes) {
    (void)s;
    return shared_ready(2 * (u64)nodes); // a chunk for what is dropped, too
}
static void *take(Space *s, u64 size) {
    (void)s;
    return shared_take(size);
}
static void drop(Space *s, const void *node) {
    (void)s;
    commit_drop(node, *(const u64 *)node);
}

static const Version *newest(void) { return atomic_load_explicit(&area->cur, memory_order_relaxed); } // only who has the lock changes it

Version *commit_begin(Space *s) {
    _Static_assert(sizeof(State) == 16 * 8, "it is copied and noted word by word");
    const Version *v = newest();
    now = v->no + 1;
    shared_begin(now);
    st = area->state, failed = false;
    bool good = give_back();
    st.dropped = 0;
    u64 size = sizeof(Version) + 8 * v->nparts;
    Version *w = good ? shared_take(size) : 0;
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
    u64 *p = shared_take(size);
    failed |= !p;
    if (!p || (was && !commit_drop(was, *was))) return 0;
    if (was) memcpy(p, was, size);
    else memset(p, 0, size);
    *p = now;
    w->part[i] = to_read(p);
    return p;
}

static void link_last(void) { // the version before the newest one knows the newest one, and what has stepped back is stored
    const Version *v = newest(), *b = area->before;
    if (b != v) atomic_store_explicit(&((Version *)to_write(b))->next, v, memory_order_release);
    if (v->back && atomic_load_explicit(&area->stored, memory_order_relaxed)->no < v->no) {
        atomic_signal_fence(memory_order_seq_cst);
        shared_step();
        atomic_store_explicit(&area->stored, v, memory_order_seq_cst);
    }
}

bool commit_publish(Version *w) {
    u64 *to = (u64 *)&area->state;
    const u64 *from = (const u64 *)&st;
    for (u64 i = 0; i < sizeof(State) / 8 && !failed; i++) {
        if (to[i] == from[i]) continue;
        if (!shared_note(&to[i])) failed = true;
        shared_step();
        if (!failed) to[i] = from[i];
    }
    if (failed) {
        commit_undo();
        return false;
    }
    shared_step();
    area->before = newest();
    atomic_signal_fence(memory_order_seq_cst);
    shared_step();
    atomic_store_explicit(&area->cur, to_read(w), memory_order_release);
    atomic_signal_fence(memory_order_seq_cst); // who looks at it after a death must see these stores in this order
    shared_step();
    link_last(); // only now: if this commit had died before, the block would be free again
    shared_done();
    return true;
}

void commit_undo(void) { shared_repair(now - 1); }

// What the stored version has and a later one no longer had is part of the newest version again: it must leave the queue.
static bool revive(const Version *stored) {
    const Queue q = st.due;
    st.due = (Queue){0};
    u64 at = q.at;
    for (const Chunk *c = chunk(q.first); c; c = (u64)c == q.last ? 0 : c->next, at = 0) {
        for (u64 i = at; i < ((u64)c == q.last ? q.end : GONE); i++) {
            Gone g = c->g[i];
            if (g.made <= stored->no && stored->no < g.until && g.block != stored) continue; // (its record is not used again)
            if (!add(&st.due, g)) return false;
        }
        if (!add(&st.due, (Gone){c, now, now})) return false;
    }
    return true;
}

bool commit_back(u64 waits, void (*newer)(Space *s, i64 i, const void *part, u64 since, void *arg), void *arg) {
    const Version *v = newest(), *b = atomic_load_explicit(&area->stored, memory_order_relaxed), *n;
    while ((n = atomic_load_explicit(&b->next, memory_order_relaxed)) && n->end <= b->end) b = n; // these have no line that could be lost
    atomic_store_explicit(&area->stored, b, memory_order_seq_cst);
    if (b == v) return true;
    Space s;
    Version *w = commit_begin(&s);
    if (!w) return false;
    u64 since = b->no + 1;
    bool good = revive(b);
    for (u64 i = 0; good && i < v->nparts; i++) {
        const u64 *part = v->part[i];
        w->part[i] = b->part[i];
        if (!part || *part < since) continue;
        newer(&s, (i64)i, part, since, arg);
        good = commit_drop(part, *part);
    }
    // The new range. If the one before ends just before the stored version, nobody made that one: it has stepped back, too.
    const Lost *was = v->lost;
    u64 first = 0, count = was ? was->n : 0, from = since;
    while (first < count && was->r[first].to < waits) first++;
    if (first < count && was->r[count - 1].to + 1 == b->no) from = was->r[--count].from;
    Lost *lost = good ? shared_take(sizeof(Lost) + (count - first + 1) * sizeof was->r[0]) : 0;
    if (!lost || (was && !commit_drop(was, was->made))) {
        commit_undo();
        return false;
    }
    lost->made = now, lost->n = count - first + 1;
    for (u64 i = first; i < count; i++) lost->r[i - first] = was->r[i];
    lost->r[count - first].from = from, lost->r[count - first].to = v->no;
    w->lost = to_read(lost), w->end = b->end, w->back = b->no;
    return commit_publish(w);
}

bool version_lost(const Version *stored, u64 no) {
    const Lost *l = stored->lost;
    for (u64 i = l ? l->n : 0; i-- > 0 && no <= l->r[i].to;)
        if (l->r[i].from <= no) return true;
    return false;
}

void versions_repair(void) {
    link_last();
    shared_repair(newest()->no);
}

bool versions_open(i64 holders, i64 nparts) {
    _Static_assert(sizeof(Area) + 256 * sizeof(Holder) <= SHARED_AREA, "no room for 256 holders");
    area = shared_area();
    area->nholders = holders;
    shared_begin(1);
    Version *w = holders <= 256 ? shared_take(sizeof(Version) + 8 * (u64)nparts) : 0;
    if (!w) {
        shared_repair(0);
        return false;
    }
    memset(w, 0, sizeof(Version) + 8 * (u64)nparts);
    w->no = 1, w->nparts = (u64)nparts;
    area->before = to_read(w);
    atomic_store_explicit(&area->cur, to_read(w), memory_order_release);
    atomic_store_explicit(&area->stored, to_read(w), memory_order_release);
    shared_done();
    return true;
}

// --- for tests ---

void versions_blocks(void (*each)(void *arg, const void *p, bool given_back_later), void *arg) {
    each(arg, newest(), false);
    if (newest()->lost) each(arg, newest()->lost, false);
    for (i64 k = 0; k < 2; k++) {
        const Queue *q = k ? &area->state.slow : &area->state.due;
        u64 at = q->at;
        for (const Chunk *c = chunk(q->first); c; c = (u64)c == q->last ? 0 : c->next, at = 0) {
            each(arg, c, false);
            for (u64 i = at; i < ((u64)c == q->last ? q->end : GONE); i++) each(arg, c->g[i].block, true);
        }
    }
}
