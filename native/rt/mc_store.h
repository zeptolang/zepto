// Prototype (mc-proto): the tables in memory that several worker processes share. Included at the end of table.c.
//
// One writer at a time (mc_lock) works on the working trees; readers walk an immutable snapshot of them and never wait.
//   ids    a persistent radix tree id -> version of the row (64 children per node)
//   index  a persistent B+tree of (hash of the value, id), with the number of keys below every child
// A node or version that was made in the epoch that goes on belongs to the writer and is changed in place; an older one
// is copied first (path copying) and retired. The journal process seals an epoch: it copies the roots, and that is the
// snapshot. It becomes the one that readers take (M->cur) after the fsync that covers it, so nobody reads what a crash
// could undo. So there is one copy of a path per fsync batch, not per change.
// A row has a home (the block that routes that write see and change in place, as before) and one published version per
// epoch in which it changed. Values that cannot change (texts) are shared by both.
// What is retired is freed when no worker reads a snapshot that is older.
#define MC_SIZE ((u64)16 << 30)
#define MC_JB ((u64)64 << 20)
enum { MC_COLS = 40, MC_WORKERS = 64, V_HOME = 0, V_EPOCH, V_NEW, VHEAD, BL = 31, BI = 28 };
#define VER(v) ((v) - VHEAD)
#define SEQ __ATOMIC_SEQ_CST

typedef struct RNode {
    u64 epoch;
    void *p[64];
} RNode;
typedef struct BK {
    u64 h;
    i64 id;
} BK;
typedef struct BNode {
    u64 epoch;
    u32 n, leaf;
    BK k[];
} BNode;
#define KIDS(b) ((BNode **)((b)->k + BI))
#define CNT(b) ((u32 *)(KIDS(b) + BI))
#define LEAF_SIZE (sizeof(BNode) + BL * sizeof(BK))
#define INNER_SIZE (sizeof(BNode) + BI * (sizeof(BK) + 12))

typedef struct TRoot {
    RNode *ids;
    i64 shift, n, last;
    u64 has;    // a bit for every column that has an index
    u64 mixed;  // a bit for an index in which two values have the same hash
    BNode *idx[MC_COLS];
} TRoot;
typedef struct Snap {
    u64 epoch;
    i64 seq, ticket;
    TRoot t[];
} Snap;
typedef struct Ret {
    void *p;
    Desc *d; // a value of this type, or 0 for one block
    u64 epoch;
} Ret;
typedef struct McWorker {
    u64 reading;  // the epoch of its oldest snapshot, or 0
    u32 waiting;  // it has answers that wait for the disk
    u32 idle;     // it waits for something to do
    i64 conns;
    i64 pipe[2];
    u64 reads, writes, reruns, lockns, pad[8];
    // mc-threads: connections that move to another worker
    u64 since __attribute__((aligned(128)));  // when the route that runs now took over (ticks of the counter), 0: none runs
    i64 pid;    // the process or the thread
    i64 box[2]; // processes: a pair of sockets, connections come through [0]
    u64 given, taken, signals, gen; // gen: how often it was replaced after a crash
    u64 qh __attribute__((aligned(128))); // threads: a ring of connections, many put, the worker takes
    u64 qt __attribute__((aligned(128)));
    u64 q[1024];
} McWorker;
enum { HOLD_NS = 50, HOLDS = 20000 };
typedef struct McCtl {
    u32 lock __attribute__((aligned(128)));
    u32 owner; // the worker that holds the lock, + 1
    Snap *cur __attribute__((aligned(128)));
    i64 durable;
    u64 epoch __attribute__((aligned(128)));
    i64 seq, ticket;
    u64 txno;
    i64 ntables, nworkers;
    TRoot *work;
    u64 *want; // indexes that readers missed
    u32 want_any;
    u8 *jb[2];
    i64 jn, jwhich;
    u32 jsleep;
    u32 watch; // 1: the watcher sleeps long, and the next worker that starts a route has to wake it
    i64 jpipe[2];
    u64 top;
    u64 bump[80], end[80];
    void *freel[80], *freeb[20];
    Ret *ring;
    u64 rcap, rh, rt;
    u64 live;
    McWorker w[MC_WORKERS] __attribute__((aligned(128)));
    u8 page[MC_SIZE >> 16];
    u64 hold[HOLDS];
} McCtl;

McCtl *mc;
#define M mc
i64 mc_mode;        // 1 reads a snapshot, 2 writes
bool mc_locked, mc_opt, mc_restarting;
bool mc_trying; // the route is tried on a snapshot and may still change something
i64 mc_me = -1;
static Snap *mc_snap;
static TRoot *mc_t;
i64 mc_pos; // where the route stands in the order: 2 * ticket for a writer, 2 * ticket + 1 for a reader

// --- memory ---

static inline bool mc_in(const void *p) { return M && (u64)p - (u64)M < MC_SIZE; }

static u32 mc_size(int c) {
    static const u32 big[] = {1536, 2048, 3072, 4096, 6144, 8192, 12288, 16384, 24576, 32768};
    return c <= 64 ? (u32)c * 16 : big[c - 65];
}

static void *mc_pages(u64 n) {
    u64 at = M->top;
    if (at + (n << 16) > MC_SIZE) failc("out of memory (tables)");
    M->top += n << 16;
    return (u8 *)M + at;
}

static void *mc_raw(u64 size) { // the bytes are whatever they were
    if (size <= 32768) {
        int c = size <= 1024 ? (int)((size + 15) >> 4) : 65;
        if (c == 0) c = 1;
        while (mc_size(c) < size) c++;
        u64 sz = mc_size(c);
        M->live += sz;
        void **f = M->freel[c];
        if (f) {
            M->freel[c] = *f;
            return f;
        }
        if (M->bump[c] + sz > M->end[c]) {
            u8 *p = mc_pages(1);
            M->page[(p - (u8 *)M) >> 16] = (u8)c;
            M->bump[c] = (u64)p, M->end[c] = (u64)p + 65536;
        }
        void *r = (void *)M->bump[c];
        M->bump[c] += sz;
        return r;
    }
    int o = 0;
    while (((u64)65536 << o) < size) o++;
    M->live += (u64)65536 << o;
    void **f = M->freeb[o];
    if (f) {
        M->freeb[o] = *f;
        return f;
    }
    u8 *p = mc_pages((u64)1 << o);
    M->page[(p - (u8 *)M) >> 16] = (u8)(128 + o);
    return p;
}

void *mc_alloc(u64 size) {
    void *p = mc_raw(size);
    memset(p, 0, size);
    return p;
}

static void mc_free(void *p) {
    if (!mc_in(p)) return; // a constant of the program
    u64 at = (u64)p - (u64)M;
    u8 c = M->page[at >> 16];
    if (c >= 128) {
        *(void **)p = M->freeb[c - 128], M->freeb[c - 128] = p, M->live -= (u64)65536 << (c - 128);
        return;
    }
    u64 sz = mc_size(c);
    void **b = (void **)((u8 *)M + (at & ~(u64)65535) + (at & 65535) / sz * sz);
    *b = M->freel[c], M->freel[c] = b, M->live -= sz;
}

static void mc_free_val(Desc *d, u64 v) {
    if (!mc_in((void *)v) && d->kind != K_OPT) return;
    switch (d->kind) {
    case K_STR: case K_BIG:
        mc_free((void *)v);
        return;
    case K_LIST: {
        List *l = (List *)v;
        if (l->kind == SCAN)
            for (i64 i = 0; i < l->len; i++) mc_free_val(d->args[0], list_get(l, i));
        mc_free(l->data), mc_free(l);
        return;
    }
    case K_OPT:
        if (!v) return;
        if (boxed(d->args[0])) {
            mc_free_val(d->args[0], *(u64 *)v);
            mc_free((void *)v);
        } else mc_free_val(d->args[0], v);
        return;
    case K_TUPLE:
        for (i64 i = 0; i < d->n; i++) mc_free_val(d->args[i], ((u64 *)v)[i]);
        mc_free((void *)v);
        return;
    case K_STRUCT:
        for (i64 i = 0; i < d->n; i++) mc_free_val(field_desc(d, i), ((u64 *)v)[i]);
        mc_free((void *)v);
        return;
    case K_ENUM: {
        Variant *k = (Variant *)d->args[1 + ((u64 *)v)[0]];
        for (i64 i = 0; i < k->n; i++) mc_free_val(k->args[i], ((u64 *)v)[1 + i]);
        if (k->n) mc_free((void *)v);
        return;
    }
    default: // maps and sets stay (prototype)
        return;
    }
}

static void mc_retire(void *p, Desc *d) {
    if (!p) return;
    if (M->rt - M->rh == M->rcap) {
        u64 c = M->rcap * 2;
        Ret *b = mc_raw(c * sizeof(Ret));
        for (u64 i = M->rh; i < M->rt; i++) b[i & (c - 1)] = M->ring[i & (M->rcap - 1)];
        mc_free(M->ring);
        M->ring = b, M->rcap = c;
    }
    M->ring[M->rt++ & (M->rcap - 1)] = (Ret){p, d, M->epoch};
}

void mc_reclaim(i64 max) {
    if (M->rh == M->rt) return;
    u64 min = __atomic_load_n(&M->cur, SEQ)->epoch;
    for (i64 i = 0; i < M->nworkers; i++) {
        u64 r = __atomic_load_n(&M->w[i].reading, SEQ);
        if (r && r < min) min = r;
    }
    for (; max > 0 && M->rh < M->rt; max--) {
        Ret *r = &M->ring[M->rh & (M->rcap - 1)];
        if (r->epoch > min) return;
        if (r->d) mc_free_val(r->d, (u64)r->p);
        else mc_free(r->p);
        M->rh++;
    }
}

// --- ids ---

static inline Row ids_get(TRoot *w, i64 id) {
    RNode *n = w->ids;
    i64 s = w->shift;
    if (!n || id < 0 || (id >> s) >> 6) return 0;
    for (; s; s -= 6)
        if (!(n = n->p[(id >> s) & 63])) return 0;
    return n->p[id & 63];
}

static RNode *r_own(RNode *n) {
    if (n && n->epoch == M->epoch) return n;
    RNode *x = n ? mc_raw(sizeof *x) : mc_alloc(sizeof *x);
    if (n) memcpy(x, n, sizeof *x), mc_retire(n, 0);
    x->epoch = M->epoch;
    return x;
}

static RNode *r_set(RNode *n, i64 s, i64 id, void *v) {
    if (!n && !v) return 0;
    n = r_own(n);
    i64 i = (id >> s) & 63;
    void *x = n->p[i] = s ? r_set(n->p[i], s - 6, id, v) : v;
    if (x) return n;
    for (i = 0; i < 64; i++)
        if (n->p[i]) return n;
    mc_retire(n, 0);
    return 0;
}

static void ids_set(TRoot *w, i64 id, Row v) {
    if (!w->ids) w->shift = 0;
    while ((id >> w->shift) >> 6) {
        if (w->ids) {
            RNode *n = r_own(0);
            n->p[0] = w->ids, w->ids = n;
        }
        w->shift += 6;
    }
    w->ids = r_set(w->ids, w->shift, id, v);
}

static Row r_from(RNode *n, i64 s, i64 id, RNode **leaf) { // the first row whose id is not below
    if (!n) return 0;
    i64 i = (id >> s) & 63;
    if (s == 0) {
        for (; i < 64; i++)
            if (n->p[i]) return *leaf = n, n->p[i];
        return 0;
    }
    for (; i < 64; i++, id = 0)
        if (n->p[i]) {
            Row r = r_from(n->p[i], s - 6, id, leaf);
            if (r) return r;
        }
    return 0;
}

// --- indexes ---

static inline bool b_less(BK a, BK b) { return a.h < b.h || (a.h == b.h && a.id < b.id); }

static inline u32 b_lower(BNode *b, BK k) { // the first key that is not below k
    u32 lo = 0, n = b->n;
    while (n > 0) {
        u32 m = n / 2;
        if (b_less(b->k[lo + m], k)) lo += m + 1, n -= m + 1;
        else n = m;
    }
    return lo;
}

static inline u32 b_kid(BNode *b, BK k) { // the child in which k belongs
    u32 i = b_lower(b, k);
    if (i < b->n && !b_less(k, b->k[i])) return i;
    return i ? i - 1 : 0;
}

static BNode *b_new(bool leaf) {
    BNode *b = mc_raw(leaf ? LEAF_SIZE : INNER_SIZE);
    b->epoch = M->epoch, b->n = 0, b->leaf = leaf;
    return b;
}

static BNode *b_own(BNode *b) {
    if (b->epoch == M->epoch) return b;
    BNode *x = mc_raw(b->leaf ? LEAF_SIZE : INNER_SIZE);
    memcpy(x, b, b->leaf ? LEAF_SIZE : INNER_SIZE);
    x->epoch = M->epoch;
    mc_retire(b, 0);
    return x;
}

static u32 b_total(BNode *b) {
    if (b->leaf) return b->n;
    u32 s = 0;
    for (u32 i = 0; i < b->n; i++) s += CNT(b)[i];
    return s;
}

static void b_open(BNode *b, u32 i) { // room at i
    memmove(b->k + i + 1, b->k + i, (b->n - i) * sizeof(BK));
    if (!b->leaf) {
        memmove(KIDS(b) + i + 1, KIDS(b) + i, (b->n - i) * 8);
        memmove(CNT(b) + i + 1, CNT(b) + i, (b->n - i) * 4);
    }
    b->n++;
}

static BNode *b_split(BNode *b, u32 at) {
    BNode *r = b_new(b->leaf);
    r->n = b->n - at, b->n = at;
    memcpy(r->k, b->k + at, r->n * sizeof(BK));
    if (!b->leaf) memcpy(KIDS(r), KIDS(b) + at, r->n * 8), memcpy(CNT(r), CNT(b) + at, r->n * 4);
    return r;
}

static BNode *b_ins(BNode **p, BK k, bool *did) { // the new node to the right, if it had to be split
    BNode *b = *p = b_own(*p), *r = 0;
    if (b->leaf) {
        u32 i = b_lower(b, k);
        if (i < b->n && b->k[i].h == k.h && b->k[i].id == k.id) return *did = false, (BNode *)0;
        if (b->n == BL) {
            u32 at = i == BL ? BL - 1 : BL / 2;
            r = b_split(b, at);
            if (i > at) b = r, i -= at;
        }
        b_open(b, i);
        b->k[i] = k;
        return *did = true, r;
    }
    u32 i = b_kid(b, k);
    if (i == 0 && b_less(k, b->k[0])) b->k[0] = k;
    BNode *x = b_ins(&KIDS(b)[i], k, did);
    CNT(b)[i] += *did;
    if (!x) return 0;
    u32 t = b_total(x);
    CNT(b)[i] -= t, i++;
    if (b->n == BI) {
        u32 at = i == BI ? BI - 1 : BI / 2;
        r = b_split(b, at);
        if (i > at) b = r, i -= at;
    }
    b_open(b, i);
    b->k[i] = x->k[0], KIDS(b)[i] = x, CNT(b)[i] = t;
    return r;
}

static void idx_add(BNode **root, BK k) {
    if (!*root) *root = b_new(true);
    bool did;
    BNode *r = b_ins(root, k, &did);
    if (!r) return;
    BNode *b = b_new(false);
    b->n = 2, b->k[0] = (*root)->k[0], b->k[1] = r->k[0];
    KIDS(b)[0] = *root, KIDS(b)[1] = r, CNT(b)[0] = b_total(*root), CNT(b)[1] = b_total(r);
    *root = b;
}

static bool b_del(BNode **p, BK k) {
    BNode *b = *p = b_own(*p);
    u32 i = b->leaf ? b_lower(b, k) : b_kid(b, k);
    if (b->leaf) {
        if (i == b->n || b->k[i].h != k.h || b->k[i].id != k.id) return false;
    } else {
        if (!b_del(&KIDS(b)[i], k)) return false;
        if (--CNT(b)[i]) return true;
        mc_retire(KIDS(b)[i], 0);
        memmove(KIDS(b) + i, KIDS(b) + i + 1, (b->n - i - 1) * 8);
        memmove(CNT(b) + i, CNT(b) + i + 1, (b->n - i - 1) * 4);
    }
    memmove(b->k + i, b->k + i + 1, (b->n - i - 1) * sizeof(BK));
    b->n--;
    return true;
}

static void idx_del(BNode **root, BK k) {
    if (!*root) return;
    b_del(root, k);
    while (!(*root)->leaf && (*root)->n == 1) {
        BNode *b = *root;
        *root = KIDS(b)[0];
        mc_retire(b, 0);
    }
    if ((*root)->n == 0) mc_retire(*root, 0), *root = 0;
}

static i64 b_rank(BNode *b, BK k) { // how many keys are below k
    i64 r = 0;
    while (b && !b->leaf) {
        u32 i = b_kid(b, k);
        for (u32 j = 0; j < i; j++) r += CNT(b)[j];
        b = KIDS(b)[i];
    }
    return b ? r + b_lower(b, k) : r;
}

typedef struct Cur {
    BNode *b[16];
    u32 i[16];
    i64 d;
} Cur;

static void cur_seek(Cur *c, BNode *b, BK k) {
    c->d = -1;
    while (b) {
        u32 i = b->leaf ? b_lower(b, k) : b_kid(b, k);
        c->b[++c->d] = b, c->i[c->d] = i;
        b = b->leaf ? 0 : KIDS(b)[i];
    }
}

static bool cur_next(Cur *c, BK *k) {
    while (c->d >= 0 && c->i[c->d] >= c->b[c->d]->n)
        if (--c->d >= 0) c->i[c->d]++;
    if (c->d < 0) return false;
    while (!c->b[c->d]->leaf) c->b[c->d + 1] = KIDS(c->b[c->d])[c->i[c->d]], c->i[c->d + 1] = 0, c->d++;
    *k = c->b[c->d]->k[c->i[c->d]++];
    return true;
}

// --- the lock of the writer, snapshots ---

int __ulock_wait(u32 op, void *p, u64 v, u32 us);
int __ulock_wake(u32 op, void *p, u64 v);

void mc_orphan(void) { // the journal process is gone: nothing can be stored any more
    if (mc_me >= 0 && sys_call(173, 39, 0, 0, 0, 0, 0, 0) == 1) sys_exit(1);
}

static void mc_wait(u32 *p, u32 v) {
#ifdef __APPLE__
    if (__ulock_wait(3, p, v, 1000000) < 0) mc_orphan();
#else
    sys_linux(98, (i64)p, 0, v, 0, 0, 0);
#endif
}

// How long the lock was held, for the numbers in the design: a histogram in steps of 50 ns.
static u64 mc_t0;
static inline u64 mc_clock(void) { // ns
    u64 t, f;
    __asm__ volatile("mrs %0, cntvct_el0" : "=r"(t));
    __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(f));
    return t / f * 1000000000 + t % f * 1000000000 / f;
}

Str *mc_holds(void) {
    u64 n = 0, x = 0, sum = 0, m = 0, p50 = 0, p90 = 0;
    for (i64 i = 0; i < HOLDS; i++) n += M->hold[i];
    for (i64 i = 0; i < HOLDS; i++) {
        x += M->hold[i];
        if (!p50 && 2 * x >= n && n) p50 = i * HOLD_NS + HOLD_NS / 2;
        if (!p90 && 10 * x >= 9 * n && n) p90 = i * HOLD_NS + HOLD_NS / 2;
        if (100 * x <= 98 * n) m += M->hold[i], sum += M->hold[i] * (i * HOLD_NS + HOLD_NS / 2);
    }
    return rt_sprintf("lock: held %d times, median %d ns, p90 %d ns, mean without the longest 2%% %d ns\n", (i64)n, (i64)p50, (i64)p90, (i64)(m ? sum / m : 0));
}

void mc_lock(void) {
    u32 *l = &M->lock, z = 0;
    for (i64 i = 0; i < 400; i++) {
        z = 0;
        if (!__atomic_load_n(l, __ATOMIC_RELAXED) && __atomic_compare_exchange_n(l, &z, 1, false, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) goto have;
        __asm__ volatile("isb");
    }
    while (__atomic_exchange_n(l, 2, __ATOMIC_ACQUIRE)) mc_wait(l, 2);
have:
    __atomic_store_n(&M->owner, (u32)(mc_me + 1), __ATOMIC_RELAXED);
    mc_locked = true;
    mc_t0 = mc_clock();
    tx.no = ++M->txno;
}

void mc_unlock(void) {
    mc_locked = false;
    if (mc_me >= 0) {
        u64 k = (mc_clock() - mc_t0) / HOLD_NS;
        M->hold[k < HOLDS ? k : HOLDS - 1]++; // under the lock
    }
    __atomic_store_n(&M->owner, 0, __ATOMIC_RELAXED);
    if (__atomic_exchange_n(&M->lock, 0, __ATOMIC_RELEASE) == 2) {
#ifdef __APPLE__
        __ulock_wake(3, &M->lock, 0);
#else
        sys_linux(98, (i64)&M->lock, 1, 1, 0, 0, 0);
#endif
    }
}

#ifdef __APPLE__
int usleep(unsigned);
#else
i64 usleep(u32 us) { // no C library there
    i64 t[2] = {us / 1000000, us % 1000000 * 1000};
    return sys_linux(101, (i64)t, 0, 0, 0, 0, 0);
}
#endif

static void mc_need(void) {
    if (mc_mode != 2 || mc_locked) return;
    mc_lock();
    while (M->jn > (i64)MC_JB / 2) mc_unlock(), usleep(100), mc_lock();
}

struct TryFrame;
extern struct TryFrame *rt_try_top, *rt_route_frame;
_Noreturn void rt_unwind(struct TryFrame *f, Str *msg);
extern i64 rt_fail_status, rt_fail_has;

static void mc_once_more(void) { // a route on a snapshot starts again, alone
    mc_restarting = true;
    struct TryFrame *f = rt_route_frame;
    rt_fail_status = rt_fail_has = rt_caught_status = rt_caught_has = 0;
    rt_try_top = *(struct TryFrame **)f; // prev
    rt_unwind(f, S("again"));
}

// What cannot be done twice (fetch, send, print): a route that may still change something must not be run again after it.
// So it runs again now, before it.
void mc_effect(void) {
    if (mc_on && mc_mode == 1 && mc_trying) mc_once_more();
}

// Files are not in the snapshot, and the clock must agree with the order of the changes: such a route is alone from here on.
void mc_alone(void) {
    if (!mc_on) return;
    if (mc_mode == 1) mc_once_more();
    mc_need();
}

void mc_clock_read(void) {
    if (mc_on && mc_mode == 2) mc_need();
}

static void mc_write(void) { // before a change
    if (mc_mode == 1) mc_once_more(); // it was tried as a reader
    mc_need();
}

void mc_begin(i64 mode) {
    mc_mode = mode;
    if (mode != 1) {
        mc_t = M->work;
        return;
    }
    Snap *s;
    do {
        s = __atomic_load_n(&M->cur, SEQ);
        __atomic_store_n(&M->w[mc_me].reading, s->epoch, SEQ);
    } while (__atomic_load_n(&M->cur, SEQ) != s);
    mc_snap = s, mc_t = s->t, mc_pos = 2 * s->ticket + 1;
#if MC_BUG == 1 // for testing the tests: readers look at what the writer is changing
    mc_t = M->work;
#endif
}

void mc_end(void) {
    if (mc_locked) mc_unlock();
    if (mc_mode == 1) __atomic_store_n(&M->w[mc_me].reading, 0, SEQ), M->w[mc_me].reads++;
    mc_mode = 0;
}

Snap *mc_seal(void) {
    Snap *s = mc_raw(sizeof *s + M->ntables * sizeof(TRoot));
    s->epoch = M->epoch, s->seq = M->seq, s->ticket = M->ticket;
    memcpy(s->t, M->work, M->ntables * sizeof(TRoot));
    M->epoch++;
    return s;
}

// --- rows ---

static inline TRoot *mc_root(Table *t) {
    mc_need();
    return &mc_t[t->no];
}
static inline Row mc_out(Row v) { return !v || mc_mode == 1 ? v : (Row)VER(v)[V_HOME]; }

static Row mc_by_id(Table *t, i64 id) { return mc_out(ids_get(mc_root(t), id)); }

static u64 mc_keep(Desc *d, u64 v) { // a copy of a value in the shared memory
    bool on = rt_arena_on;
    i64 cur = rt_arena_cur;
    rt_arena_on = true, rt_arena_cur = AR_STORE;
    v = value_keep(d, v);
    rt_arena_on = on, rt_arena_cur = cur;
    return v;
}

static Row mc_ver(Table *t, Row home) {
    Row v = (Row)mc_raw(8 * (VHEAD + t->d->ncols)) + VHEAD;
    VER(v)[V_HOME] = (u64)home, VER(v)[V_EPOCH] = M->epoch, VER(v)[V_NEW] = 0;
    HEADER(home)[H_VER] = (u64)v;
    return v;
}

static Row mc_row_new(Table *t) {
    Row r = (Row)mc_alloc(8 * (HEAD + t->d->ncols)) + HEAD;
    VER(mc_ver(t, r))[V_NEW] = 1; // its words are written when the transaction ends
    return r;
}

static void mc_unmade(Row r) { // it never became a row
    mc_retire(VER((Row)HEADER(r)[H_VER]), 0), mc_retire(HEADER(r), 0);
}

static i64 *mc_last_of(Table *t) { return &mc_root(t)->last; }

static bool mc_key(Table *t, i64 c, Row r, BK *k) {
    Desc *d = field_desc(t->d->row, c);
    if (!reflexive(d, r[c])) return false;
    *k = (BK){hash_of(d, r[c]), (i64)r[0]};
    return true;
}

static void mc_lost(Table *t, i64 c, Row r) {
#ifdef MC_CHECK
    failf("%s %d was not in the index %d", t->d->name, (i64)r[0], c);
#endif
}

static void mc_index(Table *t, TRoot *w, i64 c, Row r, bool add) {
    BK k;
    if (!mc_key(t, c, r, &k)) return;
    if (!add) {
        i64 before = b_rank(w->idx[c], (BK){~(u64)0, 0});
        idx_del(&w->idx[c], k);
        if (b_rank(w->idx[c], (BK){~(u64)0, 0}) != before - 1) mc_lost(t, c, r);
        return;
    }
    if (w->idx[c] && !(w->mixed >> c & 1)) { // do all values with this hash agree?
        Cur u;
        BK o;
        cur_seek(&u, w->idx[c], (BK){k.h, 0});
        if (cur_next(&u, &o) && o.h == k.h && o.id != k.id) {
            Row x = ids_get(w, o.id);
            x = x ? (Row)VER(x)[V_HOME] : 0;
            if (x && !rt_eq(field_desc(t->d->row, c), x[c], r[c])) w->mixed |= (u64)1 << c;
        }
    }
    idx_add(&w->idx[c], k);
}

static void mc_link(Table *t, Row r, bool add) {
    TRoot *w = &M->work[t->no];
    for (u64 b = w->has; b; b &= b - 1) mc_index(t, w, __builtin_ctzll(b), r, add);
}

static void mc_put(Table *t, Row r) {
    TRoot *w = &M->work[t->no];
    if (!ids_get(w, (i64)r[0])) w->n++;
    Row v = (Row)HEADER(r)[H_VER];
    if (VER(v)[V_NEW]) v[0] = r[0];
    ids_set(w, (i64)r[0], v);
    if ((i64)r[0] > w->last) w->last = (i64)r[0];
    mc_link(t, r, true);
}

static void mc_take(Table *t, Row r) {
    TRoot *w = &M->work[t->no];
    mc_link(t, r, false);
    ids_set(w, (i64)r[0], 0);
    w->n--;
}

static void mc_move(Table *t, Row from, Row to) {
    TRoot *w = &M->work[t->no];
    for (u64 b = w->has; b; b &= b - 1) {
        i64 c = __builtin_ctzll(b);
        if (from[c] == to[c] || same_value(t, from, to, c)) continue;
        mc_index(t, w, c, from, false), mc_index(t, w, c, to, true);
    }
}

#ifdef MC_CHECK
static void mc_check_ix(Table *t, TRoot *w, i64 c, const char *at) {
    RNode *leaf;
    i64 n = 0;
    for (Row v = r_from(w->ids, w->shift, 0, &leaf); v; v = ((i64)v[0] + 1) >> w->shift >> 6 ? 0 : r_from(w->ids, w->shift, (i64)v[0] + 1, &leaf)) {
        BK k, o;
        n++;
        if (!mc_key(t, c, (Row)VER(v)[V_HOME], &k)) continue;
        Cur u;
        cur_seek(&u, w->idx[c], k);
        if (!cur_next(&u, &o) || o.h != k.h || o.id != k.id) failf("%c: %s %d is not in the index %d (%d of %d rows)", at, t->d->name, (i64)v[0], c, n, w->n);
    }
}
#else
#define mc_check_ix(t, w, c, at) ((void)0)
#endif

static void mc_build(Table *t, i64 c) { // the index of a column
    TRoot *w = &M->work[t->no];
    if (w->has >> c & 1) return;
    RNode *leaf;
    for (Row v = r_from(w->ids, w->shift, 0, &leaf); v; v = ((i64)v[0] + 1) >> w->shift >> 6 ? 0 : r_from(w->ids, w->shift, (i64)v[0] + 1, &leaf))
        mc_index(t, w, c, (Row)VER(v)[V_HOME], true);
    w->has |= (u64)1 << c;
    mc_check_ix(t, w, c, "built");
}

// Lists and maps in a home row are changed in place by the program, and what they grow into lies in the memory of the
// request. So the blocks of such a value are noted before a change; if the value is another one when the transaction ends,
// they are freed. The published version has a copy of its own.
typedef struct Gone_ {
    Row r;
    i64 c;
    u64 v;
    void *block;
} Gone_;
static Gone_ *gone_;
static i64 ngone_, capgone_;

static bool mc_walk(Desc *d, u64 v, Row r, i64 c, u64 top) { // notes the blocks (r != 0), or says whether all are shared
#define BLOCK(p) do { \
        void *b_ = (void *)(p); \
        if (!r) { if (b_ && rt_in_arena(b_)) return false; } \
        else if (mc_in(b_)) { \
            gone_ = grown(gone_, ngone_, &capgone_, sizeof(Gone_)); \
            gone_[ngone_++] = (Gone_){r, c, top, b_}; \
        } \
    } while (0)
    switch (d->kind) {
    case K_STR: case K_BIG:
        BLOCK(v);
        return true;
    case K_LIST: {
        List *l = (List *)v;
        BLOCK(l->data);
        if (l->kind == SCAN)
            for (i64 i = 0; i < l->len; i++)
                if (!mc_walk(d->args[0], list_get(l, i), r, c, top)) return false;
        BLOCK(l);
        return true;
    }
    case K_OPT:
        if (!v) return true;
        if (!boxed(d->args[0])) return mc_walk(d->args[0], v, r, c, top);
        if (!mc_walk(d->args[0], *(u64 *)v, r, c, top)) return false;
        BLOCK(v);
        return true;
    case K_TUPLE: case K_STRUCT:
        for (i64 i = 0; i < d->n; i++)
            if (!mc_walk(d->kind == K_TUPLE ? d->args[i] : field_desc(d, i), ((u64 *)v)[i], r, c, top)) return false;
        BLOCK(v);
        return true;
    case K_ENUM: {
        Variant *k = (Variant *)d->args[1 + ((u64 *)v)[0]];
        for (i64 i = 0; i < k->n; i++)
            if (!mc_walk(k->args[i], ((u64 *)v)[1 + i], r, c, top)) return false;
        if (k->n) BLOCK(v);
        return true;
    }
    case K_MAP: case K_SET:
        return r != 0; // prototype: always copied, never freed
    }
    return true;
#undef BLOCK
}

static bool mc_noted(u64 v) {
    for (i64 i = 0; i < ngone_; i++)
        if (gone_[i].v == v) return true;
    return false;
}

static void mc_noting(Table *t, Row r) {
    bool on = rt_arena_on;
    rt_arena_on = false;
    for (i64 c = 1; c < t->d->ncols; c++) {
        Desc *d = field_desc(t->d->row, c);
        if (copies(d) && !mc_noted(r[c])) mc_walk(d, r[c], r, c, r[c]);
    }
    rt_arena_on = on;
}

// New values of this transaction in rows: what is not there any more when it ends is freed.
typedef struct Fresh {
    Row r;
    Desc *d;
    i64 c;
    u64 v;
} Fresh;
static Fresh *fresh;
static i64 nfresh, capfresh;

static void mc_own(Table *t, Row r, Row was) { // was: the row before the change, or 0 for a new one
    for (i64 c = 1; c < t->d->ncols; c++) {
        Desc *d = field_desc(t->d->row, c);
        if (d->kind == K_INT || d->kind == K_BOOL || d->kind == K_FLOAT || (was && r[c] == was[c])) continue;
        if (was && copies(d) && rt_eq(d, r[c], was[c]) && mc_walk(d, r[c], 0, 0, 0)) continue;
        r[c] = mc_keep(d, r[c]);
        if (!mc_in((void *)r[c])) continue;
        bool on = rt_arena_on;
        rt_arena_on = false;
        fresh = grown(fresh, nfresh, &capfresh, sizeof(Fresh));
        rt_arena_on = on;
        fresh[nfresh++] = (Fresh){r, d, c, r[c]};
    }
}

static void mc_restore(Table *t, Row r, Row from) {
    for (i64 c = 0; c < t->d->ncols; c++) {
        Desc *d = field_desc(t->d->row, c);
        if (!copies(d)) r[c] = from[c];
        else if (!rt_eq(d, r[c], from[c]) || !mc_walk(d, r[c], 0, 0, 0)) r[c] = mc_keep(d, from[c]);
    }
}

static void mc_ended(bool undone) { // frees what was in rows for a part of the transaction only
    for (i64 i = 0; i < nfresh; i++)
        if ((undone || fresh[i].r[fresh[i].c] != fresh[i].v) && !(copies(fresh[i].d) && mc_noted(fresh[i].v))) mc_retire((void *)fresh[i].v, fresh[i].d);
    for (i64 i = 0; i < ngone_; i++)
        if (gone_[i].r[gone_[i].c] != gone_[i].v) mc_retire(gone_[i].block, 0);
    nfresh = ngone_ = 0;
}

static void mc_publish(void) { // the changes of the transaction go into versions
    mc_ended(false);
    for (i64 i = 0; i < tx.nchanges; i++) {
        Change *c = &tx.changes[i];
        Table *t = c->t;
        Row r = c->r, v = (Row)HEADER(r)[H_VER];
        Row there = ids_get(&M->work[t->no], c->id);
        if (there != v) { // deleted
            for (i64 k = 1; k < t->d->ncols; k++) {
                Desc *d = field_desc(t->d->row, k);
                if (d->kind == K_INT || d->kind == K_FLOAT || d->kind == K_BOOL) continue;
                if (mc_in((void *)r[k])) mc_retire((void *)r[k], d);
                if (!VER(v)[V_NEW] && v[k] != r[k] && mc_in((void *)v[k])) mc_retire((void *)v[k], d);
            }
            mc_retire(HEADER(r), 0), mc_retire(VER(v), 0);
            continue;
        }
        Row to = v;
        bool first = VER(v)[V_NEW]; // it was added in this transaction
        if (VER(v)[V_EPOCH] != M->epoch) {
            to = mc_ver(t, r);
            ids_set(&M->work[t->no], c->id, to);
        }
        VER(to)[V_NEW] = 0;
        to[0] = r[0];
        for (i64 k = 1; k < t->d->ncols; k++) {
            Desc *d = field_desc(t->d->row, k);
            u64 old = first ? 0 : v[k], x = r[k];
            if (copies(d)) x = !first && rt_eq(d, old, x) ? old : mc_keep(d, x);
            to[k] = x;
            if (old != x && d->kind != K_INT && d->kind != K_FLOAT && d->kind != K_BOOL && mc_in((void *)old)) mc_retire((void *)old, d);
        }
        if (to != v) mc_retire(VER(v), 0);
    }
}

void mc_poke(void) {
    if (__atomic_load_n(&M->jsleep, SEQ)) {
        u8 b = 1;
        sys_write(M->jpipe[1], &b, 1);
    }
}

#ifdef MC_CHECK
static i64 b_check(BNode *b, BK *last, i64 depth) {
    i64 n = 0;
    for (u32 i = 0; i < b->n; i++) {
        if (b->leaf) {
            if (n + depth && !b_less(*last, b->k[i]) && last->h) failf("tree: order");
            *last = b->k[i], n++;
        } else {
            i64 x = b_check(KIDS(b)[i], last, depth + 1);
            if (x != CNT(b)[i]) failf("tree: count %d is %d", (i64)CNT(b)[i], x);
            n += x;
        }
    }
    return n;
}
static void mc_check(const char *at) { // every index has exactly the rows of its table
    for (i64 i = 0; i < M->ntables; i++) {
        Table *t = all_tables[i];
        TRoot *w = &M->work[i];
        i64 n = 0;
        RNode *leaf;
        for (Row v = r_from(w->ids, w->shift, 0, &leaf); v; v = ((i64)v[0] + 1) >> w->shift >> 6 ? 0 : r_from(w->ids, w->shift, (i64)v[0] + 1, &leaf)) {
            n++;
            Row r = (Row)VER(v)[V_HOME];
            if ((Row)HEADER(r)[H_VER] != v || r[0] != v[0]) failf("%c: %s %d: home and version", at, t->d->name, (i64)v[0]);
            for (i64 c = 1; c < t->d->ncols; c++) {
                BK k, o;
                if (!rt_eq(field_desc(t->d->row, c), v[c], r[c])) failf("%c: %s %d column %d differs from its version", at, t->d->name, (i64)v[0], c);
                if (!(w->has >> c & 1) || !mc_key(t, c, r, &k)) continue;
                Cur u;
                cur_seek(&u, w->idx[c], k);
                if (!cur_next(&u, &o) || o.h != k.h || o.id != k.id) failf("%c: %s %d is not in the index %d", at, t->d->name, (i64)v[0], c);
            }
        }
        if (n != w->n) failf("%c: %s has %d rows, not %d", at, t->d->name, n, w->n);
        for (i64 c = 1; c < t->d->ncols; c++) {
            BK last = {0, 0};
            i64 x = w->has >> c & 1 && w->idx[c] ? b_check(w->idx[c], &last, 0) : n;
            if (x != n && field_desc(t->d->row, c)->kind != K_FLOAT) failf("%c: the index %d of %s has %d entries for %d rows", at, c, t->d->name, x, n);
        }
    }
}
#endif

i64 mc_commit(void) {
    if (mc_mode == 1) return 0; // what a snapshot shows is on the disk
    if (!mc_locked) return 0;   // no table was used
    bool changed = tx.nchanges > 0;
    if (changed) {
        JournalLine l = {0};
        for (i64 i = 0; i < tx.nchanges; i++) {
            Change *c = &tx.changes[i];
            Row v = ids_get(&M->work[c->t->no], c->id);
            journal_row(&l, c->t->d, c->id, v ? c->r : 0);
        }
        buf_c(&l.b, "]\n");
        mc_publish();
        memcpy(M->jb[M->jwhich] + M->jn, l.b.p, l.b.n);
        __atomic_store_n(&M->jn, M->jn + l.b.n, SEQ);
        M->seq++;
        M->w[mc_me].writes++;
        mc_check("commit");
        mc_reclaim(64);
    }
    i64 seq = M->seq;
    mc_pos = changed ? 2 * ++M->ticket : 2 * M->ticket + 1;
    clear_tx();
    mc_unlock();
    if (changed) mc_poke();
    return seq;
}

static void mc_undone(void) { // after tx_undo has put the rows back
    if (!mc_locked) return;
    mc_ended(true);
    mc_check("undo");
}

// --- questions ---

typedef struct Query {
    Table *t;
    TRoot *w;
    i64 n;
    const u64 *conds;
    i64 how; // 0 nothing, 1 by an index, 2 all rows, 3 one row
    Cur c;
    u64 h;
    i64 id;
    bool check;
    RNode *leaf; // the leaf of the id tree that was used last
    i64 leaf_no;
} Query;

static void q_start(Query *q, Table *t, i64 n, const u64 *conds) {
    q->leaf = 0, q->t = t, q->w = mc_root(t), q->n = n, q->conds = conds, q->id = 0, q->check = n > 1;
    q->how = 2;
    if (n == 0) return;
    BK k[16];
    Cur c[16];
    if (n > 16) return (void)(q->check = true);
    for (i64 i = 0; i < n; i++) {
        i64 col = (i64)conds[2 * i];
        if (col == 0) {
            q->how = 3, q->id = (i64)conds[2 * i + 1], q->check = true;
            return;
        }
        Desc *d = field_desc(t->d->row, col);
        if (!reflexive(d, conds[2 * i + 1])) {
            q->how = 0;
            return;
        }
        if (!(q->w->has >> col & 1)) {
            if (mc_mode == 2) mc_build(t, col);
            else { // a snapshot without it: look at every row, and let the journal process make the index
                if (!(__atomic_fetch_or(&M->want[t->no], (u64)1 << col, SEQ) >> col & 1)) __atomic_store_n(&M->want_any, 1, SEQ), mc_poke();
                q->check = true;
                return;
            }
        }
        k[i] = (BK){hash_of(d, conds[2 * i + 1]), 0};
        if (q->w->mixed >> col & 1) q->check = true;
    }
    i64 best = 0;
    if (n > 1) { // the shortest list, by the counts in the trees
        i64 len = INT64_MAX;
        for (i64 i = 0; i < n; i++) {
            BNode *b = q->w->idx[conds[2 * i]];
            i64 x = b_rank(b, (BK){k[i].h + 1, 0}) - b_rank(b, k[i]);
            if (x < len) len = x, best = i;
        }
        if (len == 0) {
            q->how = 0;
            return;
        }
    }
    cur_seek(&c[0], q->w->idx[conds[2 * best]], k[best]);
    q->c = c[0], q->h = k[best].h, q->how = 1;
}

// The row with an id that is in the tree. Ids found one after another are often neighbours: the last leaf is kept.
static inline Row q_get(Query *q, i64 id) {
    if (q->leaf && id >> 6 == q->leaf_no) return q->leaf->p[id & 63];
    RNode *n = q->w->ids;
    for (i64 s = q->w->shift; s; s -= 6) n = n->p[(id >> s) & 63];
    q->leaf = n, q->leaf_no = id >> 6;
    return n->p[id & 63];
}

static Row q_next(Query *q) {
    for (;;) {
        Row r = 0;
        if (q->how == 1) {
            BK k;
            if (!cur_next(&q->c, &k) || k.h != q->h) return 0;
            r = mc_out(q_get(q, k.id));
        } else if (q->how == 2) {
            Row v = 0;
            if (q->leaf && q->id >> 6 == q->leaf_no)
                for (i64 i = q->id & 63; i < 64 && !(v = q->leaf->p[i]); i++) {}
            if (!v) {
                if (q->leaf && q->id >> 6 == q->leaf_no) q->id = (q->id | 63) + 1;
                if (q->id >> q->w->shift >> 6) return 0;
                v = r_from(q->w->ids, q->w->shift, q->id, &q->leaf);
                if (!v) return 0;
                q->leaf_no = (i64)v[0] >> 6;
            }
            q->id = (i64)v[0] + 1;
            r = mc_out(v);
        } else if (q->how == 3) {
            r = mc_out(ids_get(q->w, q->id));
            q->how = 0;
            if (!r) return 0;
        } else return 0;
        if (!q->check || matches(q->t, r, q->n, q->conds)) return r;
    }
}

static Row mc_find(Table *t, i64 n, const u64 *conds) {
    Query q;
    q_start(&q, t, n, conds);
    return q_next(&q);
}

static List *mc_list(Table *t) {
    TRoot *w = mc_root(t);
    List *l = list_new(w->n, 8, SCAN);
    u64 *out = l->data;
    i64 k = 0;
    RNode *leaf;
    i64 id = 0;
    while (!(id >> w->shift >> 6) && r_from(w->ids, w->shift, id, &leaf)) {
        for (i64 i = id & 63; i < 64; i++)
            if (leaf->p[i]) {
                Row v = leaf->p[i];
                id = (i64)v[0];
                out[k++] = (u64)mc_out(v);
            }
        id = (id | 63) + 1;
    }
    return l;
}

static List *mc_all(Table *t, i64 n, const u64 *conds) {
    if (n == 0) return mc_list(t);
    Query q;
    q_start(&q, t, n, conds);
    List *l = list_new(0, 8, SCAN);
    if (q.how == 1 && !q.check) { // all entries of the index with this hash, a node at a time
        BNode *root = q.w->idx[conds[0]];
        i64 len = b_rank(root, (BK){q.h + 1, 0}) - b_rank(root, (BK){q.h, 0}), k = 0;
        if (!len) return l;
        l = list_new(len, 8, SCAN);
        u64 *out = l->data;
        while (k < len) {
            BK key;
            if (!cur_next(&q.c, &key)) break;
            out[k++] = (u64)mc_out(q_get(&q, key.id));
            BNode *b = q.c.b[q.c.d];
            u32 x = q.c.i[q.c.d];
            for (; x < b->n && k < len; x++) out[k++] = (u64)mc_out(q_get(&q, b->k[x].id));
            q.c.i[q.c.d] = x;
        }
        return l;
    }
    for (Row r; (r = q_next(&q));) list_push(l, (u64)r);
    return l;
}

static i64 mc_count(Table *t, i64 n, const u64 *conds) {
    TRoot *w = mc_root(t);
    if (n == 0) return w->n;
    Query q;
    q_start(&q, t, n, conds);
    if (q.how == 1 && !q.check) {
        BNode *b = w->idx[conds[0]];
        return b_rank(b, (BK){q.h + 1, 0}) - b_rank(b, (BK){q.h, 0});
    }
    i64 c = 0;
    while (q_next(&q)) c++;
    return c;
}

static Row mc_next(Table *t, i64 *pos) { // pos: the id after the last one given
    static RNode *root, *leaf;
    static i64 base;
    TRoot *w = mc_root(t);
    i64 id = *pos;
    if (id && w->ids == root && (id & ~(i64)63) == base) {
        for (i64 i = id & 63; i < 64; i++)
            if (leaf->p[i]) return *pos = base + i + 1, mc_out(leaf->p[i]);
        id = base + 64;
    }
    if (id >> w->shift >> 6) return 0;
    Row v = r_from(w->ids, w->shift, id, &leaf);
    if (!v) return 0;
    v = mc_out(v);
    root = w->ids, base = (i64)v[0] & ~(i64)63;
    *pos = (i64)v[0] + 1;
    return v;
}

static Str *mc_conflict(Table *t, Row r) {
    for (i64 c = 0; c < t->d->ncols; c++) {
        if (!(t->d->cols[c].flags & COL_UNIQUE)) continue;
        u64 cond[2] = {(u64)c, r[c]};
        Query q;
        q_start(&q, t, 1, cond);
        for (Row o; (o = q_next(&q));)
            if (o != r) return rt_sprintf("this %s is already taken", spaced(t->d->cols[c].name));
    }
    i64 *set = t->d->sets;
    for (i64 k = 0; k < t->d->nsets; k++, set += 1 + set[0]) {
        u64 cond[32];
        for (i64 i = 1; i <= set[0] && i <= 16; i++) cond[2 * i - 2] = (u64)set[i], cond[2 * i - 1] = r[set[i]];
        Query q;
        q_start(&q, t, set[0], cond);
        for (Row o; (o = q_next(&q));) {
            if (o == r) continue;
            Buf b = {0};
            buf_c(&b, "this ");
            for (i64 j = 1; j <= set[0]; j++) {
                if (j > 1) buf_c(&b, " and ");
                buf_str(&b, spaced(t->d->cols[set[j]].name));
            }
            buf_c(&b, " are already taken together");
            return buf_done(&b);
        }
    }
    return 0;
}

// --- the start: from the tables that data_open has read ---

void mc_open(i64 workers, i64 huge) { // huge: 1 a wish for large pages, 2 and private memory, which only threads can share (Linux)
    i64 r = rt_os == 0 ? sys_linux(222, 0, (i64)MC_SIZE, 3, huge == 2 ? 0x4022 : 0x4021, -1, 0) : sys_darwin(197, 0, (i64)MC_SIZE, 3, 0x1001, -1, 0);
    if (huge && rt_os == 0 && r > 0) sys_linux(233, r, (i64)MC_SIZE, 14, 0, 0, 0);
    if (r < 0 && r > -4096) failc("cannot reserve the shared memory");
    M = (McCtl *)r;
    M->top = (sizeof(McCtl) + 65535) & ~(u64)65535;
    str_new((const u8 *)"a", 1); // the texts of one character are made at the first use too (str.c)
    static const Desc word = {K_STR, 0};
    rt_hash((Desc *)&word, (u64)S("seed")); // the seed of the hashes is made at the first use: before the workers part
    M->epoch = 1, M->ntables = program->ntables, M->nworkers = workers;
    M->jb[0] = mc_pages(MC_JB >> 16), M->jb[1] = mc_pages(MC_JB >> 16);
    M->rcap = 1 << 12, M->ring = mc_raw(M->rcap * sizeof(Ret));
    M->work = mc_alloc(M->ntables * sizeof(TRoot));
    M->want = mc_alloc(8 * M->ntables + 8);
    M->seq = journal_last(), M->txno = tx.no + 1;
    for (i64 i = 0; i < M->ntables; i++) {
        Table *t = all_tables[i];
        t->no = i;
        if (t->d->ncols > MC_COLS) failc("too many columns for the prototype");
    }
    mc_mode = 2, mc_locked = true, mc_t = M->work;
    for (i64 i = 0; i < M->ntables; i++) {
        Table *t = all_tables[i];
        TRoot *w = &M->work[i];
        for (i64 k = 0; k < t->n; k++) {
            Row r = mc_row_new(t);
            memcpy(r, t->rows[k], 8 * t->d->ncols);
            mc_own(t, r, 0);
            nfresh = 0;
            Row v = (Row)HEADER(r)[H_VER];
            VER(v)[V_NEW] = 0;
            for (i64 c = 0; c < t->d->ncols; c++) v[c] = copies(field_desc(t->d->row, c)) ? mc_keep(field_desc(t->d->row, c), r[c]) : r[c];
            ids_set(w, (i64)r[0], v), w->n++;
        }
        w->last = t->last;
        for (i64 c = 1; c < t->d->ncols; c++)
            if (t->d->cols[c].flags & COL_UNIQUE) mc_build(t, c);
        t->rows = 0, t->n = t->cap = 0;
        memset(t->index, 0, 8 * t->d->ncols);
    }
    M->cur = mc_seal(), M->durable = M->seq;
    mc_mode = 0, mc_locked = false;
    mc_on = true;
}

// The journal process: one batch, or false if there was nothing to do. sync writes and makes it last.
i64 mc_batch(i64 (*sync)(const u8 *p, i64 n)) {
    static Snap *old;
    if (!__atomic_load_n(&M->jn, SEQ) && !__atomic_load_n(&M->want_any, SEQ)) return 0;
    mc_lock();
    if (__atomic_exchange_n(&M->want_any, 0, SEQ)) {
        mc_mode = 2, mc_t = M->work;
        for (i64 i = 0; i < M->ntables; i++)
            for (u64 b = M->want[i]; b; b &= b - 1) mc_build(all_tables[i], __builtin_ctzll(b));
        mc_mode = 0;
    }
    mc_check("journal");
    if (old) mc_retire(old, 0), old = 0;
    mc_reclaim(4096);
    Snap *s = mc_seal();
    i64 n = M->jn;
    u8 *b = M->jb[M->jwhich];
    M->jwhich ^= 1;
    __atomic_store_n(&M->jn, 0, SEQ);
    mc_unlock();
    if (n && sync(b, n) < 0) return -1;
    old = M->cur;
    __atomic_store_n(&M->cur, s, SEQ);
    __atomic_store_n(&M->durable, s->seq, SEQ);
    for (i64 i = 0; i < M->nworkers; i++)
        if (__atomic_load_n(&M->w[i].waiting, SEQ) && __atomic_exchange_n(&M->w[i].waiting, 0, SEQ)) {
            u8 x = 1;
            sys_write(M->w[i].pipe[1], &x, 1);
        }
    return 1;
}

// --- for web.c ---

enum { MC_DURABLE, MC_PIPE_R, MC_PIPE_W, MC_JPIPE_R, MC_JPIPE_W, MC_WAITING, MC_JSLEEP, MC_WORK, MC_CONNS, MC_WRITES, MC_READS, MC_RERUNS, MC_LIVE, MC_TOP, MC_PID, MC_BOX_R, MC_BOX_W, MC_GIVEN, MC_TAKEN, MC_SIGNALS };

i64 mc_get(i64 what, i64 i) {
    switch (what) {
#if MC_BUG == 2 // for testing the tests: answers do not wait for the journal
    case MC_DURABLE: return (i64)1 << 60;
#else
    case MC_DURABLE: return __atomic_load_n(&M->durable, SEQ);
#endif
    case MC_PIPE_R: return M->w[i].pipe[0];
    case MC_PIPE_W: return M->w[i].pipe[1];
    case MC_JPIPE_R: return M->jpipe[0];
    case MC_WORK: return __atomic_load_n(&M->jn, SEQ) || __atomic_load_n(&M->want_any, SEQ);
    case MC_WRITES: return M->w[i].writes;
    case MC_READS: return M->w[i].reads;
    case MC_RERUNS: return M->w[i].reruns;
    case MC_PID: return M->w[i].pid;
    case MC_BOX_R: return M->w[i].box[0];
    case MC_BOX_W: return M->w[i].box[1];
    case MC_GIVEN: return M->w[i].given;
    case MC_TAKEN: return M->w[i].taken;
    case MC_SIGNALS: return M->w[i].signals;
    case MC_LIVE: return M->live;
    case MC_TOP: return M->top;
    }
    return 0;
}

void mc_set(i64 what, i64 i, i64 v) {
    switch (what) {
    case MC_PIPE_R: M->w[i].pipe[0] = v; break;
    case MC_PIPE_W: M->w[i].pipe[1] = v; break;
    case MC_JPIPE_R: M->jpipe[0] = v; break;
    case MC_JPIPE_W: M->jpipe[1] = v; break;
    case MC_WAITING: __atomic_store_n(&M->w[i].waiting, (u32)v, SEQ); break;
    case MC_JSLEEP: __atomic_store_n(&M->jsleep, (u32)v, SEQ); break;
    case MC_CONNS: __atomic_store_n(&M->w[i].conns, v, __ATOMIC_RELAXED); break;
    case MC_RERUNS: M->w[i].reruns = v; break;
    case MC_PID: M->w[i].pid = v; break;
    case MC_BOX_R: M->w[i].box[0] = v; break;
    case MC_BOX_W: M->w[i].box[1] = v; break;
    }
}

bool mc_shared(const void *p) { return mc_in(p); }

// --- mc-threads: which worker is stuck, and who takes its connections ---

static inline u64 mc_ticks(void) {
    u64 t;
    __asm__ volatile("mrs %0, cntvct_el0" : "=r"(t));
    return t;
}
static inline u64 mc_ticks_us(u64 us) {
    u64 f;
    __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(f));
    return f / 1000000 * us;
}
enum { STUCK_US = 3000 };

void mc_route_on(void) { // a route gets the processor
    __atomic_store_n(&M->w[mc_me].since, mc_ticks(), __ATOMIC_RELAXED);
    if (__atomic_load_n(&M->watch, __ATOMIC_RELAXED) && __atomic_exchange_n(&M->watch, 0, SEQ)) {
        u8 b = 1;
        sys_write(M->jpipe[1], &b, 1);
    }
}
void mc_route_off(void) { __atomic_store_n(&M->w[mc_me].since, 0, __ATOMIC_RELAXED); }

static bool mc_is_stuck(i64 i, u64 now) {
    u64 s = __atomic_load_n(&M->w[i].since, __ATOMIC_RELAXED);
    return s && now > s && now - s > mc_ticks_us(STUCK_US);
}

// The watcher (the journal process or thread), every 2 ms while routes run: which of the workers are stuck with connections
// that could go elsewhere? Returns whether any route runs.
bool mc_watch(i64 *stuck, i64 *n) {
    u64 now = mc_ticks();
    bool any = false;
    *n = 0;
    for (i64 i = 0; i < M->nworkers; i++) {
        if (!__atomic_load_n(&M->w[i].since, __ATOMIC_RELAXED)) continue;
        any = true;
        if (mc_is_stuck(i, now) && __atomic_load_n(&M->w[i].conns, __ATOMIC_RELAXED) > 1) stuck[(*n)++] = i, M->w[i].signals++;
    }
    return any;
}
void mc_watch_sleeps(bool on) { __atomic_store_n(&M->watch, on, SEQ); }

i64 mc_target(bool idle_only) { // the worker with the fewest connections that is not stuck; -1: none
    i64 best = -1, least = INT64_MAX;
    u64 now = mc_ticks();
    for (i64 i = 0; i < M->nworkers; i++) {
        if (i == mc_me || mc_is_stuck(i, now) || (idle_only && !__atomic_load_n(&M->w[i].idle, __ATOMIC_RELAXED))) continue;
        i64 c = __atomic_load_n(&M->w[i].conns, __ATOMIC_RELAXED);
        if (c < least) least = c, best = i;
    }
    return best;
}
void mc_conns_add(i64 i, i64 n) { __atomic_fetch_add(&M->w[i].conns, n, __ATOMIC_RELAXED); }
void mc_moved(i64 given, i64 taken) { M->w[mc_me].given += given, M->w[mc_me].taken += taken; }

// threads: the ring of worker i holds a connection as fd + 1
bool mc_ring_put(i64 i, i64 fd) {
    McWorker *w = &M->w[i];
    u64 t = __atomic_load_n(&w->qt, SEQ);
    do {
        if (t - __atomic_load_n(&w->qh, SEQ) >= 1024) return false;
    } while (!__atomic_compare_exchange_n(&w->qt, &t, t + 1, false, SEQ, SEQ));
    __atomic_store_n(&w->q[t & 1023], (u64)fd + 1, SEQ);
    return true;
}
i64 mc_ring_get(void) { // of this worker; processes: descriptors that another has received, so that they may be closed here. -1: nothing there (or not yet: a wake-up follows)
    McWorker *w = &M->w[mc_me];
    u64 h = w->qh, v = __atomic_load_n(&w->q[h & 1023], SEQ);
    if (!v) return -1;
    __atomic_store_n(&w->q[h & 1023], 0, SEQ);
    __atomic_store_n(&w->qh, h + 1, SEQ);
    return (i64)v - 1;
}

// A worker (one: false: all of them, threads of one process) has died. True: it did not hold the lock, so what the others see is whole,
// and its place is free again; what it had taken from the shared memory and not yet used is lost until the next start.
bool mc_worker_died(i64 i, bool all) {
    u32 o = __atomic_load_n(&M->owner, SEQ);
    if (all ? o != 0 : o == (u32)i + 1) return false;
    if (all && M->lock) M->lock = 0; // between the lock and its owner's name nothing has been changed
    for (i64 k = all ? 0 : i; k < (all ? M->nworkers : i + 1); k++) {
        McWorker *w = &M->w[k];
        w->gen++, w->waiting = 0, w->idle = 0, w->conns = 0, w->since = 0, w->qh = w->qt = 0;
        memset(w->q, 0, sizeof w->q);
        __atomic_store_n(&w->reading, 0, SEQ);
    }
    return true;
}
i64 mc_gen(i64 i) { return (i64)M->w[i].gen; }

void mc_idle(bool on) { __atomic_store_n(&M->w[mc_me].idle, (u32)on, __ATOMIC_RELAXED); }

i64 mc_conn_room(i64 mine) { // not if a worker that has nothing to do has fewer
    for (i64 i = 0; i < M->nworkers; i++)
        if (__atomic_load_n(&M->w[i].idle, __ATOMIC_RELAXED) && __atomic_load_n(&M->w[i].conns, __ATOMIC_RELAXED) < mine) return 0;
    return 1;
}
