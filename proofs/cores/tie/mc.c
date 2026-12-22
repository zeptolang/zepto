// The store of the prototype (branch mc-proto: table.c with mc_store.h) for sched.c, unchanged but for this: before the loads
// and stores of the protocol that take no lock, and before the lock is taken, the process stops and the scheduler decides
// who goes on. A store stops twice: before its value is computed and before it is stored.
#include "store.h"
static void at(const void *p, i64 store);
#define __atomic_load_n(p, m) (at((const void *)(p), 0), __atomic_load_n(p, m))
#define __atomic_store_n(p, v, m) __extension__({ \
        __typeof__(*(p)) v_; \
        at((const void *)(p), 1), v_ = (v), at((const void *)(p), 2); \
        __atomic_store_n(p, v_, m); })
#define mc_nap mc_nap_ // journal.c calls it instead of an fsync (ZEPTO_SYNC_US)
#include "table.c"
#undef mc_nap
#undef __atomic_load_n
#undef __atomic_store_n

i64 mc_append(const u8 *p, i64 n);
bool store_fine;
static bool open_;
static i64 seq0;

static bool reading(const void *p) { u64 at = (u64)p - (u64)M->w; return at < sizeof M->w && at % sizeof(McWorker) == 0; } // its first field
static void at(const void *p, i64 store) {
    if (!open_) return;
    if (p == &M->lock) stop(S_LOCK); // only mc_lock looks at it
    else if (mc_me < 0 && store == 2 && (p == &M->cur || p == &M->durable)) stop(S_SHOW);
    else if (store_fine && p != &M->durable && ((u64)p - (u64)&M->cur < 128 || p == &M->jn || reading(p))) stop(S_FINE); // store_seen loads durable
}

void mc_nap(i64 us) { stop(S_WRITTEN); }
void store_open(i64 workers) { mc_open(workers), seq0 = M->seq, open_ = true; }
void store_worker(i64 i) { mc_me = i; }
void store_begin(bool snapshot, bool trying) { mc_begin(snapshot ? 1 : 2), mc_trying = snapshot && trying; }
bool store_again(void) { bool r = mc_restarting; return mc_restarting = false, r; }
void store_clock(void) { mc_clock_read(); }
void store_effect(void) { mc_effect(); }
void store_end(void) { mc_trying = false, mc_end(); }
bool store_locked(void) { return mc_locked; }
bool store_batch(i64 (*sync)(const u8 *p, i64 n)) { return mc_batch(sync) > 0; }
i64 store_write(const u8 *p, i64 n) { return mc_append(p, n); }

void store_seen(Seen *s) { // -1: numbers that belong together do not agree (while the lock is held they may)
    Snap *c = M->cur;
    *s = (Seen){seq0, mc_snap ? mc_snap->ticket : -1, c->seq - seq0 == c->ticket ? c->ticket : -1, mc_get(MC_DURABLE, 0) - seq0,
                M->lock || M->seq - seq0 == M->ticket ? M->ticket : -1, {M->work[0].last, M->work[1].last},
                (u64)c - (u64)M, c->epoch, mc_me < 0 ? 0 : M->w[mc_me].reading};
}
u64 store_word(u64 at) { return *(u64 *)((u8 *)M + at); }
