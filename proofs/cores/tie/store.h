// What the driver (sched.c) asks of a store for several processes. mc.c gives it for the prototype; the product branch
// needs a file like that of its own, and nothing else here has to change.
#ifndef STORE_H
#define STORE_H
#include "table.h"

// Why a process stops and gives control back to the scheduler.
enum {
    S_READY = 1, // it has started; J: the data is read
    S_LOCK,      // next it takes the lock: the scheduler lets it go on only while nobody has it
    S_FINE,      // before one of the loads and stores of the protocol that take no lock
    S_MORE,      // a route, between two operations
    S_SNAP,      // a route has its snapshot
    S_AGAIN,     // it has to start again under the lock
    S_END,       // a section is over: committed, lock or snapshot given back
    S_SEALED,    // J: the snapshot is sealed, its lines wait to be written
    S_WRITTEN,   // J: all are written, no fsync yet
    S_SHOW,      // J: next it shows one of the two: snapshot (M->cur) or number (M->durable)
    S_DONE,      // J: the batch is over, or there was nothing to do
};
void stop(i64 why); // sched.c: tells the scheduler and sleeps until it is this process's turn

typedef struct Seen {
    i64 seq0, snap, cur, dur, last; // counts of changes since the start
    i64 top[2];                     // the highest ids
    u64 block, epoch, says;         // where the snapshot for readers lies, its epoch, and the epoch that this worker announces
} Seen;

void store_open(i64 workers);           // after data_open: puts the tables into the shared memory
void store_worker(i64 i);               // this process is worker i from here on (-1: the journal process)
void store_begin(bool snapshot, bool trying); // trying: a route that may change something runs on a snapshot first
bool store_again(void);                 // did the route stop because it has to start again? (asked once)
void store_clock(void);                 // before the clock is read
void store_effect(void);                // before what cannot be done twice
void store_end(void);                   // gives back the lock or the snapshot (after tx_commit)
bool store_batch(i64 (*sync)(const u8 *p, i64 n)); // the journal process: one round
i64 store_write(const u8 *p, i64 n);    // writes and makes last; stops with S_WRITTEN between the two
void store_seen(Seen *s);
u64 store_word(u64 at);                 // what stands at this place of the shared memory now
bool store_locked(void);
extern bool store_fine;                 // stop also with S_FINE
#endif
