// What gc.c and store.c share: arenas of 256 pages of 16 KB. The collector owns those of the heap (gc.c), the tables
// those of their rows and indexes (store.c); both begin with the same table of pages, so that the collector finds out
// with one look at a word what it points to.
#ifndef ZEPTO_GC_H
#define ZEPTO_GC_H
#include "rt.h"

#define PAGE 16384ull
#define PAGE_SHIFT 14
#define ARENA_PAGES 256
#define ARENA_BYTES (ARENA_PAGES * PAGE)
#define MAX_ARENAS 8192

enum { P_FREE, P_SMALL, P_LARGE, P_CONT, P_HEAD };

typedef struct Arena {
    u8 *base;
    u64 npages;
    struct Arena *prev; // previous arena in the order of addresses during mark phase
    u64 dirty[ARENA_PAGES / 64]; // pages freed by sweep that must be zeroed before reuse
    u64 given[ARENA_PAGES / 64]; // free pages whose memory went back to the system
    u16 free_pages;
    u16 first_free;
    u8 used;
    u8 store; // it belongs to store.c
    // Packed page descriptor for O(1) mark dispatch:
    //   0: P_FREE / P_HEAD, 1: P_CONT, 2: P_LARGE(SCAN), 3: P_LARGE(ATOMIC),
    //   8..27: P_SMALL power-of-2 size (sh = info >> 1 in 4..13, atomic = info & 1),
    //   32..67: P_SMALL non-power-of-2 size (idx = (info - 32) >> 1 in 0..17, atomic = info & 1),
    //   P_WAITS: a page of store.c in which blocks wait until nothing points to them. (Its other pages have 0: the
    //   collector does not look at rows that are in a table.)
    __attribute__((aligned(128))) u8 pinfo[ARENA_PAGES];
    u8 state[ARENA_PAGES];
    u8 cls[ARENA_PAGES];
    u8 atomic[ARENA_PAGES];
    u16 back[ARENA_PAGES];  // P_CONT: pages back to the first page of the block
    u64 lsize[ARENA_PAGES]; // P_LARGE: bytes
    __attribute__((aligned(128))) u64 mark[ARENA_PAGES][16];
} Arena;

#define P_WAITS 254

// store.c for the collector.
extern Arena *store_arenas[MAX_ARENAS]; // sorted by address
extern i64 store_narenas;
bool store_mark(Arena *a, u64 off, u64 **from, u64 **to); // a word points there: true if a block that waits is seen for the first time
u64 store_grown(void); // of what waits, so much was still in use at a collection for the first time, since this was asked last
void store_release(void);                                 // gives the memory of all free pages back to the system
extern void (*rt_shrink)(void);                           // or 0: the same for the shared memory (view.c), in the process that changes it
void store_sweep(void);                                   // after marking: frees the blocks that wait and were not seen
void store_stats(void);
u64 store_held(void); // what the tables have from the system
u64 store_used(void);  // what of it is in blocks, without the shared memory
u64 store_holes(void); // so much of it is in no block
extern u64 store_took; // all that they ever took from the system
extern u64 store_shared, store_shared_free; // the memory that workers share (view.c), which counts in all of these: what it has from the system, and what of that is in no block
void rt_gc_try(void);  // near the limit: a collection, unless the last ones took too long
void rt_make_room(void); // the same, and what is free goes back to the system

// gc.c for store.c and table.c.
extern i64 rt_arena_changes;    // counts arenas that come and go
void rt_gc_owe(u64 bytes);      // so much waits for the next collection
void rt_gc(void);               // a collection now
void rt_gc_poll(void);          // a collection if one is due: for code that frees but does not allocate
extern void (*rt_gc_more)(void); // more roots: calls rt_gc_scan
extern void (*rt_gc_dead)(void); // in a collection, when everything that is alive has been found: store_dying
void rt_gc_scan(void *from, void *to);
#endif
