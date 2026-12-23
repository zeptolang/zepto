// The memory of the tables: what a row, its values and the indexes lie in. It is not in the heap of the collector, so a
// table costs a collection nothing, whatever its size, and what a table no longer needs is freed by name.
//
// Three rules hold it together:
//   1. A value in a row is one block with everything in it (store_pack): a text and its bytes, a list and its elements and
//      what they hold. It has one owner, points to nothing outside itself except data of the program that is never freed,
//      and does not change while a row owns it.
//   2. The program gets the row itself and the values in it, not copies. So what it may have seen is not freed but
//      retired: the block waits, and the first collection that finds no pointer to it, anywhere, frees it. While it waits
//      the collector reads it like any block of the heap, so it may then be changed and point to the heap.
//   3. What only the runtime has seen (indexes, copies for undoing) is freed at once.
#ifndef ZEPTO_STORE_H
#define ZEPTO_STORE_H
#include "desc.h"
#include "rt.h"

void *store_alloc(u64 size); // not zeroed; 0 if the system has no memory left
void *store_alloc_now(u64 size); // the same without a collection
u64 store_size(u64 size);    // what a block of this size really has room for
u64 store_room(void *p);     // the same for a block that is there
void store_free(void *p);
void store_retire(void *p);
void store_keep(void *p);  // a retired block belongs to somebody again
bool store_dying(void *p); // while a collection goes on, in rt_gc_dead: a retired block that will be freed at its end

typedef struct MapHead { // the struct in map.c
    i64 count;
    u32 n, cap;
    u64 *es;
    u32 *idx;
    u64 *dead;
    Desc *kd;
    u32 isize;
    u8 how, pair, kkind, vkind;
    u64 used;
} MapHead;
_Static_assert(__builtin_offsetof(MapHead, n) == 8 && __builtin_offsetof(MapHead, es) == 16 && __builtin_offsetof(MapHead, idx) == 24 && __builtin_offsetof(MapHead, dead) == 32 && __builtin_offsetof(MapHead, kd) == 40
               && __builtin_offsetof(MapHead, isize) == 48 && __builtin_offsetof(MapHead, how) == 52 && __builtin_offsetof(MapHead, used) == 56 && sizeof(MapHead) == 64, "map.c");

// --- values (pack.c) ---

// A copy of v as one block, or v itself if it needs none (an int, none, "", an enum without values). False if there is no
// memory left. It allocates nothing in the heap.
bool store_pack(Desc *d, u64 v, u64 *out);
// The same for a value v that store_pack or store_clone gave and nobody has changed since: its bytes, with the pointers in
// them moved. Much faster for long lists of texts.
bool store_clone(Desc *d, u64 v, u64 *out);
// Whether v is still what it was when store_clone made `clone` of it. A text does not change, so none is read. When in doubt
// (there is no memory to look) the answer is no.
bool store_same(Desc *d, u64 v, u64 clone);
// A row as one block: `head` words, the columns, what they hold. A value above ROW_FAR bytes gets a block of its own, behind a word that
// belongs to who gives the block: who goes through a table passes by long texts, and a change of the row can keep them. For those that it
// keeps `kept` says where they are, else 0. take gives the place to write a block, shift is the way from there to the address at which
// it will be read. Adds the bytes of all new blocks to size; without take that is all. False if there is no memory: what take has
// given by then is up to the caller.
enum { ROW_FAR = 256 };
bool store_pack_row(Desc *row, const u64 *r, i64 head, const u64 *(*kept)(i64 c), void *(*take)(u64 size), i64 shift, u64 *size, u64 **out);
// The block of a value that store_pack gave, or 0 if it has none.
void *store_block(Desc *d, u64 v);
#endif
