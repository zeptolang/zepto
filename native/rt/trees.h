// Two trees that keep their old versions: rows by id, and ids by the hash of a value.
//
// Who changes a tree gets a new root; the old one still shows everything as it was, for as long as somebody needs it. Only
// the nodes on the way to the change are copied. A node that nobody else can see yet is changed in place: Space says which
// those are, where new nodes come from, and what happens to a node that the newest version no longer has. So the same code
// serves a table with one worker (every node is changed in place), the private view of a run that changes something, and
// the commit that makes the next version for all workers.
//
// Nodes are read through pointers to const. The only way to a node that may be written is own() and fresh() in trees.c,
// because the workers see the shared memory twice: at one address to read, at another one to write.
#ifndef ZEPTO_TREES_H
#define ZEPTO_TREES_H
#include "rt.h"

typedef struct Space {
    u64 since; // nodes made at this time or later belong to this space and are changed in place; 0: all
    u64 now;   // the time of new nodes
    i64 shift; // from the address at which its nodes are read to the one at which they are written
    void *(*take)(struct Space *s, u64 size);       // where to write a new node: never 0 after ready() has said yes
    void (*drop)(struct Space *s, const void *node); // the newest version has no such node any more. Its first word is its time
    bool (*ready)(struct Space *s, i64 nodes);       // whether so many nodes can be taken; false: no memory
} Space;

enum { TREE_NODES = 40 }; // more than one change of a tree ever takes: ask ready() before each

// --- rows by id: 64 children for each node, no deeper than the ids need ---

typedef struct ById {
    const void *top;
    u64 prefix; // what all ids in the tree begin with
    i64 shift;  // of the bits that choose a child of top
} ById;

const void *byid_get(const ById *x, i64 id); // or 0
void byid_set(Space *s, ById *x, i64 id, const void *row); // 0 takes it out: its place stays until byid_trim
void byid_room(Space *s, ById *x, i64 id); // after this byid_set needs no node, if the space changes all nodes in place
// The leaf with this id, which is in the tree: its row is leaf[id % BYID_FAN], and those of the ids next to it are there too.
const void *const *byid_leaf(const ById *x, i64 id);
void byid_all(const ById *x, const void **out); // all rows, in the order of ids
bool byid_place(const ById *x, i64 id);    // whether there is such a place
void byid_trim(Space *s, ById *x, i64 id);
void byid_free(Space *s, ById *x, void (*row)(void *arg, const void *row), void *arg); // drops all nodes; row may be 0

#define BYID_FAN 64
#define BYID_TALL 11
typedef struct ByIdScan {
    const void *node[BYID_TALL];
    u32 at[BYID_TALL];
    i32 d, leaf;
} ByIdScan;
void byid_scan(ByIdScan *c, const ById *x, i64 from); // the rows from this id on, in the order of ids
const void *byid_next(ByIdScan *c);                  // or 0

// --- ids by the hash of a value: a B+tree of pairs, with the number of pairs below every child ---

typedef struct Pair {
    u64 h;
    i64 id;
} Pair;

typedef const void *ByVal; // the root; 0: empty

// False: it was there. *mates: other pairs with this hash may be there (it is only wrong in this direction).
bool byval_add(Space *s, ByVal *x, Pair k, bool *mates);
bool byval_cut(Space *s, ByVal *x, Pair k); // false: it was not. Needs no node if the space changes all nodes in place
i64 byval_count(ByVal x, u64 h, i64 *first); // the pairs with this hash, and the lowest id among them; first may be 0
i64 byval_all(ByVal x);
void byval_free(Space *s, ByVal *x);

#define BYVAL_TALL 16
typedef struct ByValScan {
    const void *node[BYVAL_TALL];
    u32 at[BYVAL_TALL];
    i32 d;
} ByValScan;
void byval_scan(ByValScan *c, ByVal x, Pair from);
bool byval_next(ByValScan *c, Pair *k);
// The pairs with this hash that are next and lie side by side: how many, 0 at the end.
u32 byval_run(ByValScan *c, u64 h, const Pair **k);

// What is wrong with a tree, or 0; for tests.
const char *byid_check(const ById *x, i64 *rows, i64 *nodes);
const char *byval_check(ByVal x, i64 *pairs, i64 *nodes);
#endif
