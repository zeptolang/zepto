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
    u64 since; // 0: every node is changed in place. Otherwise the same as now: only those that were made at this time
    u64 now;   // the time of new nodes
    i64 shift; // from the address at which its nodes are read to the one at which they are written
    void *(*take)(struct Space *s, u64 size);       // where to write a new node: never 0 after ready() has said yes
    void (*drop)(struct Space *s, const void *node); // the newest version has no such node any more. Its first word is its time
    bool (*ready)(struct Space *s, i64 nodes);       // whether so many nodes of up to TREE_MOST bytes can be taken; false: no memory
} Space;

// One change of a tree never takes more nodes, nor larger ones: ask ready() before each. A row needs at most 20 (new nodes
// above the tree and a path down, for 11 levels of 6 bits), a hash 21, and a list 14 + 2 for each level above its leaves, of which
// LIST_TALL has 13. That more are dropped than taken is possible, up to about 65: a drop() that needs memory must know it.
enum { TREE_NODES = 40, TREE_MOST = 1088 };

// --- rows by id: 64 children for each node, no deeper than the ids need. A row alone among its 64 ids costs a node of 528 bytes ---

typedef struct ById {
    const void *top;
    u64 prefix; // what all ids in the tree begin with
    i64 shift;  // of the bits that choose a child of top
} ById;

const void *byid_get(const ById *x, i64 id); // or 0
void byid_set(Space *s, ById *x, i64 id, const void *row); // 0 takes it out: its place stays until byid_trim
void byid_room(Space *s, ById *x, i64 id); // after this byid_set needs no node, if since is 0
void byid_all(const ById *x, const void **out); // all rows, in the order of ids
bool byid_place(const ById *x, i64 id);    // whether there is such a place
// Takes the place of an id away that has no row, with those of its neighbours if all 64 are empty. Afterwards byid_set takes nodes.
void byid_trim(Space *s, ById *x, i64 id);
// Drops all nodes made at this time or later (0: all), and calls row, which may be 0, for each row below them, also for older ones.
// The root stays as it is: who goes on with the tree forgets it.
void byid_free(Space *s, const ById *x, u64 since, void (*row)(void *arg, const void *row), void *arg);

#define BYID_TALL 11
typedef struct ByIdScan {
    const void *node[BYID_TALL];
    u32 at[BYID_TALL];
    i32 d, leaf;
} ByIdScan;
void byid_scan(ByIdScan *c, const ById *x, i64 from); // the rows from this id on, in the order of ids
const void *byid_next(ByIdScan *c);                  // or 0

// --- ids by the hash of a value: a trie over the bits of the hash. A hash with several ids has a list of them, a B+tree ---

typedef const void *ByVal; // 0: empty

typedef struct Found { // the ids with one hash
    i64 n, first;     // the lowest
    const void *list; // 0 if there is at most one
} Found;
Found byval_find(ByVal x, u64 h);

enum { WAS_THERE, ALONE, WITH_OTHERS };
int byval_add(Space *s, ByVal *x, u64 h, i64 id, i64 *other); // *other: one that is there already WITH_OTHERS
bool byval_cut(Space *s, ByVal *x, u64 h, i64 id); // false: it was not there. Needs no node if since is 0
bool byval_single(ByVal x); // no hash has two ids
void byval_free(Space *s, ByVal x, u64 since);

#define LIST_RUN 62
#define LIST_TALL 14
typedef struct ListScan {
    const void *node[LIST_TALL];
    u32 at[LIST_TALL];
    i32 d;
} ListScan;
void list_scan(ListScan *c, const void *list);
// The rows of the next ids, in the order of ids; all are in rows. How many, 0 at the end; out has room for LIST_RUN.
u32 list_rows(ListScan *c, const ById *rows, const void **out);

// What is wrong with a tree, or 0; for tests.
const char *byid_check(const ById *x, i64 *rows, i64 *nodes);
const char *byval_check(ByVal x, i64 *ids, i64 *nodes);
#endif
