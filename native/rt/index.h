// Where the rows of a table are found: by id, and by the value of a column. All of it lies in the memory of the tables
// (store.h). Nothing here is ever rebuilt or moved as a whole while the table changes: every change touches a few KB, so
// it takes as long in a table of millions of rows as in a small one.
#ifndef ZEPTO_INDEX_H
#define ZEPTO_INDEX_H
#include "desc.h"
#include "rt.h"
#include "table.h"

// What the transaction that goes on knows about a row it has touched (table.c). A row has one word in front of its
// columns: this, or 0.
typedef struct Rec {
    struct Rec *next; // in the order in which they were first touched
    struct Table *t;
    Row r;
    i64 id;
    u64 *filed; // the values under which the indexes have the row: r, or was
    i64 open;     // how many changes of it go on: between table_before and table_after, one inside another
    bool saved;   // old holds the values before the transaction
    bool added, deleted;
    bool loose;   // deleted while it was open: r may point to the heap, was holds the values that belong to it
    bool doomed, fresh; // while table_delete collects what goes; fresh: it is not in the transaction yet
    struct Rec *also;
    u64 *was, *old; // the values before the change that goes on; before the first change of the transaction
    u64 *spare;
    u64 *gave; // while it is open: the values that the program got to change, of which was has clones; or 0
} Rec;

#define ROW_HEAD 1
#define REC(r) (((Rec **)(r))[-1])
static inline u64 filed(Row r, i64 col) { return REC(r) ? REC(r)->filed[col] : r[col]; }

// --- by id ---
// A tree of three levels: ranges of 32,768 ids, sorted; in each a list of 512 leaves; in each leaf the rows of 64 ids.

typedef struct Span {
    i64 at; // the ids at * 32768 ...
    Row **leaves;
} Span;

typedef struct Ids {
    Span *spans;
    i64 n, cap;
} Ids;

Row ids_get(Ids *x, i64 id);          // or 0
bool ids_room(Ids *x, i64 id);        // so that ids_set needs no memory; false if there is none
bool ids_place(Ids *x, i64 id);       // whether there is room already
void ids_set(Ids *x, i64 id, Row r);  // r is 0 to take it out: the place stays, for undoing, until ids_trim
void ids_trim(Ids *x, i64 id);
Row ids_after(Ids *x, i64 id, bool first); // the row with the next higher id, or with the lowest
void ids_free(Ids *x);

// --- by value ---

typedef struct Slot {
    u64 h;
    u64 rows; // see Rows; 0: empty
} Slot;

typedef struct Seg { // the values whose hashes end with the same bits
    u32 n, size, bits, pad;
    Slot s[];
} Seg;

typedef struct Index { // extendible hashing: a segment that is full is split in two
    Desc *d;
    i64 col;
    i64 bits; // dir has 2^bits entries
    Seg **dir;
    i64 n; // values
} Index;

// The rows with one value, in the order of ids.
typedef struct Rows {
    i64 n;
    u64 ref; // a row; or, with a tag in the lowest bits, a Few or a Many of index.c
} Rows;

typedef struct Walk {
    Rows rows;
    i64 part, at;
} Walk;

Index *index_new(Desc *d, i64 col); // or 0
void index_free(Index *x);
bool index_add(Index *x, u64 v, Row r); // false, and nothing has changed, if there is no memory
void index_cut(Index *x, u64 v, Row r); // needs no memory
Rows index_rows(Index *x, u64 v);
bool reflexive(Desc *d, u64 v);         // v == v; what holds a NaN is not
u64 hash_of(Desc *d, u64 v);

Row walk_next(Walk *w); // from {rows, 0, 0}; or 0
void rows_copy(Rows rows, u64 *out);
#endif
