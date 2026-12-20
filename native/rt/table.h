// Tables of natively compiled programs: the border between the code of a program and the runtime.
//
// The compiler writes what a program declares as data (ProgramDecl); the code of the program calls the functions
// below. They behave like runtime/table.go and runtime/schema.go, down to the messages, and the data file is the
// same, byte for byte, in both directions.
//
// Who keeps rows, and how, is not said here. Everything a program can ask for is one of: the row with an id, the rows
// with a value in a column, all rows in the order of their ids, and "this row has changed". A later engine that reads
// rows from the disk replaces table.c and nothing else.
#ifndef ZEPTO_TABLE_H
#define ZEPTO_TABLE_H
#include "desc.h"
#include "rt.h"

// A row is an ordinary struct of the program: a block of words, one per column in the order of the declaration;
// word 0 is the id. A row that table_add, table_get, ... gave is the row itself, not a copy: the same row is always the
// same pointer while it exists, so == is a comparison of pointers.
typedef u64 *Row;

// --- what the compiler writes ---

enum {
    COL_DEFAULT = 1, // it has a default, so a stored row without it can be filled
    COL_UNIQUE = 2,
    COL_INDEX = 4,   // find, all and count may ask for it (indexable in web.go); the others are never searched
    COL_CASCADE = 8, // with ref: the row is deleted together with the one it refers to
};

typedef struct ColumnDecl {
    Str *name;
    Str *type; // as the data file records it: schemaType of schema.go
    Str *was;  // the name it had in stored data, or 0
    Str *at;   // file:line
    i64 flags;
    struct TableDecl *ref;  // poll_id: Poll.id, or 0
    Str *(*check)(u64 word); // the first rule that a value breaks, without the name of the column ("must be at least 0"), or 0; 0 if it has no rule
} ColumnDecl;

typedef struct TableDecl {
    struct Table *table; // 0 in the file; the runtime keeps its state here, so this data must be writable
    Str *name;
    Str *was;  // or 0
    Str *at;
    Desc *row; // K_STRUCT of all columns, id first, with the functions for defaults (also in programs without parse_json)
    i64 ncols; // with id
    ColumnDecl *cols;
    i64 nsets;  // unique(a, b): numbers of columns, each set as its length and then the numbers
    i64 *sets;
} TableDecl;

typedef struct MigrateDecl {
    Str *name;
    TableDecl *table; // of (row: T), or 0 if it runs one time with all tables
    Desc *old;        // the struct of (row: T, old: Old), or 0
    ColumnDecl *oldcols; // its fields: name, type, at and COL_DEFAULT are used
    i64 noldcols;
    Str *hash, *at;
    i64 nsets, nnames, nchanges; // schemaMigrate.sets, names and changes of runtime/schema.go, as they stand there
    Str **sets, **names, **changes;
    void (*run)(Row row, u64 old); // both 0 if it runs one time; old is a value of the struct, not JSON
} MigrateDecl;

typedef struct DropDecl {
    Str *table, *col, *at; // col is 0 for a whole table
} DropDecl;

typedef struct TypeDecl { // declared.types: "struct{city: str, zip: str =}"
    Str *name, *text;
} TypeDecl;

typedef struct ProgramDecl {
    i64 ntables, nmigrates, ndrops, ntypes;
    TableDecl **tables;     // in the order of the declarations
    MigrateDecl **migrates; // in the order of the source
    DropDecl *drops;
    TypeDecl *types;
    i64 serves; // the program calls serve(): tables may not be used before it
} ProgramDecl;

// Before the first use of a table, at the start of the program.
void tables_init(ProgramDecl *p);

// --- what the code of a program calls ---

// T.add(...): fresh is a new struct with any id; its lists, maps, ... are copied. Returns the row with its id.
Row table_add(TableDecl *t, Row fresh);

// row.delete(), with the rows that refer to it and say cascade.
void table_delete(TableDecl *t, Row r);

// Every change of a row stands between the two: row.n = v, row.tags.append(x), row.by[k] += 1, body.apply(row).
// The new value is computed before table_before; a value that is stored into a row is a copy (value_copy), as today in
// the Go build. table_after checks rules, references and unique, and puts the row back if one of them fails.
void table_before(TableDecl *t, Row r);
void table_after(TableDecl *t, Row r);

Row table_get(TableDecl *t, i64 id); // or 0: an optional row is the row or 0

// find, all, count: conds is a block of n pairs {number of the column, value as a word}. n may be 0.
Row table_find(TableDecl *t, i64 n, const u64 *conds);
List *table_all(TableDecl *t, i64 n, const u64 *conds); // a new list, in the order of ids
i64 table_count(TableDecl *t, i64 n, const u64 *conds); // len(T) with n == 0

// The table as a list: [r for r in T], T[-20:], sorted(T, ...). A new list of the rows themselves.
List *table_list(TableDecl *t);

// for r in T { ... } without that list: r = table_next(t, &pos), from pos 0 until it gives 0. It goes over the rows
// that are there when it begins; rows added meanwhile are not visited. Only for loops whose body surely does not change
// this table (when in doubt, table_list).
Row table_next(TableDecl *t, i64 *pos);

// A copy of a value with everything in it that could be changed (lists, maps, sets, structs), for what is read out of a
// row or stored into one. Never in the arena of a request when the value goes into a row: table.c sees to that itself
// for table_add and table_before.
u64 value_copy(Desc *d, u64 v);

// --- what the server calls ---

// serve(data=...): locks the folder, reads tables.jsonl, changes it to fit the program, runs migrates, and keeps the
// file open. Prints why and ends the program if it must refuse.
void data_open(Str *dir);

// Around every run of a route and of an `every` block, and after main of a program without serve has changed tables.
// tx_commit writes all changes as one line of the file and returns its number, or the number of the last line if nothing
// changed. If the line cannot be written it undoes everything and fails. tx_undo undoes everything since the last one.
i64 tx_commit(void);
void tx_undo(void);
bool tx_changed(void);

// The server sends no answer before the changes that it could know of are on the disk: it takes the number that
// tx_commit returned, calls data_sync once per turn of its loop if any answer waits, and then sends those whose number is
// at most the returned one. -1: the disk failed, and the waiting answers become 500.
i64 data_sync(void);
void data_close(void); // at the end of serve: what is written is on the disk

// For `zepto test`: all tables empty, ids from 1.
void tables_reset(void);
#endif
