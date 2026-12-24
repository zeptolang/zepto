// Tables of natively compiled programs: the border between the code of a program and the runtime.
//
// The compiler writes what a program declares as data (ProgramDecl); the code of the program calls the functions
// below. They behave as in version 0.2.7 and before, down to the messages, and the data file is the
// same, byte for byte, in both directions.
//
// Who keeps rows, and how, is not said here. Everything a program can ask for is one of: the row with an id, the rows
// with a value in a column, all rows in the order of their ids, and "this row has changed". A later engine that reads
// rows from the disk replaces table.c and nothing else.
//
// Code of the program that runs inside these functions (defaults, checks, migrates) may fail or overflow the stack.
// table.c calls it only within a try frame of its own: it first puts the row and the tables back as they were, and
// then passes the failure on, with its status. Nothing is ever unwound through a change that is half done. In data_open
// a failure is printed as the Go build prints it, and the program ends.
//
// What lives longer than a request (rows, indexes, the buffer of the journal) is allocated with rt_arena_on switched
// off, here and not by the caller: every function below may be called with it on or off. Globals are not put back when a
// route fails; tables are, also when the failure is one of memory: every change notes its undo before it begins.
#ifndef ZEPTO_TABLE_H
#define ZEPTO_TABLE_H
#include "desc.h"
#include "rt.h"

// A row is an ordinary struct of the program: a block of words, one per column in the order of the declaration;
// word 0 is the id. A row that table_add, table_get, ... gave is the row itself, not a copy: the same row is always the
// same pointer while it exists, so == is a comparison of pointers.
typedef u64 *Row;
// A row may be kept in a global after it was deleted: changing or deleting it then fails with "this row of T was deleted".

// --- what the compiler writes ---

enum {
    COL_DEFAULT = 1, // it has a default, so a stored row without it can be filled
    COL_UNIQUE = 2,
    COL_INDEX = 4,   // find, all and count may ask for it (indexable in compiler/front/web.zepto); the others are never searched
    COL_CASCADE = 8, // with ref: the row is deleted together with the one it refers to
    COL_DOUBLES = 16, // with COL_UNIQUE, set by the runtime: the file holds equal values from the time when nothing compared them (table_doubles)
};

typedef struct ColumnDecl {
    Str *name;
    Str *type; // as the data file records it: schema_type in compiler/ir/tables.zepto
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
    Desc *row; // K_STRUCT of all columns, id first, with the functions for defaults (also in programs without parse_json):
               // they fill stored rows that lack a column, in data_open, after the globals have their first values
    i64 ncols; // with id
    ColumnDecl *cols;
    i64 nsets;  // unique(a, b): numbers of columns, each set as its length and then the numbers
    i64 *sets;
    i64 nmoves; // so many words follow the columns of a row; only the code of the program uses them (note_move in compiler/ir/tables.zepto)
} TableDecl;

typedef struct MigrateDecl {
    Str *name;
    TableDecl *table; // of (row: T), or 0 if it runs one time with all tables
    Desc *old;        // the struct of (row: T, old: Old) with its defaults and checks, as for parse_json; or 0
    ColumnDecl *oldcols; // its fields: name, type, at and COL_DEFAULT are used
    i64 noldcols;
    Str *hash, *at;
    i64 nsets, nnames, nchanges; // "title" or "Task.title"; "Task"; "Task.title", "Task.*" or "+Task" (tables.zepto)
    Str **sets, **names, **changes; // sets: assigned on every way through it; "?title": only on some (fills.zepto)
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

// Before the first use of a table, at the start of a program that has tables.
void tables_init(ProgramDecl *p);
void tables_start(void); // for the server and call(): the same for a program that has none

// --- what the code of a program calls ---

// T.add(...): fresh is a new struct with any id; its lists, maps, ... are copied. Returns the row with its id.
Row table_add(TableDecl *t, Row fresh);

// row.delete(), with the rows that refer to it and say cascade.
void table_delete(TableDecl *t, Row r);

// Every change of a row stands between the two: row.n = v, row.tags.append(x), row.by[k] += 1, body.apply(row).
// The new value is computed before table_before. Nothing has to be copied for a store: table_after makes everything in
// the row its own, so `row.tags = xs` shares nothing with xs (in the Go build from 0.2.3 on; before, it did share).
// Then it checks references, rules and unique. If one fails, the row is as it was before table_before, and the failure
// has the status 409; a `try` of the program sees the row unchanged. If the change itself fails half-way (an index out
// of range), table_after does not run; a `try` that catches that calls table_give_up. A change inside of another one of
// the same row needs memory to be taken back. Without it the failure is "out of memory", and all that it has stored stays,
// as if it had failed half-way: the end of the one around it checks that.
//
// A column that can be searched (find, all, count, unique, a reference) holds a value that cannot change in itself (int,
// float, bool, str, an enum without values, tuples and optionals of those). Code changes it only between table_before and
// table_after, and only as a whole: one store of a new value. The indexes still have the row under its old values
// meanwhile. table_give_up keeps what a failed change has stored, as the Go build does, and files the row under those
// values; unique and references are not checked for them (in Go the row stays filed under the old values).
void table_before(TableDecl *t, Row r);
void table_after(TableDecl *t, Row r);

// The address of a part of a row is good until the row changes: a change works on the lists, maps and structs that the row has,
// and its end gives the row new ones. Who has the address while other code runs that may change the row holds the row: from
// table_hold to table_let_go the parts stay what and where they are, however often the row changes. That costs next to nothing
// until something does change it; then a change begins that lasts until table_let_go, which can fail like table_after.
// table_before_held stands in the place of table_let_go and table_before: the change for which the row was held begins. It tells
// whether the parts are still the row's: if a route has waited meanwhile, the program looks for them again.
// Holds and changes end in the opposite order in which they began. If the program leaves the code between, it lets go first.
void table_hold(TableDecl *t, Row r);
void table_let_go(TableDecl *t, Row r);
i64 table_before_held(TableDecl *t, Row r);

// While a route waits, others may change every row: before it does, tables_wait ends all holds. Who holds a row keeps the
// parts as they are then, and the row gets others. The result is for tables_go_on, when the route goes on; or it is -1, and
// nothing has happened, if a row is in the middle of a change.
i64 tables_wait(void);
void tables_go_on(i64 held);

// A `try` takes tables_changing() before its body and gives it to table_give_up when it catches a failure: changes that
// were stopped half-way are over then. (Without it `send` of an `-> Events` route would refuse to run.)
i64 tables_changing(void);
void table_give_up(i64 changing);

Row table_get(TableDecl *t, i64 id); // or 0: an optional row is the row or 0

// find, all, count: conds is a block of n pairs {number of the column (id is 0), value as a word}; it may lie on the
// stack. n may be 0. A value is equal as == of the language says for the type of the column: text by content, 0.0 and
// -0.0 are equal, nan equals nothing, optionals by what is in them, tuples and enums by content.
Row table_find(TableDecl *t, i64 n, const u64 *conds);
List *table_all(TableDecl *t, i64 n, const u64 *conds); // a new list, in the order of ids
i64 table_count(TableDecl *t, i64 n, const u64 *conds); // len(T) with n == 0

// The table as a list: [r for r in T], T[-20:], sorted(T, ...). A new list of the rows themselves.
List *table_list(TableDecl *t);

// for r in T { ... } and for r in T.all(...) { ... }: the next rows of that list, or 0 at the end. *at is 0 before the first call, and -1
// when these are the last ones. What the loop goes over is settled when it begins: rows added meanwhile do not come, and rows
// deleted meanwhile do. In one process the first call gives the whole list. Where the tables are shared, a list of all rows would be a copy of all.
List *table_part(TableDecl *t, i64 n, const u64 *conds, i64 *at);

// The next row after the one that *pos holds, from 0 until it gives 0, without a list. Only while nobody changes this table.
Row table_next(TableDecl *t, i64 *pos);

List *listSlice(List *l, i64 a, i64 ka, i64 b, i64 kb, i64 step); // list.c
// T[a:b]: listSlice of table_list, but only these rows are copied where the tables are shared.
List *table_slice(TableDecl *t, i64 a, i64 ka, i64 b, i64 kb, i64 step);

// A copy of a value with everything in it that could be changed (lists, maps, sets, structs), for what is read out of a
// row or stored into one. Never in the arena of a request when the value goes into a row: table.c sees to that itself
// for table_add and table_before.
u64 value_copy(Desc *d, u64 v);

// --- what the server calls ---

// Only serve calls it: the tables of other programs and of `zepto test` live in memory, and tx_commit writes nothing.
//
// serve(data=...): locks the folder, reads tables.jsonl, changes it to fit the program, runs migrates, and keeps the
// file open. Prints why and ends the program if it must refuse.
void data_open(Str *dir);

// Around every run of a route and of an `every` block, and after main of a program without serve has changed tables.
// tx_commit writes all changes as one line of the file and returns its number, or the number of the last line if nothing
// changed, so a route that only reads waits for what it may have seen. If the line cannot be written it undoes everything
// and fails as the Go build does: 500 with the reason for the log ("cannot store the data: write ...: no space left on
// device"), or 503, "the data cannot be stored at the moment", while the disk does not hold data since an fsync failed.
// It fails without undoing if a changed row cannot be written as JSON (400 for a text that is not UTF-8): the server
// calls tx_undo for every failure anyway. tx_undo undoes everything since the last tx_commit.
i64 tx_commit(void);
void tx_undo(void);
bool tx_changed(void);

// The server sends no answer before the changes that it could know of are on the disk. tx_commit gives the number of the
// line to wait for; an answer of a route that fails waits for journal_last() after its tx_undo, because it may tell of
// lines of others that are not on the disk yet. At the end of every turn of its loop the server calls data_sync, also
// when no answer waits (an `every` block may have written). One fsync covers all lines of the turn; without new lines
// nothing happens.
//
// The result is the number of the last line, and it and all lines before it are on the disk: send every waiting answer.
// Or it is -1: the disk failed, lines are lost, and the reason is on stderr already. Then, at once and before another
// route runs, every waiting answer is settled: if data_lost(its number), it becomes 500 "internal error"; if not, it is
// sent as it is. The tables hold again what the disk holds. All rows are new objects, and one that a global or a
// stopped route still has counts as deleted. Numbers go on, so what routes return from here on is not lost. Until a
// write has reached the disk (tx_commit proves it with an fsync of its own), tx_commit fails with 503 for routes that
// change something; those that read go on. -1 comes once for a failure, not again on the next call.
i64 data_sync(void);
bool data_wait(i64 *no); // only with a journal process: waits for it. True: it has come further, up to this line. What went wrong there is left to data_sync
bool data_lost(i64 no); // among the lines that the last -1 was about
bool data_in_doubt(void); // after a -1: those lines may come back after a power loss, so nobody may be told that they did not happen

// A route that pauses (send and sleep of `-> Events`, and any later pause in which other routes run) does as Go's
// eventStream.step: it may not pause in the middle of a change of a row (tables_wait() < 0: it fails, "`send` cannot
// run in the middle of a change to a row: compute the value first"); it calls tx_commit and keeps the number, and also
// data_losses(). What it sends at the pause waits for data_sync like an answer; if data_lost(the number), it is not sent
// and the route ends there (Go: the stream ends). When the route goes on after the pause and data_losses() is not what it
// kept, the route must end without running any more code of the program (the stream ends; an answer that is still to
// come becomes 500): the tables were read back meanwhile, the rows that it holds are objects of before (they may hold
// changes that were lost), and ids that it has seen may be given to other rows. Go goes on there.
i64 data_losses(void); // how often the tables were read back from the disk

// With a journal process (ZEPTO_WORKERS) data_sync does not wait: it passes the lines on and gives the last one that is on the
// disk by now. The loop of the server watches data_fd() (-1: there is no such process), calls data_news when it can be read,
// and asks data_rest before it sleeps: true if lines are on their way, so that the descriptor will wake it. From there to the next
// data_sync lines are kept for one write, so data_sync must follow; everywhere else a line is written at once. data_settle waits
// until none is.
i64 tables_sync(void); // data_sync, and the versions of the tables hear of it
i64 data_fd(void);
bool data_rest(void);
void data_news(void);
void data_settle(void);
void data_not_mine(void); // in another process of the service (workers.h), first of all
void data_close(void); // at the end of serve, after the last data_sync; tables live only in memory from here on

// For `zepto test`: all tables empty, ids from 1.
void tables_reset(void);
#endif
