// The data file, tables.jsonl (journal.c), the same as in version 0.2.7 and before: a header line, then one line per
// transaction. table.c writes through it; schema.c changes stored data to fit a program with other tables.
#ifndef ZEPTO_JOURNAL_H
#define ZEPTO_JOURNAL_H
#include "json.h"
#include "table.h"

void journal_init(ProgramDecl *p); // from tables_init

// --- for table.c: writing ---

typedef struct JournalLine {
    Buf b;
} JournalLine;

bool journal_open(void); // serve() has opened a data folder
i64 journal_last(void);  // the number of the last line
i64 journal_skip(void);  // a number without a line, for a change after the folder has been closed

// One changed row: [["T", {"id": 1, ...}], ["T", 2]], the second one deleted. Fails with 400 if a text is not UTF-8.
void journal_row(JournalLine *l, TableDecl *t, i64 id, Row r);

// Appends the line and returns its number; -1 if it cannot be written (journal_why says why), -2 if the disk does not
// hold data since an earlier failure. Nothing of it stays in the file then.
void journal_end(JournalLine *l); // the line is complete
i64 journal_write(JournalLine *l);
Str *journal_take(const u8 *line, i64 n);
void journal_peek(Str **path, i64 *size, i64 **lines); // for record.c: the open file (path 0: none) and its counter
Str *journal_why(void); // "cannot store the data: write d/tables.jsonl: no space left on device"

// Writes the file anew if it is mostly history. Called after a transaction, when all its changes are in the tables.
void journal_compact(void);
extern void (*rt_journal_compact)(void); // for record.c: the same, 0 in a program without tables

// --- what the tables offer for reading and writing the file (table.c) ---

i64 table_size(TableDecl *t);
i64 table_last(TableDecl *t);               // the highest id that was ever used
void table_set_last(TableDecl *t, i64 id);  // raises it, never lowers it
Row table_stored(TableDecl *t, i64 id, bool first); // the row with the next higher id, or the first one, only to look at
void tables_share(i64 stored);              // from here on the rows of the file go where several workers see them, and those that are here are let go: the file has them; the lines up to `stored` are on the disk
void tables_shared(void);                   // all rows have been read
i64 tables_back(i64 stored);                // after a failed fsync, with the last line that is on the disk: 1: the tables are as on the disk again; 0: they must be read; -1: no memory
Row table_row(TableDecl *t, i64 id);        // or 0; unlike table_get also before serve() has opened the data
void table_load(TableDecl *t, JNode *row);  // puts a row or replaces it; fails with "JSON: ..." if it is no row of t
bool table_read(TableDecl *t, Parser *p, bool put); // the same for the text of a row, or only reads it; false: read it with json_value
void table_drop(TableDecl *t, i64 id);      // deletes the row if it is there; the id is never used again
void tables_empty(void);                    // no row is left, and what the program has changed belongs to no folder: the next one can be read
void tables_opened(void);                   // from here on programs may use tables
void tables_serving(bool yes);              // the data has been read, migrates and checks are done: from here on requests are answered
extern bool tables_migrating;               // rules are not checked while migrates run

// Two rows with the same value in a unique column, or with the same values in the columns of unique(a, b).
typedef struct Clash {
    Str *col, *value; // "a, b" and their values for unique(a, b)
    i64 a, b;
} Clash;
enum { MAX_CLASHES = 10 };
// How many, at most MAX_CLASHES. old: those of columns with COL_DOUBLES, which stay as they are; if not, all others, also
// those that a migrate has made in such a column.
i64 table_collisions(TableDecl *t, Clash *out, bool old);

// Up to 0.2.7 `unique` did nothing for a column of type big, or with a big or a T? in a tuple, so a file may hold equal
// values there. The program starts with them all the same, says so, and lets no new ones in. Before the rows are read,
// for every column: was_unique says whether the file has it as `unique`, or cannot say (0.1). After that table_doubles
// forgets the columns where all values differ, and remembers which rows have the others if migrates are to run.
void table_may_double(TableDecl *t, i64 col, bool was_unique);
void table_doubles(TableDecl *t, bool migrates);
void table_doubles_done(TableDecl *t); // after the migrates

// The first row that refers to nothing or breaks a rule of a column: what is wrong, and a migrate that would change it.
bool table_broken(TableDecl *t, i64 *id, Str **why, Str **fix);

// --- for schema.c: types, as the data file records them ---

typedef struct SType {
    i64 k;     // i f g b s: int float big bool str; [ list, S set, { map, ( tuple, ? optional, N a struct or enum by name, o anything else
    Str *name; // of i f g b s N o, or 0
    i64 n, cap;
    struct SType **args;
} SType;

typedef struct SField {
    Str *name; // empty in a variant with unnamed fields
    SType *t;
    bool def;
} SField;

typedef struct SFields {
    i64 n, cap;
    SField *f;
} SFields;

typedef struct SVariant {
    Str *name;
    SFields fields;
} SVariant;

typedef struct SDef { // what a name stands for
    i64 kind;         // s struct, e enum, j JSON of any shape
    SFields fields;
    i64 nvariants, capvariants;
    SVariant *variants;
} SDef;

// The named types of one side: of the stored data or of the program.
typedef struct TypeEnv {
    i64 n, cap;
    struct NamedType { Str *name, *text; SDef *def; bool read; } *t;
} TypeEnv;

SType *read_type(Str *s); // what it does not know stays a type that is equal only to itself
SDef *read_def(Str *s);   // or 0
void env_add(TypeEnv *e, Str *name, Str *text); // a name that is there already gets the new text
SDef *env_def(TypeEnv *e, Str *name);           // or 0

// --- for schema.c: the schema that a file was written with ---

typedef struct StoredCol {
    Str *name, *type;
    bool unique;
} StoredCol;

typedef struct StoredTable {
    Str *name;
    i64 ncols;
    StoredCol *cols;
} StoredTable;

typedef struct Ran { // a migrate that has run on the data; an empty name: a preliminary build did not record it
    Str *name, *hash;
} Ran;

typedef struct RanList {
    i64 n;
    Ran *m;
} RanList;

typedef struct StoredSchema {
    i64 version; // 0: a file of Zepto 0.1, which has no header, or no file
    Str *epoch;
    i64 ntables;
    StoredTable *tables;
    TypeEnv types;
    RanList migrated;
} StoredSchema;

// {"tables": ..., "types": ...} as the header holds them, without the braces: two schemas are the same if this text is.
Str *schema_text(StoredSchema *s);
StoredSchema *schema_declared(void); // of the program, with the named types that its columns reach

// --- for schema.c: reading ---

typedef struct JournalRec { // one change in a line
    Str *table;
    i64 id;
    JNode *row; // 0 if there is only an id, which was deleted or is marked as used
    i64 off, n; // where the JSON of the row stands in the file, and how long it is
} JournalRec;

// Calls f for every complete line before byte `limit` (-1: all), except the header. A last line without its line end was
// never written completely and is ignored: *whole is the length of what counts. Returns 0 or what is wrong ("line 3 is
// damaged: ..."). A file that does not exist is empty. f may fail when that ends the program.
typedef void (*JournalReader)(void *with, i64 line, JournalRec *recs, i64 n);
Str *journal_read(Str *path, i64 limit, JournalReader f, void *with, i64 *whole);

// --- for schema.c: opening the data ---

// data_open calls it when the stored rows may not be what the program declares: the schema differs, migrates have not
// run, or the file has no header (Zepto 0.1) or one without the names of the migrates. Before that it has locked the
// folder, read every line of the file once (none is damaged), and refused what no change of tables can help; the tables
// are empty. schema_change fills them, runs the migrates, calls data_check and data_fits, writes the file with journal_rewrite and
// returns its length; or it ends the program with journal_refuse and leaves the file as it is. A failure of table_load
// ("JSON: ...") that nobody catches becomes such a refusal by itself; any other failure is a runtime error as usual.
typedef struct SchemaChange {
    ProgramDecl *program;
    Str *dir, *path;
    StoredSchema *stored;
    i64 npending, nedited;
    MigrateDecl **pending; // have not run on this data, in the order of the source
    MigrateDecl **edited;  // have run, but their code has changed since
} SchemaChange;
i64 schema_change(SchemaChange *c);

void data_check(Str *path); // refuses data that breaks `unique`, a rule or a reference
void data_fits(void);       // refuses data that leaves no room for requests

// Writes the whole file from the tables and puts it in the place of the old one. keep, or 0, is called when the new file
// is complete and before it gets the name: it copies the old file. Returns the length. Fails if it cannot be written.
i64 journal_rewrite(Str *path, RanList migrated, void (*keep)(Str *path));

_Noreturn void journal_refuse(Str *text); // ends the program: the text, then that nothing was changed
_Noreturn void journal_refuse_damaged(Str *path, Str *dir, Str *why);
void journal_warn_edited(SchemaChange *c); // says which migrates have changed since they ran
// System calls that both files make; they return a negative errno when they fail.
i64 open_file(Str *path, i64 flags);
i64 write_fully(i64 fd, const u8 *p, i64 n);
i64 sys_fsync(i64 fd);
i64 sys_rename(const char *from, const char *to);
Str *folder_of(Str *path);

void journal_kill(const char *point);      // the tests kill the program at a named point (ZEPTO_TEST_KILL)
#endif
