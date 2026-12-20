// The data file as the tables see it (journal.c).
#ifndef ZEPTO_JOURNAL_H
#define ZEPTO_JOURNAL_H
#include "table.h"

typedef struct JournalLine {
    Buf b;
} JournalLine;

bool journal_open(void); // serve() has opened a data folder
i64 journal_last(void);  // the number of the last line

// One changed row: [["T", {"id": 1, ...}], ["T", 2]], the second one deleted. Fails with 400 if a text is not UTF-8.
void journal_row(JournalLine *l, TableDecl *t, i64 id, Row r);

// Appends the line and returns its number; -1 if it cannot be written (journal_why says why), -2 if the file is broken
// since an earlier failure. Nothing of it stays in the file then.
i64 journal_write(JournalLine *l);
Str *journal_why(void);
#endif
