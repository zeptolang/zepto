// The parser of json.c and its tree, for those who read JSON piece by piece (journal.c).
#ifndef ZEPTO_JSON_H
#define ZEPTO_JSON_H
#include "desc.h"
#include "rt.h"

typedef struct JNode {
    i64 kind; // n b i f " [ {
    Str *text;
    i64 n, cap;
    struct JNode **list;
    Str **keys;
    struct JNode *parent;
    Str *at;
    bool request; // the root of the body of a request: ints up to 2^53
    bool form;    // a text field of an HTML form: its type is the one asked for
} JNode;

typedef struct {
    const u8 *s;
    i64 n, i, depth;
} Parser;

u8 json_peek(Parser *p); // the next character that is not a space; fails at the end of the text
void json_space(Parser *p);
_Noreturn void json_fail(Parser *p, const char *what); // "JSON: line 1, column 7: what"
JNode *json_value(Parser *p, Str *at);                 // at: where the value stands, for messages about its type

// The object at p as the columns of a row, without a tree, which would take many times the memory: v[c] if has[c]. False, and p
// stays, if something about it is unusual or wrong: json_value and json_conv say what.
bool json_row(Parser *p, Desc *row, u64 *v, bool *has);

void *json_field(JNode *n, Str *name); // the last field of this name, or 0
_Noreturn void json_missing(JNode *n, Str *name);
u64 json_conv(JNode *n, Desc *d); // the value as a word; fails with "JSON: ..." if it is no value of the type
i64 json_int(JNode *n);
Str *json_str(JNode *n);

// Appends the JSON of a value. With stored it is for the data file: a text that is not UTF-8 fails with 400.
void json_add(Buf *b, Desc *d, u64 v, bool stored);
void json_add_at(Buf *b, Desc *d, u64 v, i64 level); // stored, inside so many brackets: a value too deep to be read fails
void json_add_str(Buf *b, Str *s);
#endif
