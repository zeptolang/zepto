// Between schema.c and schema_types.c: what is known about stored values from their types.
#ifndef ZEPTO_SCHEMA_H
#define ZEPTO_SCHEMA_H
#include "journal.h"

// Every value stored as type a reads as type b without a change of meaning: the same type or a wider one (int as float or
// big, T as T?, an enum with more variants, a struct with new fields that have defaults).
bool st_carries(SType *a, SType *b, TypeEnv *ea, TypeEnv *eb);

// A stored whole number that a float cannot hold exactly, where an int becomes a float: the way to it inside the value
// (".n", "[1].n") and the number as it is written; or 0.
Str *st_inexact(JNode *n, SType *a, SType *b, TypeEnv *ea, TypeEnv *eb, Str **number);

// For files of Zepto 0.1, which do not record their types.
bool st_fits(JNode *n, SType *t, TypeEnv *e); // a stored value reads as the type
SType *st_infer(JNode *n);                    // a guess; 'u' inside stands for "not seen yet"
SType *st_unify(SType *a, SType *b);
SType *st_known(SType *t);                    // what was never seen becomes Json
SType *st_unseen(void);

Str *st_text(SType *t);
bool st_named(SType *t);             // a struct or an enum occurs in it
bool st_json(SType *t, TypeEnv *e);  // it is Json
Str *st_spell(Str *type, TypeEnv *e); // for a message: a struct or an enum with what it stands for

// The empty value of a type: what a column holds until a migrate assigns it.
u64 st_empty(Desc *d);
#endif
