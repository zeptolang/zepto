// The tables of acc.zepto as the compiler would describe them, and the operations of a script on them.
#ifndef ACC_H
#define ACC_H
#include "journal.h"
#include "strings.h"
typedef struct TryFrame { struct TryFrame *prev; u64 w[21]; } TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
extern i64 rt_caught_status, rt_caught_has;
extern bool rt_arena_on;
_Noreturn void failStatus(i64 status, Str *msg);
i64 strEq(Str *a, Str *b);
Str *showInt(i64 v);
void acc_declare(void);
void acc_declare_tree(void); // other tables in their place: rows that go with rows that go with rows
TableDecl *acc_table(i64 i);
Str *acc_dump(void);                       // every row of every table, and the highest ids
typedef struct Answer { i64 status, wait; Str *text; } Answer;
extern bool acc_arena;                     // routes have memory of their own
void acc_route(Str *line, Answer *a);      // one transaction, as the contract in table.h says
extern void (*acc_before_commit)(void); // or 0: the rows are as tx_commit would store them
Str *acc_check_indexes(void);              // 0, or where an index disagrees with the rows
#endif
