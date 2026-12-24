// The places of escape.c, in the frame of a compiled function.
#ifndef ZEPTO_ESCAPE_H
#define ZEPTO_ESCAPE_H
#include "rt.h"
enum { PLACE_TEXT = 48, PLACE_LIST = 8, PLACE_FLAT = 16 }; // bytes, words, words
typedef struct TextPlace { Str s; u8 bytes[PLACE_TEXT]; } TextPlace;
typedef struct BigPlace { i64 n, neg; u64 d[4]; } BigPlace;
// Whether p points into a frame of a caller, so into the stack that runs. (The heap can begin right above the stack: a Mac does that.
// Each route has a stack of its own; web.c switches the bounds with it.)
static inline bool in_frame(const void *p) {
    u64 sp;
#if defined(__aarch64__)
    __asm__ volatile("mov %0, sp" : "=r"(sp));
#else
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
#endif
    return (u64)p - sp < (u64)rt_stack_hi - sp;
}
// The same without asm, for what release programs have in line.
static inline bool in_stack(const void *p) { return (u64)p - (u64)rt_stack_lo < (u64)rt_stack_hi - (u64)rt_stack_lo; }
// The elements of a list move away or go. If they lie in a place, behind the head, their words are cleared: the collector reads the stack as
// long as the function runs, and would keep alive what they point to. (list_popFront moves data on, and clears what it passes. Where the
// data of a list in the heap happens to lie there, clearing it does no harm: nobody reads it any more.)
typedef struct ListPlace { List l; u64 words[PLACE_LIST]; } ListPlace; // of a list that does not leave its function: escape.c
typedef struct FlatPlace { List l; u64 words[PLACE_FLAT]; } FlatPlace; // the same with the elements side by side: flat.c
enum { PLACE_SPLIT = 8 };
typedef struct SplitPlace { List l; Str *a[PLACE_SPLIT]; Str h[PLACE_SPLIT]; } SplitPlace; // the same with short pieces of a text: strings.c
static inline bool in_place(const List *l) { return (u64)l->data - (u64)(l + 1) < (l->esz > 8 ? PLACE_FLAT : PLACE_LIST) * 8; }
static inline void place_left(List *l) {
    if (l->kind != SCAN) return;
    u64 *w = l->data;
    i64 n = l->esz == 8 ? l->cap : l->cap * l->esz >> 3; // words
    if (n == PLACE_LIST) w[0] = w[1] = w[2] = w[3] = w[4] = w[5] = w[6] = w[7] = 0;
    else for (i64 i = 0; i < n && i < PLACE_FLAT; i++) {
        w[i] = 0;
        __asm__(""); // else it becomes a call of memset
    }
}
void list_first_room(List *l, u64 n, u64 first); // list.c: what list_for does for an empty list
void flat_leave(List *l); // flat.c
Str *text_own(Str *s); // s, or a copy in the heap if it may lie in a frame: for who keeps it
Big *big_own(Big *b);
#endif
