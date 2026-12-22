// The places of escape.c, in the frame of a compiled function.
#ifndef ZEPTO_ESCAPE_H
#define ZEPTO_ESCAPE_H
#include "rt.h"
enum { PLACE_TEXT = 48, PLACE_LIST = 8 }; // bytes, words
typedef struct TextPlace { Str s; u8 bytes[PLACE_TEXT]; } TextPlace;
typedef struct BigPlace { i64 n, neg; u64 d[4]; } BigPlace;
// Whether p points into a frame of a caller. A yes for a block of the heap close above the stack does no harm: it is copied.
static inline bool in_frame(const void *p) {
    u64 sp;
#if defined(__aarch64__)
    __asm__ volatile("mov %0, sp" : "=r"(sp));
#else
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
#endif
    return (u64)p - sp < (u64)1 << 30;
}
Str *text_own(Str *s); // s, or a copy in the heap if it may lie in a frame: for who keeps it
Big *big_own(Big *b);
#endif
