// For tests that have strings.c without escape.c and gc.c: no text lies in a frame, and nothing is given back.
#include "../escape.h"
Str *text_own(Str *s) { return s; }
#ifndef HAS_FREE // sorts.c has its own
void rt_free_block(void *p, u64 size) { (void)p, (void)size; }
#endif
u8 *rt_stack_lo, *rt_stack_hi;
