// What flat.c and list.c take from gc.c, core.c and escape.c, for tests with a rt_alloc of their own: no block is made longer where it
// stands. Only generated code makes lists whose elements lie side by side, and pop(0) on these; nothing here does.
#pragma once
#include "../rt.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void rt_free_block(void *p, u64 size);
void *rt_begins(void *p) { fprintf(stderr, "rt_begins(%p) in a test without gc.c\n", p); abort(); }
bool rt_extend(void *p, u64 size, u64 want) { (void)p, (void)size, (void)want; return false; }
void rt_carry(void *to, void *p, u64 n, u64 size) { memcpy(to, p, n), rt_free_block(p, size); }
#ifdef NO_ESCAPE // escape.c is not there either
u8 *rt_stack_lo, *rt_stack_hi;
List *list_new_far(List *l, i64 len, i64 esz, int kind) { (void)l, (void)len, (void)esz, (void)kind; abort(); }
#endif
