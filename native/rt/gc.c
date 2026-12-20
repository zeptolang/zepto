// Memory. For now a bump allocator that never frees; the collector replaces it in the next stage.
#include "rt.h"
#include "sys.h"

static u8 *cur, *lim;

void rt_gc_init(u8 *globals, u8 *globals_end, u8 *rtdata, u8 *rtdata_end, void *stack_top) {
    (void)globals, (void)globals_end, (void)rtdata, (void)rtdata_end, (void)stack_top;
}

void *rt_alloc(u64 size, int kind) {
    (void)kind;
    size = (size + 15) & ~(u64)15;
    if (size == 0) size = 16;
    if ((u64)(lim - cur) < size) {
        u64 chunk = size > (1 << 22) ? size : (1 << 22);
        cur = sys_mmap(chunk);
        if (!cur) failc("out of memory");
        lim = cur + chunk;
    }
    void *p = cur;
    cur += size;
    return p;
}
