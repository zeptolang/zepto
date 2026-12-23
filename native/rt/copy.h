// Copies few bytes without a call: most texts are short.
#pragma once
#include "rt.h"

static inline void copy_bytes(u8 *d, const u8 *s, i64 n) {
    if (n <= 8) {
        if (n >= 4) {
            u32 a, b;
            __builtin_memcpy(&a, s, 4);
            __builtin_memcpy(&b, s + n - 4, 4);
            __builtin_memcpy(d, &a, 4);
            __builtin_memcpy(d + n - 4, &b, 4);
        } else if (n > 0) {
            d[0] = s[0];
            d[n >> 1] = s[n >> 1];
            d[n - 1] = s[n - 1];
        }
        return;
    }
    if (n <= 32) {
        u64 a, b;
        __builtin_memcpy(&a, s, 8);
        __builtin_memcpy(&b, s + n - 8, 8);
        __builtin_memcpy(d, &a, 8);
        __builtin_memcpy(d + n - 8, &b, 8);
        if (n > 16) {
            __builtin_memcpy(&a, s + 8, 8);
            __builtin_memcpy(&b, s + n - 16, 8);
            __builtin_memcpy(d + 8, &a, 8);
            __builtin_memcpy(d + n - 16, &b, 8);
        }
        return;
    }
    memcpy(d, s, (size_t)n);
}
