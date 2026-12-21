// The four functions that compilers call by themselves, and bcmp. The blob has its own, so that it needs
// nothing from the runtime but struct TlsHost, and because much of the work here is copying.
// build.sh compiles this with -fno-builtin, or the loops would be turned into calls of themselves.
#include <stddef.h>
#include <stdint.h>

typedef uint8_t V __attribute__((vector_size(16), aligned(1), may_alias));
typedef uint64_t W __attribute__((aligned(1), may_alias));

void *memcpy(void *restrict d, const void *restrict s, size_t n) {
    uint8_t *a = d;
    const uint8_t *b = s;
    for (; n >= 64; a += 64, b += 64, n -= 64) {
        V x = ((const V *)b)[0], y = ((const V *)b)[1], z = ((const V *)b)[2], w = ((const V *)b)[3];
        ((V *)a)[0] = x, ((V *)a)[1] = y, ((V *)a)[2] = z, ((V *)a)[3] = w;
    }
    for (; n >= 8; a += 8, b += 8, n -= 8) *(W *)a = *(const W *)b;
    while (n--) *a++ = *b++;
    return d;
}

void *memmove(void *d, const void *s, size_t n) {
    uint8_t *a = d;
    const uint8_t *b = s;
    if (a == b) return d;
    if (a < b || a >= b + n) { // forwards: every step reads all it needs before it writes
        for (; n >= 64; a += 64, b += 64, n -= 64) {
            V x = ((const V *)b)[0], y = ((const V *)b)[1], z = ((const V *)b)[2], w = ((const V *)b)[3];
            ((V *)a)[0] = x, ((V *)a)[1] = y, ((V *)a)[2] = z, ((V *)a)[3] = w;
        }
        for (; n >= 8; a += 8, b += 8, n -= 8) {
            uint64_t x = *(const W *)b;
            *(W *)a = x;
        }
        while (n--) *a++ = *b++;
        return d;
    }
    a += n, b += n;
    while (n >= 8) {
        a -= 8, b -= 8, n -= 8;
        uint64_t x = *(const W *)b;
        *(W *)a = x;
    }
    while (n--) *--a = *--b;
    return d;
}

void *memset(void *d, int c, size_t n) {
    uint8_t *a = d;
    uint64_t w = (uint8_t)c * 0x0101010101010101ull;
    V v = (V)(__typeof__(uint64_t __attribute__((vector_size(16))))){w, w};
    for (; n >= 16; a += 16, n -= 16) *(V *)a = v;
    while (n--) *a++ = (uint8_t)c;
    return d;
}

int memcmp(const void *x, const void *y, size_t n) {
    const uint8_t *a = x, *b = y;
    for (; n >= 8 && *(const W *)a == *(const W *)b; a += 8, b += 8, n -= 8);
    for (; n--; a++, b++)
        if (*a != *b) return *a < *b ? -1 : 1;
    return 0;
}

int bcmp(const void *x, const void *y, size_t n) { return memcmp(x, y, n); }
