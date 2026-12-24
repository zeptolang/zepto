// 16 bytes at a time: NEON on ARM64, SSE2 on x86-64, which every processor of these two has.
// A mask has V_BITS bits for each byte, the first byte lowest: v_at(mask) is the place of the first byte that is set.
#ifndef ZEPTO_SIMD_H
#define ZEPTO_SIMD_H
#include "rt.h"
// The load of v_peek. gcc moves it in front of the question whether the page ends there (v_load_part) if it is not volatile;
// clang never does, and with volatile it would no longer know that `len` and `in` only read (sigs.txt).
#ifdef __clang__
#define V_ASM __asm__
#else
#define V_ASM __asm__ volatile
#endif
#if defined(__aarch64__)
#include <arm_neon.h>
typedef uint8x16_t v16;
#define V_BITS 4
#define V_ONES 0x1111111111111111ull // one bit of each byte
typedef struct { u8 b[16]; } Read16;
static inline v16 v_all(u8 c) { return vdupq_n_u8(c); }
static inline v16 v_eq(v16 a, v16 b) { return vceqq_u8(a, b); }
static inline v16 v_ge(v16 a, v16 b) { return vcgeq_u8(a, b); }
static inline v16 v_or(v16 a, v16 b) { return vorrq_u8(a, b); }
static inline v16 v_and(v16 a, v16 b) { return vandq_u8(a, b); }
static inline v16 v_xor(v16 a, v16 b) { return veorq_u8(a, b); }
static inline v16 v_not_and(v16 a, v16 b) { return vbicq_u8(b, a); } // ~a & b
static inline v16 v_sub(v16 a, v16 b) { return vsubq_u8(a, b); }
static inline v16 v_add(v16 a, v16 b) { return vaddq_u8(a, b); }
static inline u64 v_mask(v16 m) { return vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(vreinterpretq_u16_u8(m), 4)), 0); }
static inline u64 v_sum(v16 a) { return vaddlvq_u8(a); }
static inline bool v_any(v16 m) { return vmaxvq_u8(m) != 0; } // of a comparison
static inline bool v_zero(v16 a) { return vmaxvq_u8(a) == 0; } // of any bytes
static inline void v_widen(u64 *to, v16 a) { // each byte as a number of 8 bytes
    uint16x8_t h[2] = {vmovl_u8(vget_low_u8(a)), vmovl_u8(vget_high_u8(a))};
    for (int i = 0; i < 2; i++) {
        uint32x4_t w[2] = {vmovl_u16(vget_low_u16(h[i])), vmovl_u16(vget_high_u16(h[i]))};
        for (int k = 0; k < 2; k++) {
            vst1q_u64(to + 8 * i + 4 * k, vmovl_u32(vget_low_u32(w[k])));
            vst1q_u64(to + 8 * i + 4 * k + 2, vmovl_u32(vget_high_u32(w[k])));
        }
    }
}
static inline v16 v_narrow(const u64 *p) { // 16 numbers from 0 to 255 as bytes
    uint16x8_t h[2];
    for (int i = 0; i < 2; i++, p += 8) {
        uint32x4_t a = vuzp1q_u32(vreinterpretq_u32_u64(vld1q_u64(p)), vreinterpretq_u32_u64(vld1q_u64(p + 2)));
        uint32x4_t b = vuzp1q_u32(vreinterpretq_u32_u64(vld1q_u64(p + 4)), vreinterpretq_u32_u64(vld1q_u64(p + 6)));
        h[i] = vuzp1q_u16(vreinterpretq_u16_u32(a), vreinterpretq_u16_u32(b));
    }
    return vuzp1q_u8(vreinterpretq_u8_u16(h[0]), vreinterpretq_u8_u16(h[1]));
}
#define v_prev(a, before, n) vextq_u8(before, a, 16 - (n)) // each byte is the one n places before it
static inline void v_store(u8 *p, v16 a) { vst1q_u8(p, a); }
static inline v16 v_load(const u8 *p) { return vld1q_u8(p); }
static inline v16 v_peek(const u8 *p) { // not in C: the bytes behind the text are none of the compiler's business
    v16 v;
    V_ASM("ldr %q0, [%1]" : "=w"(v) : "r"(p), "m"(*(const Read16 *)p));
    return v;
}
#else
#include <emmintrin.h>
typedef __m128i v16;
#define V_BITS 1
#define V_ONES 0xffffull
typedef struct { u8 b[16]; } Read16;
static inline v16 v_all(u8 c) { return _mm_set1_epi8((char)c); }
static inline v16 v_eq(v16 a, v16 b) { return _mm_cmpeq_epi8(a, b); }
static inline v16 v_ge(v16 a, v16 b) { return _mm_cmpeq_epi8(_mm_max_epu8(a, b), a); }
static inline v16 v_or(v16 a, v16 b) { return _mm_or_si128(a, b); }
static inline v16 v_and(v16 a, v16 b) { return _mm_and_si128(a, b); }
static inline v16 v_xor(v16 a, v16 b) { return _mm_xor_si128(a, b); }
static inline v16 v_not_and(v16 a, v16 b) { return _mm_andnot_si128(a, b); }
static inline v16 v_sub(v16 a, v16 b) { return _mm_sub_epi8(a, b); }
static inline v16 v_add(v16 a, v16 b) { return _mm_add_epi8(a, b); }
static inline u64 v_mask(v16 m) { return (u64)(u32)_mm_movemask_epi8(m); }
static inline u64 v_sum(v16 a) {
    __m128i s = _mm_sad_epu8(a, _mm_setzero_si128());
    return (u64)_mm_cvtsi128_si64(s) + (u64)_mm_cvtsi128_si64(_mm_srli_si128(s, 8));
}
static inline bool v_any(v16 m) { return _mm_movemask_epi8(m) != 0; } // of a comparison
static inline bool v_zero(v16 a) { return _mm_movemask_epi8(_mm_cmpeq_epi8(a, _mm_setzero_si128())) == 0xffff; } // of any bytes
static inline void v_widen(u64 *to, v16 a) { // each byte as a number of 8 bytes
    __m128i z = _mm_setzero_si128(), h[2] = {_mm_unpacklo_epi8(a, z), _mm_unpackhi_epi8(a, z)};
    for (int i = 0; i < 2; i++) {
        __m128i w[2] = {_mm_unpacklo_epi16(h[i], z), _mm_unpackhi_epi16(h[i], z)};
        for (int k = 0; k < 2; k++) {
            _mm_storeu_si128((__m128i *)(to + 8 * i + 4 * k), _mm_unpacklo_epi32(w[k], z));
            _mm_storeu_si128((__m128i *)(to + 8 * i + 4 * k + 2), _mm_unpackhi_epi32(w[k], z));
        }
    }
}
static inline v16 v_narrow(const u64 *p) { // 16 numbers from 0 to 255 as bytes
    __m128i h[2];
    for (int i = 0; i < 2; i++, p += 8) {
        __m128i a = _mm_packs_epi32(_mm_loadu_si128((const __m128i *)p), _mm_loadu_si128((const __m128i *)(p + 2)));
        __m128i b = _mm_packs_epi32(_mm_loadu_si128((const __m128i *)(p + 4)), _mm_loadu_si128((const __m128i *)(p + 6)));
        h[i] = _mm_packs_epi32(a, b); // 16 bits, a zero between, then the numbers side by side
    }
    return _mm_packus_epi16(h[0], h[1]);
}
#define v_prev(a, before, n) _mm_or_si128(_mm_slli_si128(a, n), _mm_srli_si128(before, 16 - (n)))
static inline void v_store(u8 *p, v16 a) { _mm_storeu_si128((__m128i *)p, a); }
static inline v16 v_load(const u8 *p) { return _mm_loadu_si128((const __m128i *)p); }
static inline v16 v_peek(const u8 *p) {
    v16 v;
    V_ASM("movdqu (%1), %0" : "=x"(v) : "r"(p), "m"(*(const Read16 *)p));
    return v;
}
#endif
static inline i64 v_at(u64 mask) { return __builtin_ctzll(mask) / V_BITS; }
// The mask of the first n bytes, 0 < n <= 16.
static inline u64 v_first(i64 n) { return ~0ull >> (64 - V_BITS * n); }

// n bytes at p, 0 < n < 16, and anything behind them. More than n are read, but only from the page of the first: a
// page is there or not there as a whole, and the smallest ones have 4,096 bytes.
static __attribute__((noinline, cold)) v16 v_load_edge(const u8 *p, i64 n) {
    u8 b[16] = {0};
    for (i64 i = 0; i < n; i++) b[i] = p[i];
    return v_load(b);
}
static inline v16 v_load_part(const u8 *p, i64 n) {
    if (__builtin_expect(((u64)p & 4095) > 4096 - 16, 0)) return v_load_edge(p, n);
    return v_peek(p);
}

// What is wrong with the 16 bytes v that follow the 16 bytes b, if both are UTF-8: a byte that has to continue a
// character does not, or continues none, or the lead before it forbids this one (as decode). An unfinished character at the end is
// not seen. *follow are the bytes that continue one.
static inline v16 utf8_wrong(v16 v, v16 b, v16 *follow) {
    v16 p1 = v_prev(v, b, 1), p2 = v_prev(v, b, 2), p3 = v_prev(v, b, 3);
    v16 f = v_eq(v_and(v, v_all(0xC0)), v_all(0x80));
    v16 due = v_or(v_ge(p1, v_all(0xC2)), v_or(v_ge(p2, v_all(0xE0)), v_ge(p3, v_all(0xF0))));
    v16 a0 = v_ge(v, v_all(0xA0)), n90 = v_ge(v, v_all(0x90));
    v16 bad = v_xor(due, f);
    bad = v_or(bad, v_or(v_not_and(a0, v_eq(p1, v_all(0xE0))), v_and(a0, v_eq(p1, v_all(0xED)))));
    bad = v_or(bad, v_or(v_not_and(n90, v_eq(p1, v_all(0xF0))), v_and(n90, v_eq(p1, v_all(0xF4)))));
    bad = v_or(bad, v_or(v_ge(v, v_all(0xF5)), v_eq(v_and(v, v_all(0xFE)), v_all(0xC0))));
    *follow = f;
    return bad;
}

// Whether the n bytes at p and at q are the same.
static inline __attribute__((always_inline)) bool same_bytes(const u8 *p, const u8 *q, i64 n) {
    if (n >= 16) {
        i64 i = 0;
        for (; n - i > 32; i += 32)
            if (!v_zero(v_or(v_xor(v_load(p + i), v_load(q + i)), v_xor(v_load(p + i + 16), v_load(q + i + 16))))) return false;
        if (n - i > 16 && !v_zero(v_xor(v_load(p + i), v_load(q + i)))) return false;
        return v_zero(v_xor(v_load(p + n - 16), v_load(q + n - 16)));
    }
    if (n >= 8) {
        u64 x, y, x2, y2;
        __builtin_memcpy(&x, p, 8), __builtin_memcpy(&y, q, 8);
        __builtin_memcpy(&x2, p + n - 8, 8), __builtin_memcpy(&y2, q + n - 8, 8);
        return ((x ^ y) | (x2 ^ y2)) == 0;
    }
    if (n >= 4) {
        u32 x, y, x2, y2;
        __builtin_memcpy(&x, p, 4), __builtin_memcpy(&y, q, 4);
        __builtin_memcpy(&x2, p + n - 4, 4), __builtin_memcpy(&y2, q + n - 4, 4);
        return ((x ^ y) | (x2 ^ y2)) == 0;
    }
    if (n >= 2) {
        u16 x, y;
        __builtin_memcpy(&x, p, 2), __builtin_memcpy(&y, q, 2);
        return ((x ^ y) | (p[n - 1] ^ q[n - 1])) == 0;
    }
    return n == 0 || p[0] == q[0];
}
bool rt_same_bytes(const u8 *p, const u8 *q, i64 n); // the same out of line (str.c)
#endif
