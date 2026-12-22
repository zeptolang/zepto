// Strings and f-string formats (strings.c, fmt.c): the same names, results and error messages as
// the functions of runtime/rt.go. Bools are 0/1, strings are never NULL.
#ifndef ZEPTO_STRINGS_H
#define ZEPTO_STRINGS_H
#include "rt.h"

#pragma GCC visibility push(hidden)

// The kinds of slice bounds, as rt.go's noBound, fromStart, fromEnd.
enum { NO_BOUND = 0, FROM_START = 1, FROM_END = 2 };

// --- strings.c ---
Str *quote(Str *s);
Str *strAt(Str *s, i64 i);
i64 byteAt(Str *s, i64 i);
Str *strBack(Str *s, i64 i);
void rt_bounds(i64 n, i64 a, i64 ka, i64 b, i64 kb, i64 step, i64 *lo, i64 *hi);
_Noreturn void rt_bad_bound(i64 x);

// One bound of x[a:b] with the step 1, as rt_bounds has it; def is where the slice begins or ends without this bound.
static inline i64 bound1(i64 n, i64 x, i64 k, i64 def) {
    if (k == NO_BOUND) return def;
    if (k == FROM_END) x = (i64)((u64)x + (u64)n);
    else if (__builtin_expect(x < 0, 0)) rt_bad_bound(x);
    if (x < 0) x = 0;
    return x > n ? n : x;
}
Str *strSlice(Str *s, i64 a, i64 ka, i64 b, i64 kb, i64 step);
List *strChars(Str *s);
Str *strCat(Str *a, Str *b);
Str *strRepeat(Str *s, i64 n);
i64 strHasLower(Str *s, Str *sub);
i64 strHas(Str *s, Str *sub);
i64 strEq(Str *a, Str *b);
i64 strIs2(Str *s, i64 n, i64 both);
i64 strIs4(Str *s, i64 n, i64 both);
Str *str_next_line(Str *s, i64 *at);     // the line at byte *at (as str_splitlines cuts them), 0 at the end

// A variable that takes s += x in a loop (selfgen/growing.zepto) is a Growing in the frame of its function: the bytes lie in
// a buffer with room behind them, and a text is made when the variable is read. The text is a copy, and the buffer serves the
// next value too; but one that is long, that began with a long one, or that is read more than once while it grows, is the
// buffer itself, which goes to those of s + x then: more bytes come behind those of the text. Behind the struct lies its first buffer, if the function has given it one.
typedef struct {
    u8 *at, *end; // the next byte and the end of the room. at == p and `made`: the value lies only there, and end is p too
    Str *made;    // the value as a text, 0 if it has grown since
    u8 *p;        // the buffer
    i64 how;      // its size, and in the lowest four bits GROW_
} Growing;        // 5 words: GROWING in growing.zepto
enum {
    GROW_GONE = 1,   // another value gets another buffer: a text lies in this one, or it is large
    GROW_READ = 2,   // the next text of the value is no copy: it is not the first, or the value began with a long one
    GROW_TWO = 4,    // its first two parts were joined without a buffer: many variables get no more
    GROW_ALL = 7,    // these end with the value
    GROW_MANY = 8,   // an earlier value had more parts
    GROW_BITS = 15
};
void grow_new(Growing *g, i64 own); // the empty text; own bytes (a multiple of 16) lie behind the struct
void grow_clear(Growing *g);
void grow_set(Growing *g, Str *s);
void grow_add(Growing *g, Str *s);
void grow_word(Growing *g, u64 w, i64 n); // the first n bytes of w
void grow_char(Growing *g, i64 c);        // a character as a number
void grow_int(Growing *g, i64 v);         // core.c
Str *grow_text(Growing *g);
i64 grow_len(Growing *g);

List *str_split_part(Str *s, i64 *at); // the next pieces for a loop, 0 at the end
List *str_split_part_(Str *s, Str *sep, i64 *at);
List *str_splitlines_part(Str *s, i64 *at);
i64 rt_line_end(Str *s, i64 a, i64 *next); // the end of the line that begins at byte a < s->len, and where the next one begins
i64 strRuneLen(Str *s, i64 i);       // bytes of the character at byte i (1 for an invalid byte, 0 at the end)
Str *strSub(Str *s, i64 i, i64 n);   // bytes [i, i+n), unchecked, sharing s
i64 ord(Str *s);
Str *chr(i64 n);
Str *hex(i64 n);
Str *bin(i64 n);
Str *oct(i64 n);
List *str_split(Str *s);
List *str_split_(Str *s, Str *sep);
List *str_split__(Str *s, Str *sep, i64 n);
List *str_splitlines(Str *s);
Str *str_strip(Str *s);
Str *str_lstrip(Str *s);
Str *str_rstrip(Str *s);
Str *str_strip_(Str *s, Str *c);
Str *str_lstrip_(Str *s, Str *c);
Str *str_rstrip_(Str *s, Str *c);
Str *str_join(Str *sep, List *l);
Str *str_replace(Str *s, Str *a, Str *b);
Str *str_replace_(Str *s, Str *a, Str *b, i64 n);
i64 str_find(Str *s, Str *x);
i64 str_rfind(Str *s, Str *x);
i64 str_find_(Str *s, Str *x, i64 from);
i64 str_count(Str *s, Str *x);
i64 str_startswith(Str *s, Str *x);
i64 str_endswith(Str *s, Str *x);
Str *str_removeprefix(Str *s, Str *x);
Str *str_removesuffix(Str *s, Str *x);
Str *str_upper(Str *s);
Str *str_lower(Str *s);
Str *str_capitalize(Str *s);
u64 *str_partition(Str *s, Str *sep); // a tuple of three Str *
List *str_bytes(Str *s);
i64 str_isdigit(Str *s);
i64 str_isalpha(Str *s);
i64 str_isalnum(Str *s);
i64 str_isspace(Str *s);
i64 str_isupper(Str *s);
i64 str_islower(Str *s);
Str *str_ljust(Str *s, i64 n);
Str *str_rjust(Str *s, i64 n);
Str *str_center(Str *s, i64 n);
Str *str_ljust_(Str *s, i64 n, Str *f);
Str *str_rjust_(Str *s, i64 n, Str *f);
Str *str_center_(Str *s, i64 n, Str *f);
Str *str_zfill(Str *s, i64 n);
i64 strToInt(Str *s);
i64 strToIntBase(Str *s);
i64 intBase(Str *s, i64 base);
void *parse_int(Str *s);   // an int?: 0 or rt_box(value)
void *parse_float(Str *s); // a float?: 0 or rt_box(bits)
f64 strToFloat(Str *s);
// Shared with fmt.c: rt.go's pad, and utf8.RuneCountInString.
Str *rt_pad(Str *s, Str *fill, i64 align, i64 width);
i64 rt_runecount(Str *s);
Str *rt_cat(Str *a, Str *b); // a + b

// Shared with str.c: lazily initialized .bss table of the empty string and all 256 one-byte strings.
// one[0].len is 0 before initialization and 1 once initialized (no separate flag needed).
typedef struct RtStrTab {
    Str one[256];
    Str empty;
    u8 bytes[256];
} RtStrTab;
extern RtStrTab rt_str_tab;
Str *rt_str_init_empty(void);
Str *rt_str_init_one(u8 c);

// --- fmt.c ---
// flags = align | sign << 8 | typ << 16 | comma << 24 | alt << 32 | zero << 33 (the bytes of rt.go's
// spec, 0 when absent); prec is -1 when absent.
Str *fmtInt(i64 n, Str *fill, i64 flags, i64 width, i64 prec);
Str *fmtBig(Big *n, Str *fill, i64 flags, i64 width, i64 prec);
Str *fmtFloat(f64 x, Str *fill, i64 flags, i64 width, i64 prec);
Str *fmtStr(Str *s, Str *fill, i64 flags, i64 width, i64 prec);

#pragma GCC visibility pop
#endif
