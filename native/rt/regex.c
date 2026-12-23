// The regular expressions in rules of fields: does a pattern match the whole text?
//
// The compiler parses the pattern and writes a program, a string constant of little-endian 32-bit words;
// nothing here knows the syntax, the Unicode tables or case folding (compiler/ir/regex.zepto writes it).
//
//	word 0: n, the number of instructions    word 1: the first instruction    word 2: 1 if one of them is LOOK
//	words 3 + 2i and 4 + 2i, instruction i: op | arg << 3, and the instruction that follows
//	behind them: the sets of characters
//
//	FAIL             no way on
//	MATCH            the pattern has matched; this counts at the end of the text
//	CHAR  arg next   the character arg
//	SET   arg next   a character of the set at word arg: 4 words with a bit for each ASCII character, the number
//	                 k of ranges, then k times lo, hi: all from 0x80 on, sorted and apart
//	ALT   arg next   both instruction arg and next
//	LOOK  arg next   on if all conditions of arg hold between the last character and the next (Go's syntax.EmptyOp)
//
// The text is read once, and an instruction is looked at once per character at most: the time is linear in
// the text for every pattern, there is no backtracking. Only whether there is a match counts, not which one,
// so greedy and lazy repeats give the same program, and groups leave no trace in it.
#include "regex.h"

#include "uni.h"

enum { FAIL, MATCH, CHAR, SET, ALT, LOOK };
enum { BEGIN_LINE = 1, END_LINE = 2, BEGIN_TEXT = 4, END_TEXT = 8, WORD = 16, NO_WORD = 32 };

typedef struct {
    const u8 *code;        // the instructions
    u32 *seen, *todo;      // the last position at which an instruction was reached; instructions still to look at
    u32 pos, holds;        // the number of the position, counted from 1; the conditions that hold there
    bool match;            // MATCH was reached at this position
} Run;

static inline u32 word(const u8 *p, i64 i) {
    u32 w;
    __builtin_memcpy(&w, p + 4 * i, 4);
    return w;
}

static inline bool in_set(const u8 *set, u32 r) {
    if (r < 0x80) return word(set, r / 32) >> (r % 32) & 1;
    i64 lo = 0, hi = (i64)word(set, 4) - 1;
    while (lo <= hi) {
        i64 m = (lo + hi) / 2;
        if (r < word(set, 5 + 2 * m)) hi = m - 1;
        else if (r > word(set, 6 + 2 * m)) lo = m + 1;
        else return true;
    }
    return false;
}

static bool is_word(i32 r) { return (r >= '0' && r <= '9') || (r >= 'A' && r <= 'Z') || (r >= 'a' && r <= 'z') || r == '_'; }

// The conditions that hold between the characters a and b; -1 is the edge of the text.
static u32 conditions(i32 a, i32 b) {
    u32 c = is_word(a) != is_word(b) ? WORD : NO_WORD;
    if (a < 0) c |= BEGIN_TEXT | BEGIN_LINE;
    if (a == '\n') c |= BEGIN_LINE;
    if (b < 0) c |= END_TEXT | END_LINE;
    if (b == '\n') c |= END_LINE;
    return c;
}

// Adds the instructions that read a character and are reached from instruction pc without one to the n in list.
static inline i64 follow(Run *t, u32 pc, u32 *list, i64 n) {
    i64 k = 0;
    t->todo[k++] = pc; // never more than one for each ALT and this one
    while (k > 0) {
        u32 i = t->todo[--k];
        if (t->seen[i] == t->pos) continue;
        t->seen[i] = t->pos;
        u32 x = word(t->code, 2 * (i64)i), next = word(t->code, 2 * (i64)i + 1);
        switch (x & 7) {
        case CHAR:
        case SET: list[n++] = i; break;
        case MATCH: t->match = true; break;
        case ALT: t->todo[k++] = x >> 3, t->todo[k++] = next; break;
        case LOOK:
            if ((x >> 3 & ~t->holds) == 0) t->todo[k++] = next;
            break;
        }
    }
    return n;
}

i64 rt_regex(Str *prog, Str *s) {
    const u8 *p = prog->p;
    i64 n = word(p, 0), at = 0, nlist;
    bool looks = word(p, 2) != 0;
    u32 small[4 * 64 + 1]; // enough for most rules
    u32 *list = n <= 64 ? small : rt_alloc((u64)(16 * n + 4), ATOMIC), *next = list + n;
    Run t = {p + 12, next + n, next + 2 * n, 1, 0, false};
    for (i64 i = 0; i < n; i++) t.seen[i] = 0;
    i32 r = -1, ahead = -1; // the characters on both sides of the position
    i64 size = s->len > 0 ? uni_decode(s->p, s->len, &ahead) : 0;
    if (looks) t.holds = conditions(r, ahead);
    nlist = follow(&t, word(p, 1), list, 0);
    while (at < s->len) {
        if (nlist == 0) return 0;
        r = ahead, at += size, ahead = -1;
        if (at < s->len) size = uni_decode(s->p + at, s->len - at, &ahead);
        if (looks) t.holds = conditions(r, ahead);
        t.pos++, t.match = false;
        i64 m = 0;
        for (i64 j = 0; j < nlist; j++) {
            u32 x = word(t.code, 2 * (i64)list[j]);
            if ((x & 7) == CHAR ? x >> 3 == (u32)r : in_set(p + 4 * (i64)(x >> 3), (u32)r)) m = follow(&t, word(t.code, 2 * (i64)list[j] + 1), next, m);
        }
        u32 *was = list;
        list = next, nlist = m, next = was;
    }
    return t.match;
}

Str *rule_pattern(Str *s, Str *prog, Str *msg) { return rt_regex(prog, s) ? 0 : msg; }
