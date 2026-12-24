// Texts in JSON and cells in CSV, written 16 bytes at a time (json.c, misc.c), against the plain ways before that, which look at one
// character: every byte at every place of every length around a block, and random texts of quotes, line ends, whole and broken
// characters. Every text ends right before a page that cannot be read, or begins right behind one; every block of the output is as long
// as asked for, so with the sanitizer a byte too much there is found as well.
//   wide [CASES] [SEED]     run by wide.sh; the last line is WIDE OK or WIDE FAILED
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "../json.c"
#include "../misc.c"

// --- the plain ways ---

static void old_slow(Buf *b, const u8 *sp, i64 slen, i64 i, bool stored) {
    static const char hx[] = "0123456789abcdef";
    i64 start = i;
    for (; i < slen;) {
        u8 c = sp[i];
        if (c < 0x80) {
            if (c >= 0x20 && c != '"' && c != '\\') {
                i++;
                continue;
            }
            jbuf_bytes(b, sp + start, i - start);
            u8 *dst = jbuf_reserve(b, 6);
            dst[0] = '\\';
            switch (c) {
            case '\\': case '"': dst[1] = c; b->n += 2; break;
            case '\b': dst[1] = 'b'; b->n += 2; break;
            case '\f': dst[1] = 'f'; b->n += 2; break;
            case '\n': dst[1] = 'n'; b->n += 2; break;
            case '\r': dst[1] = 'r'; b->n += 2; break;
            case '\t': dst[1] = 't'; b->n += 2; break;
            default:
                dst[1] = 'u', dst[2] = '0', dst[3] = '0', dst[4] = (u8)hx[c >> 4], dst[5] = (u8)hx[c & 15];
                b->n += 6;
                break;
            }
            start = ++i;
            continue;
        }
        i64 k = rune_width(sp + i, slen - i);
        if (k == 1) { // not UTF-8: Go 1.27 writes U+FFFD in its place
            if (stored) failStatus(400, S("a table keeps only text, and this str is not UTF-8: save bytes with `write_file`"));
            jbuf_bytes(b, sp + start, i - start);
            u8 *dst = jbuf_reserve(b, 3);
            dst[0] = 0xEF, dst[1] = 0xBF, dst[2] = 0xBD;
            b->n += 3;
            start = ++i;
            continue;
        }
        if (k == 3 && c == 0xE2 && sp[i + 1] == 0x80 && (sp[i + 2] == 0xA8 || sp[i + 2] == 0xA9)) { // U+2028, U+2029
            jbuf_bytes(b, sp + start, i - start);
            jbuf_bytes(b, (const u8 *)(sp[i + 2] == 0xA8 ? "\\u2028" : "\\u2029"), 6);
            i += 3;
            start = i;
            continue;
        }
        i += k;
    }
    jbuf_bytes(b, sp + start, slen - start);
    jbuf_byte(b, '"');
}

static Str *old_csv(List *rows) {
    Buf b = {0};
    for (i64 r = 0; r < rows->len; r++) {
        List *row = ((List **)rows->data)[r];
        for (i64 i = 0; i < row->len; i++) {
            Str *c = ((Str **)row->data)[i];
            if (i > 0) buf_c(&b, ",");
            if (c->len > 0 && (c->p[0] == '=' || c->p[0] == '+' || c->p[0] == '-' || c->p[0] == '@' || c->p[0] == '\t' || c->p[0] == '\r') && !is_float(c))
                c = rt_cat(S("'"), c);
            bool q = false;
            for (i64 k = 0; k < c->len; k++)
                if (c->p[k] == ',' || c->p[k] == '"' || c->p[k] == '\r' || c->p[k] == '\n') q = true;
            if (!q) {
                buf_str(&b, c);
                continue;
            }
            buf_c(&b, "\"");
            for (i64 k = 0; k < c->len; k++) {
                if (c->p[k] == '"') buf_c(&b, "\"");
                buf_add(&b, c->p + k, 1);
            }
            buf_c(&b, "\"");
        }
        buf_c(&b, "\r\n");
    }
    return buf_done(&b);
}

// --- texts and blocks ---

static void *blocks[4096];
static i64 nblocks;
bool rt_arena_on;
void *rt_alloc(u64 size, int kind) {
    (void)kind;
    if (nblocks == 4096) abort();
    void *p = malloc(size ? size : 1);
    if (!p) abort();
    if (kind == ATOMIC) memset(p, 0xA5, size); // nobody may count on zeros
    else memset(p, 0, size);
    return blocks[nblocks++] = p;
}
void rt_free_block(void *p, u64 size) { memset(p, 0xDB, size); } // nobody may read it any more
static void clean(void) { while (nblocks > 0) free(blocks[--nblocks]); }
static jmp_buf failed;
static bool stops;
_Noreturn void failStatus(i64 status, Str *msg) {
    (void)msg;
    if (!stops || status != 400) printf("a failure that must not be\nWIDE FAILED\n"), exit(1);
    longjmp(failed, 1);
}
static u64 rs;
static u64 rnd(u64 n) { rs ^= rs << 13, rs ^= rs >> 7, rs ^= rs << 17; return (rs >> 11) % n; }
static u8 *low, *high; // the readable page: low <= p < high
static i64 cases, faults, special, refused;
static u8 text[5000];
static const u8 *put(i64 n, bool front) { return memcpy(front ? low : high - n, text, (size_t)n); }

static void wrong(const char *what, const u8 *p, i64 n) {
    if (faults++ > 5) return;
    printf("WRONG %s:", what);
    for (i64 i = 0; i < n && i < 80; i++) printf(" %02x", p[i]);
    printf("\n");
}

static bool same(Buf *a, Buf *b) { return a->n == b->n && !memcmp(a->p, b->p, (size_t)a->n); }
static void json_one(const u8 *p, i64 n, bool stored) {
    Str s = {n, p};
    Buf got = {0}, want = {0}, key = {0};
    volatile bool no = false, want_no = false;
    stops = stored;
    if (setjmp(failed)) want_no = true;
    else jbuf_byte(&want, '"'), old_slow(&want, p, n, 0, stored);
    if (setjmp(failed)) no = true;
    else jbuf_str(&got, &s, stored);
    if (no != want_no || (!no && !same(&got, &want))) wrong("json", p, n);
    if (!no) {
        jbuf_key_flat(&key, &s, false, stored);
        jbuf_2(&want, ':', ' ');
        if (!same(&key, &want)) wrong("key", p, n);
    }
    special += want.n > n + 4, refused += no, cases++;
    clean();
}

static void csv_all(Str **cells, i64 n, i64 across) { // rows of `across` cells
    List row[8], *rows[8], all = {0};
    i64 k = 0;
    for (i64 i = 0; i < n && k < 8; i += across, k++) {
        memset(&row[k], 0, sizeof row[k]);
        row[k].len = row[k].cap = n - i < across ? n - i : across, row[k].esz = 8, row[k].kind = SCAN, row[k].data = (void *)(cells + i), rows[k] = &row[k];
    }
    all.len = all.cap = k, all.esz = 8, all.kind = SCAN, all.data = (void *)rows;
    Str *got = csv_text_(&all), *want = old_csv(&all);
    if (got->len != want->len || memcmp(got->p, want->p, (size_t)got->len)) wrong("csv", cells[0]->p, cells[0]->len);
    cases++;
    clean();
}
static void both(i64 n) {
    for (int front = 0; front < 2; front++) {
        const u8 *p = put(n, front);
        json_one(p, n, false), json_one(p, n, true);
        Str s = {n, p}, a = {1, (const u8 *)"a"}, *cells[] = {&s, &a, &s, &s};
        csv_all(cells, 4, 1 + (i64)rnd(4));
    }
}

static const char *pieces[] = {"\"", "\\", "\n", "\r", ",", "\t", "\x01", "\x1f", " ", "\x7f", "\x80", "\xbf", "\xc0", "\xc1", "\xc2", "\xff", "\xf5", "\xc3\xa9", "\xd0\x96", "\xd0\xb6",
    "\xe2\x82\xac", "\xe2\x80\xa8", "\xe2\x80\xa9", "\xe2\x80\xa7", "\xe2\x80", "\xe2", "\xe2\x81\xa8", "\xed\xa0\x80", "\xe0\x80\x80", "\xf0\x9f\x98\x80", "\xf0\x9f\x98", "\xf4\x90\x80\x80", "\xf0\x8f\xbf\xbf", "\xe0\x9f\xbf", "\xed\x9f\xbf", "\xf4\x8f\xbf\xbf", "\xf5\x80\x80\x80", "=", "-", "+1", "@", "'"};
enum { PIECES = sizeof pieces / sizeof *pieces };
static i64 random_text(i64 most) {
    i64 n = 0, end = (i64)rnd((u64)most + 1), way = (i64)rnd(6);
    while (n < end) {
        u64 r = rnd(100);
        if (way == 0 || (way == 1 && r < 90)) text[n++] = (u8)('a' + rnd(26));
        else if (way == 2) { memcpy(text + n, r < 12 ? " " : r < 15 ? "\n" : "\xd0\xb6", 2); n += r < 15 ? 1 : 2; }
        else if (way == 3 && r < 97) { memcpy(text + n, "\xe2\x82\xac", 3); n += 3; }
        else if (way == 4) text[n++] = (u8)rnd(256);
        else {
            const char *q = pieces[rnd(PIECES)];
            memcpy(text + n, q, strlen(q)), n += (i64)strlen(q);
        }
    }
    return end; // it may cut a character
}

int main(int argc, char **argv) {
    i64 n = argc > 1 ? atoll(argv[1]) : 300000, pg = sysconf(_SC_PAGESIZE);
    rs = (argc > 2 ? strtoull(argv[2], 0, 10) : 1) * 0x9E3779B97F4A7C15ull | 1;
    u8 *m = mmap(0, (size_t)pg * 3, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (m == MAP_FAILED || mprotect(m + pg, (size_t)pg, PROT_READ | PROT_WRITE)) abort();
    low = m + pg, high = low + pg;
    for (i64 len = 0; len <= 50; len++) // every byte at every place, in ASCII and among characters of two bytes
        for (i64 at = 0; at < (len ? len : 1); at++)
            for (int c = 0; c < 256; c++)
                for (int wide = 0; wide < 2; wide++) {
                    for (i64 i = 0; i < len; i++) text[i] = !wide ? 'x' : i & 1 ? 0xB6 : 0xD0;
                    if (len) text[at] = (u8)c;
                    both(len);
                    if (!len) c = 256, wide = 2;
                }
    for (i64 len = 1; len <= 70; len++) // every piece at every place
        for (i64 at = 0; at < len; at++)
            for (int k = 0; k < PIECES; k++)
                for (int wide = 0; wide < 2; wide++) { // also behind a character that has the rest looked at as UTF-8
                    memset(text, 'x', (size_t)len);
                    if (wide) memcpy(text, "\xd0\xb6", 2);
                    memcpy(text + at, pieces[k], strlen(pieces[k]));
                    both(len);
                }
    for (i64 len = 40; len < 73; len++) // a character that breaks off where the blocks end and the short way goes on; a line end moves the blocks
        for (i64 at = len - 20; at < len; at++)
            for (i64 line = 2; line < 18; line++)
                for (int k = 0; k < PIECES; k++) {
                    if ((u8)pieces[k][0] < 0xC2) continue;
                    memset(text, 'x', (size_t)len), memcpy(text, "\xd0\xb6", 2), text[line] = '\n';
                    memcpy(text + at, pieces[k], strlen(pieces[k]));
                    const u8 *p = put(len, false);
                    json_one(p, len, false), json_one(p, len, true);
                }
    for (int k = 0; k < PIECES; k++) // characters across the blocks move them; then one that is broken, and the end
        for (int kind = 0; kind < 4; kind++)
            for (i64 many = 12; many < 60; many += 1 + many / 24)
                for (i64 rest = 0; rest < 34; rest++) {
                    i64 len = 0;
                    for (i64 j = 0; j < many; j++, len += 3) memcpy(text + len, kind == 0 || (kind == 3 && j % 4) ? "\xe2\x82\xac" : kind == 1 ? "\xe2\x80\xa8" : "\xe2\x80\xa9", 3);
                    memcpy(text + len, pieces[k], strlen(pieces[k])), len += (i64)strlen(pieces[k]);
                    memset(text + len, 'x', (size_t)rest), len += rest;
                    const u8 *p = put(len, false);
                    json_one(p, len, false), json_one(p, len, true);
                }
    for (i64 len = 60; len < 560; len++) // what has to be written in another way comes when the output is nearly full
        for (i64 at = 0; at < 16; at++) // where the blocks begin
            for (int k = 0; k < 4; k++) {
                memset(text, 'x', (size_t)len), text[at] = (u8)"\"\"\x01\x01"[k], memset(text + 20, "\x01\"\n\""[k], 14 + (size_t)at), text[len] = (u8)"\"\x01\x01\""[k];
                both(len + 1);
            }
    for (i64 i = 0; i < n; i++) both(random_text(rnd(20) ? 100 : 4000));
    static u8 cell[4][256];
    for (i64 i = 0; i < n; i++) { // rows of different cells, also empty ones
        Str s[4], *cells[32];
        for (int k = 0; k < 4; k++) s[k].len = rnd(4) ? random_text(rnd(2) ? 6 : 40) : 0, s[k].p = memcpy(cell[k], text, 256);
        i64 many = (i64)rnd(33);
        for (i64 k = 0; k < many; k++) cells[k] = &s[rnd(4)];
        if (many) csv_all(cells, many, 1 + (i64)rnd(8));
    }
    printf("%lld comparisons, %lld with something escaped, %lld refused, %lld wrong\n", (long long)cases, (long long)special, (long long)refused, (long long)faults);
    faults += special < n || refused < n / 20; // else nothing was compared
    printf("%s\n", faults ? "WIDE FAILED" : "WIDE OK");
    return faults != 0;
}
