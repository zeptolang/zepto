// Time, dates, CSV, sha256, quote_url and random_token: built-ins that need no routes.
// Dates follow Go's time package: the proleptic Gregorian calendar, UTC, and time.Unix's
// arithmetic, which wraps around for huge numbers.
#include "desc.h"
#include "password.h"
#include "record.h"
#include "rt.h"
#include "simd.h"
#include "strings.h"
#include "sys.h"
#include "wait.h"
#include "workers.h"

List *list_new(i64 len, i64 esz, int kind);
void list_push(List *l, u64 word);
i64 rt_parse_float(const u8 *s, i64 n, f64 *out);

// --- the clock ---

// The time of day in seconds and nanoseconds since 1970 (Go's time.Now, without the monotonic part).
static void wall(i64 *sec, i64 *nsec) {
    if (rt_os == 0) {
        i64 ts[2];
        rt_clock_linux(0, ts); // CLOCK_REALTIME
        *sec = ts[0], *nsec = ts[1];
        return;
    }
    // macOS: gettimeofday may return the seconds and the microseconds in registers
    i64 tv[2] = {0, 0};
    i64 us, s = sys_darwin_pair(116, (i64)tv, 0, 0, &us);
    if (tv[0] == 0 && s != 0) tv[0] = s, tv[1] = us; // the kernel did not fill the struct
    *sec = tv[0], *nsec = tv[1] * 1000;
}

i64 wall_ms(void) {
    i64 s, ns;
    wall(&s, &ns);
    return s * 1000 + ns / 1000000;
}

i64 now_(void) {
    i64 s, ns;
    clock_before();
    wall(&s, &ns);
    clock_told(s * 1000, s * 1000 + 999);
    if (rec_run) rec_time(&s, &ns);
    return s;
}

i64 now_ms_(void) {
    i64 s, ns;
    clock_before();
    wall(&s, &ns);
    i64 ms = s * 1000 + ns / 1000000;
    clock_told(ms, ms);
    if (rec_run) rec_time(&s, &ns), ms = s * 1000 + ns / 1000000;
    return ms;
}

// --- the calendar ---

static i64 floordiv(i64 a, i64 b) { return a / b - (a % b != 0 && (a < 0) != (b < 0)); }

// Days since 1970-01-01 of a date, and back (Howard Hinnant's algorithms).
static i64 days_from_civil(i64 y, i64 m, i64 d) {
    y -= m <= 2;
    i64 era = floordiv(y, 400);
    i64 yoe = y - era * 400;
    i64 doy = (153 * (m > 2 ? m - 3 : m + 9) + 2) / 5 + d - 1;
    i64 doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    return era * 146097 + doe - 719468;
}

static void civil_from_days(i64 z, i64 *y, i64 *m, i64 *d) {
    z += 719468;
    i64 era = floordiv(z, 146097);
    i64 doe = z - era * 146097;
    i64 yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    i64 doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    i64 mp = (5 * doy + 2) / 153;
    *d = doy - (153 * mp + 2) / 5 + 1;
    *m = mp < 10 ? mp + 3 : mp - 9;
    *y = yoe + era * 400 + (*m <= 2);
}

static bool leap(i64 y) { return (y % 4 == 0 && y % 100 != 0) || y % 400 == 0; }

static i64 days_in(i64 y, i64 m) {
    static const u8 n[12] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
    return m == 2 && leap(y) ? 29 : n[m - 1];
}

// The year, month, ... of a Unix time as time.Unix(s, 0).UTC() gives them: the seconds are taken
// relative to Go's absolute zero instant (March 1 of -292277022400) with wrapping arithmetic.
#define ABS_DAYS ((i64)292277022400 * 365 + (i64)292277022400 / 4 - (i64)292277022400 / 100 + (i64)292277022400 / 400 + 306)
#define UNIX_TO_ABS ((i64)62135596800 + ABS_DAYS * 86400)

static void unix_split(i64 s, i64 *y, i64 *mo, i64 *d, i64 *h, i64 *mi, i64 *sec) {
    u64 abs = (u64)s + (u64)UNIX_TO_ABS;
    u64 days = abs / 86400, rest = abs % 86400;
    u64 epoch = (u64)UNIX_TO_ABS / 86400; // the absolute day of 1970-01-01
    civil_from_days((i64)(days - epoch), y, mo, d);
    *h = (i64)rest / 3600, *mi = (i64)rest / 60 % 60, *sec = (i64)rest % 60;
}

static void put_num(Buf *b, i64 v, i64 width) { // Go's appendInt: a sign, then at least width digits
    char t[24];
    u64 u = v < 0 ? 0 - (u64)v : (u64)v;
    i64 n = 0;
    do t[n++] = (char)('0' + u % 10), u /= 10;
    while (u);
    if (v < 0) buf_c(b, "-");
    for (i64 i = n; i < width; i++) buf_c(b, "0");
    while (n > 0) buf_add(b, (const u8 *)&t[--n], 1);
}

static u8 *pair(u8 *q, i64 v, u8 after) {
    q[0] = (u8)('0' + v / 10), q[1] = (u8)('0' + v % 10), q[2] = after;
    return q + 3;
}

Str *iso_time_(i64 s) {
    i64 y, mo, d, h, mi, sec;
    unix_split(s, &y, &mo, &d, &h, &mi, &sec);
    if (__builtin_expect(y >= 0 && y <= 9999, 1)) {
        u8 *q, t[24];
        pair(t, y / 100, 0), pair(t + 2, y % 100, '-');
        pair(pair(pair(pair(pair(t + 5, mo, '-'), d, 'T'), h, ':'), mi, ':'), sec, 'Z');
        Str *r = str_buf(20, &q);
        memcpy(q, t, 20);
        return r;
    }
    Buf b = {0};
    put_num(&b, y, 4);
    buf_c(&b, "-");
    put_num(&b, mo, 2);
    buf_c(&b, "-");
    put_num(&b, d, 2);
    buf_c(&b, "T");
    put_num(&b, h, 2);
    buf_c(&b, ":");
    put_num(&b, mi, 2);
    buf_c(&b, ":");
    put_num(&b, sec, 2);
    buf_c(&b, "Z");
    return buf_done(&b);
}

static Str *date_text(i64 y, i64 m, i64 d) {
    Buf b = {0};
    put_num(&b, y, 4);
    buf_c(&b, "-");
    put_num(&b, m, 2);
    buf_c(&b, "-");
    put_num(&b, d, 2);
    return buf_done(&b);
}

// The Date header of net/http: "Sun, 20 Dec 2026 13:24:03 GMT". The clock is asked again when the second has ended.
Str *rt_http_date(void) {
    static const char days[] = "ThuFriSatSunMonTueWed", months[] = "JanFebMarAprMayJunJulAugSepOctNovDec";
    static bool cached;
    static i64 cached_s;
    static Str cached_str;
    static u8 cached_buf[48];
    static i64 cached_until;
    if (cached && !rec_on && rt_now() < cached_until) return &cached_str;
    i64 s, ns;
    wall(&s, &ns);
    cached_until = rt_now() + 1000000000 - ns;
    if (rec_on) rec_date(&s);
    if (__builtin_expect(cached && s == cached_s, 1)) return &cached_str;
    i64 y, mo, d, h, mi, sec;
    unix_split(s, &y, &mo, &d, &h, &mi, &sec);
    i64 wd = floordiv(s, 86400) % 7;
    if (wd < 0) wd += 7;
    if (__builtin_expect(y >= 0 && y <= 9999, 1)) {
        u8 *q = cached_buf;
        q[0] = (u8)days[3 * wd], q[1] = (u8)days[3 * wd + 1], q[2] = (u8)days[3 * wd + 2];
        q[3] = ',', q[4] = ' ';
        q[5] = (u8)('0' + d / 10), q[6] = (u8)('0' + d % 10);
        q[7] = ' ';
        q[8] = (u8)months[3 * (mo - 1)], q[9] = (u8)months[3 * (mo - 1) + 1], q[10] = (u8)months[3 * (mo - 1) + 2];
        q[11] = ' ';
        q[12] = (u8)('0' + y / 1000), q[13] = (u8)('0' + y / 100 % 10), q[14] = (u8)('0' + y / 10 % 10), q[15] = (u8)('0' + y % 10);
        q[16] = ' ';
        q[17] = (u8)('0' + h / 10), q[18] = (u8)('0' + h % 10);
        q[19] = ':';
        q[20] = (u8)('0' + mi / 10), q[21] = (u8)('0' + mi % 10);
        q[22] = ':';
        q[23] = (u8)('0' + sec / 10), q[24] = (u8)('0' + sec % 10);
        q[25] = ' ', q[26] = 'G', q[27] = 'M', q[28] = 'T';
        cached_str.len = 29;
        cached_str.p = cached_buf;
        cached_s = s;
        cached = true;
        return &cached_str;
    }
    Buf b = {0};
    buf_add(&b, (const u8 *)days + 3 * wd, 3);
    buf_c(&b, ", ");
    put_num(&b, d, 2);
    buf_c(&b, " ");
    buf_add(&b, (const u8 *)months + 3 * (mo - 1), 3);
    buf_c(&b, " ");
    put_num(&b, y, 4);
    buf_c(&b, " ");
    put_num(&b, h, 2);
    buf_c(&b, ":");
    put_num(&b, mi, 2);
    buf_c(&b, ":");
    put_num(&b, sec, 2);
    buf_c(&b, " GMT");
    return buf_done(&b);
}

Str *today_(void) {
    i64 s, ns, y, mo, d, h, mi, sec;
    clock_before();
    wall(&s, &ns);
    i64 from = floordiv(s, 86400) * 86400, len = 86400;
#ifdef ZEPTO_RUNTIME_TESTS
    if (test_switch(S("ZEPTO_TEST_DAY"))) from = s, len = 1, s = s % 1000000 * 86400; // each second is another day
#endif
    clock_told(from * 1000, (from + len) * 1000 - 1);
    if (rec_run) rec_time(&s, &ns);
    unix_split(s, &y, &mo, &d, &h, &mi, &sec);
    return date_text(y, mo, d);
}

static bool year4(const u8 *p, i64 *y) { // stdLongYear: four digits
    i64 v = 0;
    for (i64 i = 0; i < 4; i++) {
        if (p[i] < '0' || p[i] > '9') return false;
        v = v * 10 + (p[i] - '0');
    }
    *y = v;
    return true;
}

static bool two(const u8 *p, i64 *v) {
    if (p[0] < '0' || p[0] > '9' || p[1] < '0' || p[1] > '9') return false;
    *v = (p[0] - '0') * 10 + (p[1] - '0');
    return true;
}

typedef struct {
    i64 y, m, d, h, mi, s;
} When;

// parse_time reads a date 2026-05-01, or a time 2026-05-01T12:30 with optional seconds and Z.
static bool parse_time(Str *str, bool datetime, When *w) {
    const u8 *p = str->p;
    i64 n = str->len;
    if (datetime && n > 0 && p[n - 1] == 'Z') n--;
    i64 want = !datetime ? 10 : n == 19 ? 19 : 16;
    if (n != want) return false;
    *w = (When){0, 0, 0, 0, 0, 0};
    if (!year4(p, &w->y) || p[4] != '-' || !two(p + 5, &w->m) || p[7] != '-' || !two(p + 8, &w->d)) return false;
    if (w->m < 1 || w->m > 12) return false;
    if (datetime) {
        if (p[10] != 'T' || !two(p + 11, &w->h) || p[13] != ':' || !two(p + 14, &w->mi)) return false;
        if (w->h > 23 || w->mi > 59) return false;
        if (n == 19 && (p[16] != ':' || !two(p + 17, &w->s) || w->s > 59)) return false;
    }
    if (w->d < 1 || w->d > days_in(w->y, w->m)) return false;
    return w->y >= 1;
}

i64 rt_is_time(Str *s, i64 datetime) {
    When w;
    return parse_time(s, datetime != 0, &w);
}

_Noreturn void failStatus(i64 status, Str *msg);

// The text comes from a request most often, so a route answers 400 and says what is wrong.
static When must_time(Str *s) {
    When w;
    if (parse_time(s, false, &w) || parse_time(s, true, &w)) return w;
    failStatus(400, rt_sprintf("not a date or time: %s", quote(s)));
}

static i64 day_of(When w) { return days_from_civil(w.y, w.m, w.d); }

i64 unix_time_(Str *s) {
    When w = must_time(s);
    return day_of(w) * 86400 + w.h * 3600 + w.mi * 60 + w.s;
}

i64 weekday_(Str *s) { // Monday is 0
    i64 r = (day_of(must_time(s)) + 3) % 7;
    return r < 0 ? r + 7 : r;
}

static Str *head10(Str *s) { return str_new(s->p, s->len < 10 ? s->len : 10); }

// int(b.Sub(a).Hours() / 24), with Sub's limit of ±2^63 nanoseconds
i64 days_between_(Str *a, Str *b) {
    When wb = must_time(head10(b)), wa = must_time(head10(a));
    i64 days = day_of(wb) - day_of(wa), ns;
    if (__builtin_mul_overflow(days, (i64)86400000000000, &ns)) ns = days < 0 ? (i64)((u64)1 << 63) : (i64)(((u64)1 << 63) - 1);
    i64 hour = ns / 3600000000000, rest = ns % 3600000000000;
    f64 hours = (f64)hour + (f64)rest / (60 * 60 * 1e9);
    return (i64)(hours / 24);
}

// add_days_ keeps the time of day if there is one.
Str *add_days_(Str *s, i64 n) {
    When w = must_time(s);
    if (n > 4000000 || n < -4000000) failStatus(400, S("the date is out of range"));
    i64 y, m, d;
    civil_from_days(day_of(w) + n, &y, &m, &d);
    if (y < 1 || y > 9999) failStatus(400, S("the date is out of range"));
    return rt_cat(date_text(y, m, d), str_new(s->p + 10, s->len - 10));
}

// --- CSV ---

// csv_rows_ never fails: a quote that is not closed ends with the text.
List *csv_rows_(Str *str) {
    List *rows = list_new(0, 8, SCAN);
    const u8 *s = str->p;
    i64 n = str->len, i = 0;
    if (n >= 3 && s[0] == 0xEF && s[1] == 0xBB && s[2] == 0xBF) i = 3; // a byte order mark
    while (i < n) {
        List *row = list_new(0, 8, SCAN);
        for (;;) {
            Buf b = {0};
            if (i < n && s[i] == '"') {
                for (i++; i < n; i++) {
                    if (s[i] == '"') {
                        if (i + 1 < n && s[i + 1] == '"') {
                            i++;
                        } else {
                            i++;
                            break;
                        }
                    }
                    buf_add(&b, s + i, 1);
                }
            }
            while (i < n && s[i] != ',' && s[i] != '\n' && s[i] != '\r') buf_add(&b, s + i++, 1);
            list_push(row, (u64)buf_done(&b));
            if (i >= n || s[i] != ',') break;
            i++;
        }
        if (i < n && s[i] == '\r') i++;
        if (i < n && s[i] == '\n') i++;
        list_push(rows, (u64)row);
    }
    return rows;
}

// is_float tells whether ParseFloat of Go accepts the text without white space around it (inf is a number), but no _ x X p P.
static bool is_float(Str *c) {
    Str *t = str_strip(c);
    f64 f;
    if (rt_parse_float(t->p, t->len, &f) == 2) return false;
    for (i64 i = 0; i < t->len; i++)
        if (t->p[i] == '_' || t->p[i] == 'x' || t->p[i] == 'X' || t->p[i] == 'p' || t->p[i] == 'P') return false;
    return true;
}

static __attribute__((noinline, cold)) void csv_grow(Buf *b, i64 n) {
    i64 cap = b->cap ? b->cap * 2 : 256;
    while (cap < b->n + n) cap *= 2;
    u8 *q = rt_alloc((u64)cap, ATOMIC);
    if (b->n) memcpy(q, b->p, (size_t)b->n);
    if (b->cap) rt_free(b->p, (u64)b->cap);
    b->p = q, b->cap = cap;
}
static inline u8 *csv_room(Buf *b, i64 n) { // the end of the text, with room for n bytes behind it
    if (b->cap - b->n < n) csv_grow(b, n);
    return b->p + b->n;
}

// Copies the cell to d and tells whether it needs quotes. 16 bytes at a time, so d has room for 15 more than there are.
static bool csv_copy(u8 *d, const u8 *p, i64 n) {
    v16 any = v_all(0);
    u64 last = 0;
    for (i64 i = 0; i < n; i += 16) {
        v16 x = n - i >= 16 ? v_load(p + i) : v_load_part(p + i, n - i);
        v16 y = v_or(v_or(v_eq(x, v_all(',')), v_eq(x, v_all('"'))), v_or(v_eq(x, v_all('\r')), v_eq(x, v_all('\n'))));
        v_store(d + i, x);
        if (n - i >= 16) any = v_or(any, y);
        else last = v_mask(y) & v_first(n - i);
    }
    return last || v_any(any);
}

static void csv_quoted(Buf *b, const u8 *p, i64 n) {
    *csv_room(b, 1) = '"', b->n++;
    for (i64 i = 0; i < n;) {
        i64 left = n - i, k = left < 16 ? left : 16;
        u8 *d = csv_room(b, 16 + 1);
        v16 x = left >= 16 ? v_load(p + i) : v_load_part(p + i, left);
        u64 m = v_mask(v_eq(x, v_all('"'))) & v_first(k);
        v_store(d, x);
        if (m) k = v_at(m) + 1, d[k] = '"', b->n++; // twice
        b->n += k, i += k;
    }
    *csv_room(b, 1) = '"', b->n++;
}

// csv_text_ puts ' before cells that a spreadsheet would take for a formula. Numbers stay.
Str *csv_text_(List *rows) {
    Buf b = {0};
    for (i64 r = 0; r < rows->len; r++) {
        List *row = ((List **)rows->data)[r];
        for (i64 i = 0; i < row->len; i++) {
            Str *c = ((Str **)row->data)[i];
            if (c->len > 0 && (c->p[0] == '=' || c->p[0] == '+' || c->p[0] == '-' || c->p[0] == '@' || c->p[0] == '\t' || c->p[0] == '\r') && !is_float(c))
                c = rt_cat(S("'"), c);
            u8 *d = csv_room(&b, c->len + 16);
            if (i > 0) *d++ = ',', b.n++;
            if (csv_copy(d, c->p, c->len)) csv_quoted(&b, c->p, c->len);
            else b.n += c->len;
        }
        u8 *d = csv_room(&b, 2);
        d[0] = '\r', d[1] = '\n', b.n += 2;
    }
    return buf_done(&b);
}

// --- sha256, quote_url, random_token ---

static u32 ror(u32 x, int n) { return x >> n | x << (32 - n); }

static void sha_block(u32 *h, const u8 *p) {
    static const u32 k[64] = {
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be,
        0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa,
        0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85,
        0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
        0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f,
        0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
    u32 w[64];
    for (int i = 0; i < 16; i++) w[i] = (u32)p[4 * i] << 24 | (u32)p[4 * i + 1] << 16 | (u32)p[4 * i + 2] << 8 | p[4 * i + 3];
    for (int i = 16; i < 64; i++) {
        u32 s0 = ror(w[i - 15], 7) ^ ror(w[i - 15], 18) ^ (w[i - 15] >> 3);
        u32 s1 = ror(w[i - 2], 17) ^ ror(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    u32 a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; i++) {
        u32 t1 = hh + (ror(e, 6) ^ ror(e, 11) ^ ror(e, 25)) + ((e & f) ^ (~e & g)) + k[i] + w[i];
        u32 t2 = (ror(a, 2) ^ ror(a, 13) ^ ror(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
        hh = g, g = f, f = e, e = d + t1, d = c, c = b, b = a, a = t1 + t2;
    }
    h[0] += a, h[1] += b, h[2] += c, h[3] += d, h[4] += e, h[5] += f, h[6] += g, h[7] += hh;
}

Str *sha256_(Str *s) {
    Str *known = rec_run ? rec_sha(s, 0) : 0;
    if (known) return known;
    u32 h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    i64 n = s->len, i = 0;
    for (; i + 64 <= n; i += 64) sha_block(h, s->p + i);
    u8 last[128] = {0};
    i64 r = n - i;
    memcpy(last, s->p + i, r);
    last[r] = 0x80;
    i64 len = r < 56 ? 64 : 128;
    u64 bits = (u64)n * 8;
    for (int k = 0; k < 8; k++) last[len - 1 - k] = (u8)(bits >> (8 * k));
    sha_block(h, last);
    if (len == 128) sha_block(h, last + 64);
    static const char hx[] = "0123456789abcdef";
    u8 *q;
    Str *out = str_buf(64, &q);
    for (int k = 0; k < 32; k++) {
        u8 byte = (u8)(h[k / 4] >> (24 - 8 * (k % 4)));
        q[2 * k] = (u8)hx[byte >> 4], q[2 * k + 1] = (u8)hx[byte & 15];
    }
    if (rec_run) rec_sha(s, out);
    return out;
}

// url.QueryEscape, with %20 for a space
Str *quote_url_(Str *s) {
    static const char hx[] = "0123456789ABCDEF";
    Buf b = {0};
    for (i64 i = 0; i < s->len; i++) {
        u8 c = s->p[i];
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '-' || c == '_' || c == '.' || c == '~') {
            buf_add(&b, &c, 1);
            continue;
        }
        u8 e[3] = {'%', (u8)hx[c >> 4], (u8)hx[c & 15]};
        buf_add(&b, e, 3);
    }
    return buf_done(&b);
}

void random_bytes(u8 *p, i64 n) {
    while (n > 0) {
        i64 k = n > 256 ? 256 : n, r;
        if (rt_os == 0) r = sys_call(278, 0, (i64)p, k, 0, 0, 0, 0); // getrandom
        else r = sys_call(0, 500, (i64)p, k, 0, 0, 0, 0) == 0 ? k : -1; // getentropy
        if (r == -4) continue;
        if (r <= 0) failc("random_token: the system gives no random numbers");
        p += r, n -= r;
    }
}

Str *random_token_(i64 n) {
    static const char letters[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789";
    if (n < 0) failf("makeslice: cap out of range");
    Str *known = rec_run ? rec_token(n) : 0;
    if (known) return known;
    u8 *q;
    Str *out = pw_token(n);
    if (out) {
        if (rec_run) rec_text(REC_TOKEN, out); // (the run before this one, which had made it, does not count)
        return out;
    }
    out = str_buf(n, &q);
    u8 b[64];
    for (i64 len = 0; len < n;) {
        random_bytes(b, 64);
        for (int i = 0; i < 64; i++)
            if (b[i] < 248 && len < n) q[len++] = (u8)letters[b[i] % 62]; // 248 = 4 * 62: every letter is equally likely
    }
    pw_keep_token(out);
    if (rec_run) rec_text(REC_TOKEN, out);
    return out;
}
