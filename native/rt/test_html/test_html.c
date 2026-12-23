// Exhaustive equivalence test for native/rt/html.c:
// Proves bit-for-bit identity of new entity(), unescape_entity_addr(), address(), escapeHTML(), joinHtml()
// against the original reference implementations across all 2,229 HTML5 entities, all prefixes/mutations,
// case variations, numeric entities, address edge cases (<=512 and >512 bytes), and UTF-8 / HTML escaping.
#define ZEPTO_RT_VISIBLE 1
#include "../rt.h"
#include "../desc.h"
#include "../strings.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Minimal allocator & Buf/Str shims for standalone C testing (with ASan/UBSan checking).
void *rt_alloc(u64 size, int kind) {
    (void)kind;
    void *p = calloc(1, size ? (size_t)size : 1);
    if (!p) abort();
    return p;
}

Str *str_buf(i64 len, u8 **p) {
    Str *s = rt_alloc(sizeof(Str) + (u64)len, ATOMIC);
    s->len = len;
    s->p = (u8 *)(s + 1);
    *p = (u8 *)(s + 1);
    return s;
}

Str *str_new(const u8 *p, i64 len) {
    u8 *q;
    Str *s = str_buf(len, &q);
    if (len > 0) memcpy(q, p, (size_t)len);
    return s;
}

void buf_add(Buf *b, const u8 *p, i64 n) {
    if (n <= 0) return;
    if (b->n + n > b->cap) {
        i64 cap = b->cap ? b->cap * 2 : 64;
        while (cap < b->n + n) cap *= 2;
        u8 *q = rt_alloc((u64)cap, ATOMIC);
        if (b->n) memcpy(q, b->p, (size_t)b->n);
        b->p = q, b->cap = cap;
    }
    memcpy(b->p + b->n, p, (size_t)n);
    b->n += n;
}

void buf_str(Buf *b, Str *s) { buf_add(b, s->p, s->len); }

void buf_c(Buf *b, const char *s) {
    i64 n = 0;
    while (s[n]) n++;
    buf_add(b, (const u8 *)s, n);
}

Str *buf_done(Buf *b) {
    Str *s = rt_alloc(sizeof(Str), SCAN);
    s->len = b->n;
    s->p = b->p ? b->p : (const u8 *)"";
    return s;
}

// Include the real implementation under test so static helpers are directly visible.
#include "../html.c"

// --- Exact original reference implementations ---

static bool entity_ref(const u8 *name, i64 len, u8 c[2], int *n) {
    u8 cur[64];
    i64 have = 0;
    const u8 *p = entity_names, *end = entity_names + sizeof entity_names;
    while (p < end) {
        i64 k = *p++;
        have = k;
        while (*p > 2) cur[have++] = *p++;
        u8 kind = *p++;
        u8 a = 0x80, b = 0;
        if (kind == 1) a = *p++;
        else if (kind == 2) a = p[0], b = p[1], p += 2;
        if (have == len && memcmp(cur, name, (size_t)len) == 0) {
            c[0] = a, c[1] = b, *n = kind == 2 ? 2 : 1;
            return true;
        }
    }
    return false;
}

static void put_rune_ref(Buf *b, i64 x) {
    u8 c = x >= 0 && x < 0x80 ? (u8)x : 0x80;
    buf_add(b, &c, 1);
}

static i64 unescape_entity_ref(const u8 *s, i64 n, Buf *out) {
    i64 i = 1;
    if (n <= 1) return buf_add(out, s, 1), 1;
    if (s[i] == '#') {
        if (n <= 3) return buf_add(out, s, 1), 1;
        i++;
        u8 c = s[i];
        bool hex = false;
        if (c == 'x' || c == 'X') hex = true, i++;
        u32 x = 0;
        while (i < n) {
            c = s[i++];
            if (hex) {
                if (c >= '0' && c <= '9') {
                    x = 16 * x + c - '0';
                    continue;
                } else if (c >= 'a' && c <= 'f') {
                    x = 16 * x + c - 'a' + 10;
                    continue;
                } else if (c >= 'A' && c <= 'F') {
                    x = 16 * x + c - 'A' + 10;
                    continue;
                }
            } else if (c >= '0' && c <= '9') {
                x = 10 * x + c - '0';
                continue;
            }
            if (c != ';') i--;
            break;
        }
        if (i <= 3) return buf_add(out, s, 1), 1;
        i32 r = (i32)x;
        if (r >= 0x80 && r <= 0x9F) r = 0x2000;
        else if (r <= 0 || (r >= 0xD800 && r <= 0xDFFF) || r > 0x10FFFF) r = 0xFFFD;
        put_rune_ref(out, r);
        return i;
    }
    while (i < n) {
        u8 c = s[i++];
        if (alnum(c)) continue;
        if (c != ';') i--;
        break;
    }
    const u8 *name = s + 1;
    i64 len = i - 1;
    u8 v[2];
    int k;
    if (len > 0) {
        if (entity_ref(name, len, v, &k)) {
            buf_add(out, v, k);
            return i;
        }
        i64 maxLen = len - 1 > 6 ? 6 : len - 1;
        for (i64 j = maxLen; j > 1; j--)
            if (entity_ref(name, j, v, &k) && k == 1) {
                buf_add(out, v, 1);
                return j + 1;
            }
    }
    buf_add(out, s, i);
    return i;
}

static Str *address_ref(i64 list, Str *s) {
    Buf t = {0};
    for (i64 i = 0; i < s->len;) {
        if (s->p[i] == '&') {
            Buf d = {0};
            i += unescape_entity_ref(s->p + i, s->len - i, &d);
            for (i64 k = 0; k < d.n; k++)
                if (d.p[k] > ' ' && d.p[k] != 0x7f) buf_add(&t, d.p + k, 1);
            continue;
        }
        if (s->p[i] > ' ' && s->p[i] != 0x7f) buf_add(&t, s->p + i, 1);
        i++;
    }
    for (i64 a = 0; a <= t.n;) {
        i64 e = a;
        while (e < t.n && !(list && t.p[e] == ';')) e++;
        i64 j = a;
        while (j < e && t.p[j] != ':' && t.p[j] != '/' && t.p[j] != '?' && t.p[j] != '#') j++;
        if (j < e && t.p[j] == ':') {
            u8 sch[8];
            i64 n = j - a;
            bool ok = n <= 6;
            for (i64 k = 0; ok && k < n; k++) sch[k] = t.p[a + k] >= 'A' && t.p[a + k] <= 'Z' ? t.p[a + k] + 32 : t.p[a + k];
            ok = ok && ((n == 4 && memcmp(sch, "http", 4) == 0) || (n == 5 && memcmp(sch, "https", 5) == 0) || (n == 6 && memcmp(sch, "mailto", 6) == 0) ||
                        (n == 3 && (memcmp(sch, "tel", 3) == 0 || memcmp(sch, "sms", 3) == 0)));
            if (!ok) return S("#");
        }
        a = e + 1;
    }
    return s;
}

static Str *escapeHTML_ref(Str *s) {
    Buf b = {0};
    bool bad = false;
    for (i64 i = 0; i < s->len;) {
        u8 c = s->p[i];
        if (c < 0x80) {
            bad = false;
            const char *r = c == '&' ? "&amp;" : c == '\'' ? "&#39;" : c == '<' ? "&lt;" : c == '>' ? "&gt;" : c == '"' ? "&#34;" : 0;
            if (r) buf_c(&b, r);
            else buf_add(&b, &c, 1);
            i++;
            continue;
        }
        i64 need = c < 0xC2 ? 0 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : c < 0xF5 ? 4 : 0;
        bool ok = need && i + need <= s->len;
        if (ok) {
            u8 lo = c == 0xE0 ? 0xA0 : c == 0xF0 ? 0x90 : 0x80, hi = c == 0xED ? 0x9F : c == 0xF4 ? 0x8F : 0xBF;
            ok = s->p[i + 1] >= lo && s->p[i + 1] <= hi;
            for (i64 k = 2; ok && k < need; k++) ok = s->p[i + k] >= 0x80 && s->p[i + k] <= 0xBF;
        }
        if (ok) {
            buf_add(&b, s->p + i, need);
            i += need;
            bad = false;
        } else {
            if (!bad) buf_c(&b, "\xEF\xBF\xBD");
            bad = true;
            i++;
        }
    }
    return buf_done(&b);
}

static u64 total_entity_checks, total_unesc_checks, total_addr_checks, total_esc_checks;

static void check_entity(const u8 *name, i64 len) {
    total_entity_checks++;
    u8 c1[2] = {0xAA, 0xBB}, c2[2] = {0xAA, 0xBB};
    int n1 = -1, n2 = -1;
    bool r1 = entity_ref(name, len, c1, &n1);
    bool r2 = entity(name, len, c2, &n2);
    if (r1 != r2 || (r1 && (n1 != n2 || c1[0] != c2[0] || c1[1] != c2[1]))) {
        fprintf(stderr, "ENTITY MISMATCH on '%.*s' (len=%lld): ref=(%d, n=%d, %02x %02x) new=(%d, n=%d, %02x %02x)\n",
                (int)len, (const char *)name, (long long)len, r1, n1, c1[0], c1[1], r2, n2, c2[0], c2[1]);
        exit(1);
    }
}

static void check_unesc(const u8 *s, i64 len) {
    total_unesc_checks++;
    Buf d = {0};
    i64 used_ref = unescape_entity_ref(s, len, &d);
    u8 ref_out[256];
    i64 ref_n = 0;
    for (i64 k = 0; k < d.n; k++)
        if (d.p[k] > ' ' && d.p[k] != 0x7f) ref_out[ref_n++] = d.p[k];

    u8 new_out[256];
    i64 new_n = 0;
    i64 used_new = unescape_entity_addr(s, len, new_out, &new_n);
    if (used_ref != used_new || ref_n != new_n || (ref_n && memcmp(ref_out, new_out, (size_t)ref_n) != 0)) {
        fprintf(stderr, "UNESC MISMATCH on '%.*s' (len=%lld): used ref=%lld new=%lld, out_n ref=%lld new=%lld\n",
                (int)len, (const char *)s, (long long)len, (long long)used_ref, (long long)used_new, (long long)ref_n, (long long)new_n);
        exit(1);
    }
}

static bool str_eq_raw(Str *a, Str *b) {
    return a->len == b->len && (a->len == 0 || memcmp(a->p, b->p, (size_t)a->len) == 0);
}

static void check_addr(const u8 *p, i64 n) {
    Str *s = str_new(p, n);
    for (i64 list = 0; list <= 1; list++) {
        total_addr_checks++;
        Str *r1 = address_ref(list, s);
        Str *r2 = address(list, s);
        if (!str_eq_raw(r1, r2)) {
            fprintf(stderr, "ADDR MISMATCH (list=%lld) on '%.*s': ref='%.*s' new='%.*s'\n",
                    (long long)list, (int)n, (const char *)p, (int)r1->len, (const char *)r1->p, (int)r2->len, (const char *)r2->p);
            exit(1);
        }
    }
}

static void check_esc(const u8 *p, i64 n) {
    total_esc_checks++;
    Str *s = str_new(p, n);
    Str *r1 = escapeHTML_ref(s);
    Str *r2 = escapeHTML(s);
    if (!str_eq_raw(r1, r2)) {
        fprintf(stderr, "ESC MISMATCH (len=%lld): ref_len=%lld new_len=%lld\n",
                (long long)n, (long long)r1->len, (long long)r2->len);
        exit(1);
    }
}

static u64 rng_s = 0x123456789abcdef0ULL;
static u64 rnd(void) {
    u64 x = rng_s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_s = x;
}

int main(void) {
    // 1. Walk all 2,229 entities from entity_names and test exact, prefixes, suffixes, mutations, and unescape.
    u8 cur[64];
    const u8 *p = entity_names, *end = entity_names + sizeof entity_names;
    int count = 0;
    while (p < end) {
        i64 k = *p++;
        i64 have = k;
        while (*p > 2) cur[have++] = *p++;
        u8 kind = *p++;
        if (kind == 1) p++;
        else if (kind == 2) p += 2;
        count++;

        // Exact entity
        check_entity(cur, have);

        // Every prefix 0..have-1
        for (i64 j = 0; j < have; j++) check_entity(cur, j);

        // Add/remove trailing ';'
        u8 mut[80];
        if (cur[have - 1] != ';') {
            memcpy(mut, cur, (size_t)have);
            mut[have] = ';';
            check_entity(mut, have + 1);
        }
        // Append extra chars
        const char *tails = "aZ0; ";
        for (int t = 0; tails[t]; t++) {
            memcpy(mut, cur, (size_t)have);
            mut[have] = (u8)tails[t];
            check_entity(mut, have + 1);
        }
        // Flip case of first byte, all bytes, and tweak first/second/last byte by +-1
        memcpy(mut, cur, (size_t)have);
        mut[0] ^= 0x20;
        check_entity(mut, have);
        for (i64 j = 0; j < have; j++)
            mut[j] = (cur[j] >= 'A' && cur[j] <= 'Z') ? (u8)(cur[j] + 32) : (cur[j] >= 'a' && cur[j] <= 'z') ? (u8)(cur[j] - 32) : cur[j];
        check_entity(mut, have);
        for (int pos = 0; pos < 3; pos++) {
            i64 idx = pos == 0 ? 0 : (pos == 1 ? 1 : have - 1);
            memcpy(mut, cur, (size_t)have);
            mut[idx] = (u8)(cur[idx] - 1);
            check_entity(mut, have);
            mut[idx] = (u8)(cur[idx] + 1);
            check_entity(mut, have);
        }

        // unescape_entity_addr with '&' + entity and '&' + entity + 'x' and '&' + prefix + 'x'
        u8 amp[80];
        amp[0] = '&';
        memcpy(amp + 1, cur, (size_t)have);
        check_unesc(amp, have + 1);
        amp[have + 1] = 'x';
        check_unesc(amp, have + 2);
        if (cur[have - 1] == ';') {
            amp[have] = 'x'; // replace ';' with 'x'
            check_unesc(amp, have + 1);
        }
    }
    if (count != ENTITY_COUNT) {
        fprintf(stderr, "Expected %d entities, walked %d\n", ENTITY_COUNT, count);
        return 1;
    }

    // 2. Exhaustive 1-char, 2-char, and 2-char + ';' over all [A-Za-z0-9;], plus boundary lengths.
    const char *alpha = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789;";
    int an = (int)strlen(alpha);
    for (int i = 0; i < an; i++) {
        u8 s1[1] = {(u8)alpha[i]};
        check_entity(s1, 1);
        for (int j = 0; j < an; j++) {
            u8 s2[3] = {(u8)alpha[i], (u8)alpha[j], ';'};
            check_entity(s2, 2);
            check_entity(s2, 3);
        }
    }
    u8 empty[1] = {0};
    check_entity(empty, 0);
    u8 long_name[40];
    memset(long_name, 'a', sizeof long_name);
    check_entity(long_name, 32);
    check_entity(long_name, 33);
    check_entity(long_name, 40);

    // 3. Specific edge cases for entity() and unescape_entity_addr().
    const char *unesc_cases[] = {
        "&", "&;", "&a", "&a;", "&lt", "&lt;", "&LT", "&LT;", "&gt", "&gt;", "&GT", "&GT;",
        "&amp", "&amp;", "&AMP", "&AMP;", "&quot", "&quot;", "&QUOT", "&QUOT;",
        "&apos", "&apos;", "&APOS;", "&nbsp", "&nbsp;", "&colon;", "&colon", "&Tab;", "&NewLine;",
        "&fjlig;", "&bne;", "&foo;", "&foo=bar", "&page=3", "&notit;", "&notit", "&not;", "&notin;",
        "&#", "&#;", "&#0;", "&#1;", "&#9;", "&#10;", "&#32;", "&#33;", "&#34;", "&#39;", "&#58;", "&#58",
        "&#106;", "&#127;", "&#128;", "&#159;", "&#160;", "&#55296;", "&#57343;", "&#1114111;", "&#1114112;",
        "&#x;", "&#x0;", "&#x3a;", "&#X3A;", "&#x6a;", "&#x80;", "&#x9f;", "&#x7f;", "&#x20;", "&#x21;",
        "&#x10ffff;", "&#x110000;", "&#99999999999999999999;", "&#xffffffffffffffff;",
    };
    for (size_t i = 0; i < sizeof unesc_cases / sizeof unesc_cases[0]; i++) {
        check_unesc((const u8 *)unesc_cases[i], (i64)strlen(unesc_cases[i]));
    }

    // 4. address() tests: short, long (>512 bytes), SVG lists, schemes, entities, control chars.
    const char *addr_cases[] = {
        "", "/", "/ok", "hello&lt;b&gt;world", "/p/hello&lt;b&gt;world",
        "hello&lt;b&gt;world/x?hello&lt;b&gt;world#hello&lt;b&gt;world",
        "https://site/hello&lt;b&gt;world", "javascript:alert(1)", " javascript:alert(1)",
        "&#106;javascript:alert(1)", "&#106;avascript:alert(1)", "j&#x61;vascript:alert(1)",
        "java&colon;alert(1)", "java&#58;alert(1)", "java&#x3a;alert(1)", "java\tscript:alert(1)",
        "java\nscript:alert(1)", "java\x7fscript:alert(1)", "HTTP://ok", "https://ok",
        "mailto:a@b", "tel:123", "sms:123", "ftp:123", "data:text/html,hi", "vbscript:x",
        "test&amp;amp;/ok;test&amp;amp", "http://a;javascript:x;/ok", "/a?x=1&y=2&foo=bar",
        "https://example.com/a?x=1&lt=2&gt=3&amp=4&apos=5", "foo&colon;bar", "/foo&colon;bar",
        "?foo&colon;bar", "#foo&colon;bar", "a:b", ":foo", "   https://a  ",
    };
    for (size_t i = 0; i < sizeof addr_cases / sizeof addr_cases[0]; i++) {
        check_addr((const u8 *)addr_cases[i], (i64)strlen(addr_cases[i]));
    }
    // >512 byte address tests (triggers heap fallback in address())
    u8 big_url[700];
    memset(big_url, 'a', 600);
    memcpy(big_url, "https://", 8);
    memcpy(big_url + 590, "&lt;x&gt;", 9);
    check_addr(big_url, 600);
    memcpy(big_url, "java&colon;", 11);
    check_addr(big_url, 600);
    memcpy(big_url, "https://a;java&#58;x", 20);
    check_addr(big_url, 600);

    // Random address fuzz (2,000 inputs)
    const char *addr_pool = "abcdehjklmorstuv:&;#x0123456789/? \t\n\x7f";
    int apn = (int)strlen(addr_pool);
    for (int t = 0; t < 2000; t++) {
        i64 len = (i64)(rnd() % 80);
        u8 buf[80];
        for (i64 i = 0; i < len; i++) buf[i] = (u8)addr_pool[rnd() % (u64)apn];
        check_addr(buf, len);
    }

    // 5. escapeHTML() tests: all single bytes, boundary lengths around 48, valid/invalid UTF-8, fuzz.
    check_esc((const u8 *)"", 0);
    for (int b = 0; b < 256; b++) {
        u8 one[1] = {(u8)b};
        check_esc(one, 1);
    }
    const char *esc_cases[] = {
        "item", "hello<b>world", "a&b'c<d>e\"f", "javascript:alert(1)",
        "\xC2\xA0", "\xE2\x82\xAC", "\xF0\x9F\x98\x80",           // valid 2,3,4-byte UTF-8
        "\xC0\xAF", "\xC1\xBF", "\xE0\x80\xAF", "\xED\xA0\x80",   // invalid/overlong/surrogate
        "\xF0\x80\x80\x80", "\xF4\x90\x80\x80", "\xF5\x80\x80\x80",
        "\xFF\xFE\xFD<tag>\x80\x81&\xE2\x82\"ok\xF0\x9F\x98",     // mixed consecutive invalid + specials
    };
    for (size_t i = 0; i < sizeof esc_cases / sizeof esc_cases[0]; i++) {
        check_esc((const u8 *)esc_cases[i], (i64)strlen(esc_cases[i]));
    }
    // Boundary lengths 46..52 with specials and UTF-8
    for (i64 len = 46; len <= 52; len++) {
        u8 buf[64];
        memset(buf, '<', (size_t)len);
        check_esc(buf, len);
        memset(buf, 'a', (size_t)len);
        check_esc(buf, len);
        buf[len - 1] = '&';
        check_esc(buf, len);
        buf[len - 1] = 0xFF;
        check_esc(buf, len);
    }
    // 5,000 random fuzz inputs for escapeHTML (lengths 0..120, arbitrary bytes including UTF-8 & specials)
    for (int t = 0; t < 5000; t++) {
        i64 len = (i64)(rnd() % 120);
        u8 buf[120];
        for (i64 i = 0; i < len; i++) {
            u64 r = rnd();
            if ((r & 3) == 0) buf[i] = (u8)("abc&'<>\" "[((r >> 2) % 9)]);
            else if ((r & 3) == 1) buf[i] = (u8)(0x80 + ((r >> 2) & 0x7F));
            else buf[i] = (u8)((r >> 2) & 0xFF);
        }
        check_esc(buf, len);
    }

    // Eight bytes are looked at at a time: every byte at every place of texts of 1 to 24, alone and with a neighbour that has one bit less or more
    for (i64 len = 1; len <= 24; len++)
        for (i64 at = 0; at < len; at++)
            for (int c = 0; c < 256; c++) {
                u8 buf[24];
                memset(buf, 'a', sizeof buf);
                buf[at] = (u8)c;
                check_esc(buf, len);
                if (at + 1 < len) buf[at + 1] = (u8)(c ^ 1 << (len & 7)), check_esc(buf, len);
            }
    // Long texts, mostly plain, around the size that fits on the stack (320 of 640) and with much to escape
    for (int t = 0; t < 20000; t++) {
        static const char *const some[] = {"&", "'", "<", ">", "\"", "\xC3\xA4", "\xE2\x82\xAC", "\xF0\x9F\x98\x80", "\xFF", "\xE2\x82", "%", "=", "!", "\x7f"};
        u8 buf[1500];
        i64 len = 0, want = t % 2 ? 300 + (i64)(rnd() % 40) : (i64)(rnd() % 1400), rare = 1 + (i64)(rnd() % 30);
        while (len < want) {
            const char *x = rnd() % (u64)rare ? "b" : some[rnd() % (sizeof some / sizeof some[0])];
            while (*x) buf[len++] = (u8)*x++;
        }
        check_esc(buf, len);
    }

    // 6. joinHtml() basic check
    Str *parts[3] = {S("<li>"), S("ok"), S("</li>")};
    List l0 = {0, 0, 0, 8, SCAN};
    List l1 = {1, 1, parts, 8, SCAN};
    List l3 = {3, 3, parts, 8, SCAN};
    if (!str_eq_raw(joinHtml(&l0), S("")) || !str_eq_raw(joinHtml(&l1), S("<li>")) || !str_eq_raw(joinHtml(&l3), S("<li>ok</li>"))) {
        fprintf(stderr, "joinHtml mismatch\n");
        return 1;
    }

    printf("HTML OK (entity=%llu, unesc=%llu, addr=%llu, esc=%llu)\n",
           (unsigned long long)total_entity_checks, (unsigned long long)total_unesc_checks,
           (unsigned long long)total_addr_checks, (unsigned long long)total_esc_checks);
    return 0;
}
