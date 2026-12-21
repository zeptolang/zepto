// html"..." as runtime/web.go makes it: escapeHTML (html.EscapeString of the valid UTF-8 text), joinHtml,
// and address, which looks at an address the way a browser does after html.UnescapeString.
#include "desc.h"
#include "entity.h"
#include "rt.h"
#include "strings.h"

// the value of a named reference: n characters in c (0x80 for any that is not ASCII); false if unknown
static bool entity(const u8 *name, i64 len, u8 c[2], int *n) {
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
        if (have == len && memcmp(cur, name, len) == 0) {
            c[0] = a, c[1] = b, *n = kind == 2 ? 2 : 1;
            return true;
        }
    }
    return false;
}

static void put_rune(Buf *b, i64 x) { // only what address() looks at: ASCII as it is, anything else as 0x80
    u8 c = x >= 0 && x < 0x80 ? (u8)x : 0x80;
    buf_add(b, &c, 1);
}

static bool alnum(u8 c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9'); }

// unescapeEntity of html/escape.go at s[0] == '&': appends the result, returns the bytes used
static i64 unescape_entity(const u8 *s, i64 n, Buf *out) {
    i64 i = 1;
    if (n <= 1) return buf_add(out, s, 1), 1;
    if (s[i] == '#') {
        if (n <= 3) return buf_add(out, s, 1), 1;
        i++;
        u8 c = s[i];
        bool hex = false;
        if (c == 'x' || c == 'X') hex = true, i++;
        u32 x = 0; // a rune of Go: it wraps around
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
        if (r >= 0x80 && r <= 0x9F) r = 0x2000; // the replacement table of Windows-1252: none is ASCII
        else if (r <= 0 || (r >= 0xD800 && r <= 0xDFFF) || r > 0x10FFFF) r = 0xFFFD;
        put_rune(out, r);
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
        if (entity(name, len, v, &k)) {
            buf_add(out, v, k);
            return i;
        }
        i64 maxLen = len - 1 > 6 ? 6 : len - 1;
        for (i64 j = maxLen; j > 1; j--)
            if (entity(name, j, v, &k) && k == 1) {
                buf_add(out, v, 1);
                return j + 1;
            }
    }
    buf_add(out, s, i);
    return i;
}

// address of runtime/web.go: "#" in place of an address a browser could run as code
Str *address(i64 list, Str *s) {
    Buf t = {0};
    for (i64 i = 0; i < s->len;) {
        if (s->p[i] == '&') {
            Buf d = {0};
            i += unescape_entity(s->p + i, s->len - i, &d);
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

// escapeHTML: html.EscapeString(strings.ToValidUTF8(s, "\uFFFD"))
Str *escapeHTML(Str *s) {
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

Str *joinHtml(List *l) {
    Buf b = {0};
    for (i64 i = 0; i < l->len; i++) buf_str(&b, ((Str **)l->data)[i]);
    return buf_done(&b);
}
