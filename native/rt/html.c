// html"..." as runtime/web.go makes it: escapeHTML (html.EscapeString of the valid UTF-8 text), joinHtml,
// and address, which looks at an address the way a browser does after html.UnescapeString.
#include "desc.h"
#include "entity.h"
#include "rt.h"
#include "strings.h"

// Lazy-built 52-bucket [A-Za-z] offsets into entity_names (zero static relocations).
// Because entity_names is strictly sorted in ascending ASCII order and every entity starts
// with [A-Za-z], the first entry of every bucket always has shared-prefix length k == 0.
static u16 entity_off[53];

static inline int entity_bucket(u8 c) {
    if (c >= 'A' && c <= 'Z') return (int)(c - 'A');
    if (c >= 'a' && c <= 'z') return (int)(c - 'a') + 26;
    return -1;
}

static void entity_init(void) {
    u8 cur[64];
    const u8 *p = entity_names, *end = entity_names + sizeof entity_names;
    int last_b = -1;
    while (p < end) {
        u16 off = (u16)(p - entity_names);
        i64 k = *p++;
        i64 have = k;
        while (*p > 2) cur[have++] = *p++;
        u8 kind = *p++;
        if (kind == 1) p++;
        else if (kind == 2) p += 2;
        int b = entity_bucket(cur[0]);
        if (b != last_b) {
            for (int j = last_b + 1; j <= b; j++) entity_off[j] = off;
            last_b = b;
        }
    }
    for (int j = last_b + 1; j <= 52; j++) entity_off[j] = (u16)(sizeof entity_names);
}

// the value of a named reference: n characters in c (0x80 for any that is not ASCII); false if unknown
static bool entity(const u8 *name, i64 len, u8 c[2], int *n) {
    if (len < 2 || len > 32) return false;
    if (len <= 5) {
        u8 c0 = name[0], c1 = name[1];
        if (len == 2) {
            if (c1 == 't' && (c0 == 'l' || c0 == 'g')) { c[0] = c0 == 'l' ? '<' : '>', c[1] = 0, *n = 1; return true; }
            if (c1 == 'T' && (c0 == 'L' || c0 == 'G')) { c[0] = c0 == 'L' ? '<' : '>', c[1] = 0, *n = 1; return true; }
        } else if (len == 3) {
            if (name[2] == ';') {
                if (c1 == 't' && (c0 == 'l' || c0 == 'g')) { c[0] = c0 == 'l' ? '<' : '>', c[1] = 0, *n = 1; return true; }
                if (c1 == 'T' && (c0 == 'L' || c0 == 'G')) { c[0] = c0 == 'L' ? '<' : '>', c[1] = 0, *n = 1; return true; }
            } else if (c0 == 'a' && c1 == 'm' && name[2] == 'p') {
                c[0] = '&', c[1] = 0, *n = 1; return true;
            } else if (c0 == 'A' && c1 == 'M' && name[2] == 'P') {
                c[0] = '&', c[1] = 0, *n = 1; return true;
            }
        } else if (len == 4) {
            if (c0 == 'a' && c1 == 'm' && name[2] == 'p' && name[3] == ';') { c[0] = '&', c[1] = 0, *n = 1; return true; }
            if (c0 == 'A' && c1 == 'M' && name[2] == 'P' && name[3] == ';') { c[0] = '&', c[1] = 0, *n = 1; return true; }
            if (c0 == 'q' && c1 == 'u' && name[2] == 'o' && name[3] == 't') { c[0] = '"', c[1] = 0, *n = 1; return true; }
            if (c0 == 'Q' && c1 == 'U' && name[2] == 'O' && name[3] == 'T') { c[0] = '"', c[1] = 0, *n = 1; return true; }
            if (c0 == 'n' && c1 == 'b' && name[2] == 's' && name[3] == 'p') { c[0] = 0x80, c[1] = 0, *n = 1; return true; }
        } else if (name[4] == ';') {
            if (c0 == 'q' && c1 == 'u' && name[2] == 'o' && name[3] == 't') { c[0] = '"', c[1] = 0, *n = 1; return true; }
            if (c0 == 'Q' && c1 == 'U' && name[2] == 'O' && name[3] == 'T') { c[0] = '"', c[1] = 0, *n = 1; return true; }
            if (c0 == 'a' && c1 == 'p' && name[2] == 'o' && name[3] == 's') { c[0] = '\'', c[1] = 0, *n = 1; return true; }
            if (c0 == 'n' && c1 == 'b' && name[2] == 's' && name[3] == 'p') { c[0] = 0x80, c[1] = 0, *n = 1; return true; }
        }
    }
    int b = entity_bucket(name[0]);
    if (b < 0) return false;
    if (__builtin_expect(!entity_off[52], 0)) entity_init();
    u8 cur[64];
    const u8 *p = entity_names + entity_off[b];
    const u8 *end = entity_names + entity_off[b + 1];
    while (p < end) {
        i64 k = *p++;
        i64 have = k;
        while (*p > 2) cur[have++] = *p++;
        u8 kind = *p++;
        u8 a = 0x80, b2 = 0;
        if (kind == 1) a = *p++;
        else if (kind == 2) a = p[0], b2 = p[1], p += 2;
        if (cur[1] != name[1]) {
            if (cur[1] > name[1]) return false;
            continue;
        }
        i64 m = have < len ? have : len;
        int cmp = m > 2 ? memcmp(cur + 2, name + 2, (size_t)(m - 2)) : 0;
        if (cmp == 0) {
            if (have == len) {
                c[0] = a, c[1] = b2, *n = kind == 2 ? 2 : 1;
                return true;
            }
            if (have > len) return false;
        } else if (cmp > 0) {
            return false;
        }
    }
    return false;
}

static inline void put_addr_byte(u8 *out, i64 *out_n, u8 c) {
    if (c > ' ' && c != 0x7f) out[(*out_n)++] = c;
}

static bool alnum(u8 c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9'); }

// unescapeEntity of html/escape.go at s[0] == '&': appends filtered address bytes to out, returns bytes used.
// Always appends at most the number of bytes consumed.
static i64 unescape_entity_addr(const u8 *s, i64 n, u8 *out, i64 *out_n) {
    i64 i = 1;
    if (n <= 1) {
        put_addr_byte(out, out_n, s[0]);
        return 1;
    }
    if (s[i] == '#') {
        if (n <= 3) {
            put_addr_byte(out, out_n, s[0]);
            return 1;
        }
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
        if (i <= 3) {
            put_addr_byte(out, out_n, s[0]);
            return 1;
        }
        i32 r = (i32)x;
        if (r >= 0x80 && r <= 0x9F) r = 0x2000; // the replacement table of Windows-1252: none is ASCII
        else if (r <= 0 || (r >= 0xD800 && r <= 0xDFFF) || r > 0x10FFFF) r = 0xFFFD;
        put_addr_byte(out, out_n, r >= 0 && r < 0x80 ? (u8)r : 0x80);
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
            for (int m = 0; m < k; m++) put_addr_byte(out, out_n, v[m]);
            return i;
        }
        i64 maxLen = len - 1 > 6 ? 6 : len - 1;
        for (i64 j = maxLen; j > 1; j--)
            if (entity(name, j, v, &k) && k == 1) {
                put_addr_byte(out, out_n, v[0]);
                return j + 1;
            }
    }
    for (i64 m = 0; m < i; m++) put_addr_byte(out, out_n, s[m]);
    return i;
}

// address of runtime/web.go: "#" in place of an address a browser could run as code
Str *address(i64 list, Str *s) {
    const u8 *sp = s->p;
    i64 sn = s->len;
    bool has_amp = false, has_colon = false, has_ctrl = false;
    for (i64 i = 0; i < sn; i++) {
        u8 c = sp[i];
        if (c == '&') has_amp = true;
        else if (c == ':') has_colon = true;
        else if (c <= ' ' || c == 0x7f) has_ctrl = true;
    }
    if (!has_amp && !has_colon) return s;

    const u8 *tp;
    i64 tn;
    u8 stk[512];
    if (!has_amp && !has_ctrl) {
        tp = sp;
        tn = sn;
    } else {
        u8 *buf = sn <= (i64)sizeof stk ? stk : (u8 *)rt_alloc((u64)sn, ATOMIC);
        tn = 0;
        for (i64 i = 0; i < sn;) {
            if (sp[i] == '&') {
                i += unescape_entity_addr(sp + i, sn - i, buf, &tn);
                continue;
            }
            if (sp[i] > ' ' && sp[i] != 0x7f) buf[tn++] = sp[i];
            i++;
        }
        tp = buf;
    }
    for (i64 a = 0; a <= tn;) {
        i64 e = a;
        while (e < tn && !(list && tp[e] == ';')) e++;
        i64 j = a;
        while (j < e && tp[j] != ':' && tp[j] != '/' && tp[j] != '?' && tp[j] != '#') j++;
        if (j < e && tp[j] == ':') {
            u8 sch[8];
            i64 n = j - a;
            bool ok = n <= 6;
            for (i64 k = 0; ok && k < n; k++) sch[k] = tp[a + k] >= 'A' && tp[a + k] <= 'Z' ? tp[a + k] + 32 : tp[a + k];
            ok = ok && ((n == 4 && memcmp(sch, "http", 4) == 0) || (n == 5 && memcmp(sch, "https", 5) == 0) || (n == 6 && memcmp(sch, "mailto", 6) == 0) ||
                        (n == 3 && (memcmp(sch, "tel", 3) == 0 || memcmp(sch, "sms", 3) == 0)));
            if (!ok) return S("#");
        }
        a = e + 1;
    }
    return s;
}

static inline const char *html_esc(u8 c, i64 *elen) {
    switch (c) {
    case '&': *elen = 5; return "&amp;";
    case '\'': *elen = 5; return "&#39;";
    case '<': *elen = 4; return "&lt;";
    case '>': *elen = 4; return "&gt;";
    case '"': *elen = 5; return "&#34;";
    default: return 0;
    }
}

static inline bool html_plain(u8 c) { return c < 0x80 && c != '&' && c != '\'' && c != '<' && c != '>' && c != '"'; }

// plain_to gives the first place from i on, before n, that is not html_plain: eight bytes at a time.
static i64 plain_to(const u8 *p, i64 i, i64 n) {
    const u64 one = 0x0101010101010101ull, top = 0x8080808080808080ull;
    for (; i + 8 <= n; i += 8) {
        u64 w;
        __builtin_memcpy(&w, p + i, 8);
        // of two bytes that differ in one bit both are found at once: & and ' (0x26, 0x27), < and > (0x3C, 0x3E)
        u64 a = (w | one) ^ ('\'' * one), b = (w | 2 * one) ^ ('>' * one), q = w ^ ('"' * one);
        if (((a - one) | (b - one) | (q - one) | w) & top) break; // the bytes of a, b and q are below 0x80 if those of w are
    }
    while (i < n && html_plain(p[i])) i++;
    return i;
}

// escapeHTML: html.EscapeString(strings.ToValidUTF8(s, "\uFFFD"))
Str *escapeHTML(Str *s) {
    const u8 *p = s->p;
    i64 n = s->len;
    i64 i = 0;
    while (i < n) {
        u8 c = p[i];
        if (c < 0x80) {
            i64 to = plain_to(p, i, n);
            if (to == i) break;
            i = to;
            continue;
        }
        i64 need = c < 0xC2 ? 0 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : c < 0xF5 ? 4 : 0;
        bool ok = need && i + need <= n;
        if (ok) {
            u8 lo = c == 0xE0 ? 0xA0 : c == 0xF0 ? 0x90 : 0x80, hi = c == 0xED ? 0x9F : c == 0xF4 ? 0x8F : 0xBF;
            ok = p[i + 1] >= lo && p[i + 1] <= hi;
            for (i64 k = 2; ok && k < need; k++) ok = p[i + k] >= 0x80 && p[i + k] <= 0xBF;
        }
        if (!ok) break;
        i += need;
    }
    if (i == n) return s;

    bool bad = false;
    if (n <= 48) {
        u8 stk[256];
        i64 out_n = i;
        if (i) memcpy(stk, p, (size_t)i);
        while (i < n) {
            u8 c = p[i];
            if (c < 0x80) {
                bad = false;
                i64 elen;
                const char *r = html_esc(c, &elen);
                if (r) {
                    memcpy(stk + out_n, r, (size_t)elen);
                    out_n += elen;
                } else {
                    stk[out_n++] = c;
                }
                i++;
                continue;
            }
            i64 need = c < 0xC2 ? 0 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : c < 0xF5 ? 4 : 0;
            bool ok = need && i + need <= n;
            if (ok) {
                u8 lo = c == 0xE0 ? 0xA0 : c == 0xF0 ? 0x90 : 0x80, hi = c == 0xED ? 0x9F : c == 0xF4 ? 0x8F : 0xBF;
                ok = p[i + 1] >= lo && p[i + 1] <= hi;
                for (i64 k = 2; ok && k < need; k++) ok = p[i + k] >= 0x80 && p[i + k] <= 0xBF;
            }
            if (ok) {
                memcpy(stk + out_n, p + i, (size_t)need);
                out_n += need;
                i += need;
                bad = false;
            } else {
                if (!bad) {
                    stk[out_n++] = 0xEF, stk[out_n++] = 0xBF, stk[out_n++] = 0xBD;
                }
                bad = true;
                i++;
            }
        }
        return str_new(stk, out_n);
    }

    Buf b = {0};
    if (i) buf_add(&b, p, i);
    while (i < n) {
        u8 c = p[i];
        if (c < 0x80) {
            bad = false;
            i64 elen;
            const char *r = html_esc(c, &elen);
            if (r) {
                buf_add(&b, (const u8 *)r, elen);
                i++;
            } else {
                i64 run = i++;
                i = plain_to(p, i, n);
                buf_add(&b, p + run, i - run);
            }
            continue;
        }
        i64 need = c < 0xC2 ? 0 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : c < 0xF5 ? 4 : 0;
        bool ok = need && i + need <= n;
        if (ok) {
            u8 lo = c == 0xE0 ? 0xA0 : c == 0xF0 ? 0x90 : 0x80, hi = c == 0xED ? 0x9F : c == 0xF4 ? 0x8F : 0xBF;
            ok = p[i + 1] >= lo && p[i + 1] <= hi;
            for (i64 k = 2; ok && k < need; k++) ok = p[i + k] >= 0x80 && p[i + k] <= 0xBF;
        }
        if (ok) {
            buf_add(&b, p + i, need);
            i += need;
            bad = false;
        } else {
            if (!bad) buf_add(&b, (const u8 *)"\xEF\xBF\xBD", 3);
            bad = true;
            i++;
        }
    }
    return buf_done(&b);
}

Str *joinHtml(List *l) {
    if (l->len == 0) return S("");
    Str **xs = (Str **)l->data;
    if (l->len == 1) return xs[0];
    i64 total = 0;
    for (i64 i = 0; i < l->len; i++) total += xs[i]->len;
    if (total == 0) return S("");
    u8 *p;
    Str *out = str_buf(total, &p);
    for (i64 i = 0; i < l->len; i++) {
        i64 n = xs[i]->len;
        if (n) memcpy(p, xs[i]->p, (size_t)n), p += n;
    }
    return out;
}
