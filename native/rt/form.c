// Forms and cookies as the Go build reads them: mime.ParseMediaType, mime/multipart's ReadForm (with the
// bufio.Reader of 4,096 bytes, textproto's header lines and quoted-printable parts it reads through,
// ported call by call, so that broken forms fail where Go's fail), http.ParseCookie and set_cookie_.
#include "desc.h"
#include "rt.h"
#include "strings.h"

i64 strEq(Str *a, Str *b);
i64 strCmp(Str *a, Str *b);
Str *showInt(i64 v);
void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
u64 *map_find(void *m, u64 k);

static void *text_map(void) { // {str: str}
    static const Desc sd = {K_STR, 0};
    return map_new((Desc *)&sd, SCAN, SCAN);
}

static u8 lower(u8 c) { return c >= 'A' && c <= 'Z' ? c + 32 : c; }

static bool eqfold_c(const u8 *a, i64 n, const char *b) {
    i64 m = 0;
    while (b[m]) m++;
    if (n != m) return false;
    for (i64 i = 0; i < n; i++)
        if (lower(a[i]) != lower((u8)b[i])) return false;
    return true;
}

static bool eq_c(Str *a, const char *b) {
    i64 m = 0;
    while (b[m]) m++;
    return a->len == m && memcmp(a->p, b, m) == 0;
}

// unicode.IsSpace for the rune at p[0..n) (size in *k), and for the rune that ends there
static bool uspace(const u8 *p, i64 n, i64 *k) {
    if (n <= 0) return false;
    u8 c = p[0];
    if (c == ' ' || (c >= '\t' && c <= '\r')) return *k = 1, true;
    if (n >= 2 && c == 0xC2 && (p[1] == 0x85 || p[1] == 0xA0)) return *k = 2, true;
    if (n >= 3 && c == 0xE1 && p[1] == 0x9A && p[2] == 0x80) return *k = 3, true;
    if (n >= 3 && c == 0xE2 && p[1] == 0x80 && (p[2] <= 0x8A || p[2] == 0xA8 || p[2] == 0xA9 || p[2] == 0xAF) && p[2] >= 0x80) return *k = 3, true;
    if (n >= 3 && c == 0xE2 && p[1] == 0x81 && p[2] == 0x9F) return *k = 3, true;
    if (n >= 3 && c == 0xE3 && p[1] == 0x80 && p[2] == 0x80) return *k = 3, true;
    return false;
}

static bool uspace_end(const u8 *p, i64 n, i64 *k) {
    for (i64 s = 1; s <= 3 && s <= n; s++) {
        i64 m;
        if (uspace(p + n - s, s, &m) && m == s) return *k = s, true;
    }
    return false;
}

static i64 skip_uspace(const u8 *p, i64 n) { // strings.TrimLeftFunc(s, unicode.IsSpace): the bytes skipped
    i64 i = 0, k;
    while (i < n && uspace(p + i, n - i, &k)) i += k;
    return i;
}

Str *str_trim_space(Str *s) { // strings.TrimSpace
    i64 a = skip_uspace(s->p, s->len), b = s->len, k;
    while (b > a && uspace_end(s->p + a, b - a, &k)) b -= k;
    return a == 0 && b == s->len ? s : str_new(s->p + a, b - a);
}

// --- mime: media types ---

static bool is_token_char(u8 c) { // mime's isTokenChar
    if ((c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')) return true;
    for (const char *t = "!#$%&'*+-.^_`{|}~"; *t; t++)
        if (*t == c) return true;
    return false;
}

static bool is_tspecial(u8 c) {
    for (const char *t = "()<>@,;:\\\"/[]?="; *t; t++)
        if (*t == c) return true;
    return false;
}

static i64 consume_token(const u8 *p, i64 n) {
    i64 i = 0;
    while (i < n && is_token_char(p[i])) i++;
    return i;
}

static bool check_media_type(const u8 *p, i64 n) { // checkMediaTypeDisposition
    i64 t = consume_token(p, n);
    if (t == 0) return false;
    if (t == n) return true;
    if (p[t] != '/') return false;
    i64 s = consume_token(p + t + 1, n - t - 1);
    return s > 0 && t + 1 + s == n;
}

// mediatype.Parse: the media type in lower case, or 0 on an error; *rest is where the parameters begin in v
static Str *media_parse(Str *v, i64 *rest) {
    i64 semi = 0;
    while (semi < v->len && v->p[semi] != ';') semi++;
    u8 *b;
    Str *low = str_buf(semi, &b);
    for (i64 i = 0; i < semi; i++) b[i] = lower(v->p[i]);
    Str *mt = str_trim_space(low);
    if (!check_media_type(mt->p, mt->len)) return 0;
    *rest = semi;
    return mt;
}

// consumeValue: false if there is none
static bool consume_value(const u8 *p, i64 n, Str **value, i64 *used) {
    if (n == 0) return false;
    if (p[0] != '"') {
        i64 t = consume_token(p, n);
        *value = str_new(p, t), *used = t;
        return t > 0;
    }
    Buf b = {0};
    for (i64 i = 1; i < n; i++) {
        u8 r = p[i];
        if (r == '"') {
            *value = buf_done(&b), *used = i + 1;
            return true;
        }
        if (r == '\\' && i + 1 < n && is_tspecial(p[i + 1])) {
            buf_add(&b, p + i + 1, 1);
            i++;
            continue;
        }
        if (r == '\r' || r == '\n') return false;
        buf_add(&b, &r, 1);
    }
    return false;
}

// NextParam at *at, which moves behind the parameter: 1 with a parameter, 0 at the end, -1 on an error.
// The rest is not copied: a header of 1 MB may hold hundreds of thousands of parameters.
static int next_param(Str *v, i64 *at, Str **key, Str **value) {
    const u8 *p = v->p + *at;
    i64 n = v->len - *at, i = skip_uspace(p, n);
    if (i == n) return 0;
    // consumeMediaParam
    const u8 *q = p + i;
    i64 m = n - i, j = skip_uspace(q, m);
    if (j < m && q[j] == ';') {
        j++;
        j += skip_uspace(q + j, m - j);
        i64 t = consume_token(q + j, m - j);
        if (t > 0) {
            u8 *kb;
            Str *k = str_buf(t, &kb);
            for (i64 x = 0; x < t; x++) kb[x] = lower(q[j + x]);
            j += t;
            j += skip_uspace(q + j, m - j);
            if (j < m && q[j] == '=') {
                j++;
                j += skip_uspace(q + j, m - j);
                Str *val;
                i64 used;
                if (consume_value(q + j, m - j, &val, &used)) {
                    *key = k, *value = val;
                    *at += i + j + used;
                    return 1;
                }
            }
        }
    }
    // key == "": TrimSpace(rest) == ";" ends the parameters, anything else is an error
    Str *t = str_trim_space(str_new(q, m));
    return t->len == 1 && t->p[0] == ';' ? 0 : -1;
}

static bool ishex(u8 c) { return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F'); }
static u8 unhex(u8 c) { return c <= '9' ? c - '0' : c >= 'a' ? c - 'a' + 10 : c - 'A' + 10; }

static Str *percent_unescape(Str *s) { // PercentHexUnescape; 0 if not ok
    for (i64 i = 0; i < s->len; i++)
        if (s->p[i] == '%') {
            if (i + 2 >= s->len || !ishex(s->p[i + 1]) || !ishex(s->p[i + 2])) return 0;
            i += 2;
        }
    Buf b = {0};
    for (i64 i = 0; i < s->len; i++) {
        u8 c = s->p[i];
        if (c == '%') c = (u8)(unhex(s->p[i + 1]) << 4 | unhex(s->p[i + 2])), i += 2;
        buf_add(&b, &c, 1);
    }
    return buf_done(&b);
}

static Str *decode_ext(Str *v) { // DecodeExtValue; 0 if not ok
    i64 a = 0;
    while (a < v->len && v->p[a] != '\'') a++;
    if (a == v->len) return 0;
    i64 b = a + 1;
    while (b < v->len && v->p[b] != '\'') b++;
    if (b == v->len) return 0;
    if (!eqfold_c(v->p, a, "us-ascii") && !eqfold_c(v->p, a, "utf-8")) return 0;
    return percent_unescape(str_new(v->p + b + 1, v->len - b - 1));
}

// mime.ParseMediaType for what the Go build asks: the media type ("" on an error) and its boundary
Str *media_type_of(Str *v, Str **boundary) {
    *boundary = S("");
    i64 rest;
    Str *mt = media_parse(v, &rest);
    if (!mt) return S("");
    void *params = 0;
    for (;;) {
        Str *k, *x;
        int r = next_param(v, &rest, &k, &x);
        if (r < 0) return mt; // params nil: no boundary
        if (r == 0) break;
        if (!params) params = text_map();
        u64 *old = map_find(params, (u64)k);
        if (!old) map_set(params, (u64)k, (u64)x);
        else if (!strEq((Str *)*old, x)) return *boundary = S(""), S(""); // errDuplicateParamName
    }
    if (!params) return mt;
#define GET(name) ({ u64 *_v = map_find(params, (u64)(name)); _v ? (Str *)*_v : (Str *)0; })
    Str *plain = GET(S("boundary"));
    if (plain) *boundary = plain;
    Str *single = GET(S("boundary*"));
    if (single) {
        Str *d = decode_ext(single);
        if (d) *boundary = d;
        return mt;
    }
    Buf b = {0};
    bool valid = false;
    for (i64 n = 0;; n++) {
        Str *simple = rt_sprintf("boundary*%d", n);
        Str *x = GET(simple);
        if (x) {
            valid = true;
            buf_str(&b, x);
            continue;
        }
        x = GET(rt_cat(simple, S("*")));
        if (!x) break;
        valid = true;
        Str *d = n == 0 ? decode_ext(x) : percent_unescape(x);
        if (d) buf_str(&b, d);
    }
#undef GET
    if (valid) *boundary = buf_done(&b);
    return mt;
}

// --- readers: strings.Reader, bufio.Reader, multipart's partReader, quotedprintable.Reader ---

enum { E_NONE, E_EOF, E_UNEXPECTED_EOF, E_BUFFER_FULL, E_OTHER };

typedef struct Rd Rd;
struct Rd {
    i64 (*read)(Rd *r, u8 *p, i64 n, int *err);
};

typedef struct {
    Rd rd;
    const u8 *s;
    i64 n, i;
} StrRd;

static i64 strrd_read(Rd *r_, u8 *p, i64 n, int *err) {
    StrRd *r = (StrRd *)r_;
    *err = E_NONE;
    if (r->i >= r->n) return *err = E_EOF, 0;
    i64 k = r->n - r->i < n ? r->n - r->i : n;
    memcpy(p, r->s + r->i, k);
    r->i += k;
    return k;
}

typedef struct {
    Rd *rd;
    u8 *buf;
    i64 size, r, w, last;
    int err;
} Bufio;

static void bufio_init(Bufio *b, Rd *rd, i64 size) {
    b->rd = rd, b->size = size, b->buf = rt_alloc(size, ATOMIC), b->r = b->w = 0, b->err = 0, b->last = -1;
}

static void bfill(Bufio *b) {
    if (b->r > 0) {
        memmove(b->buf, b->buf + b->r, b->w - b->r);
        b->w -= b->r, b->r = 0;
    }
    for (int i = 100; i > 0; i--) {
        int e;
        i64 n = b->rd->read(b->rd, b->buf + b->w, b->size - b->w, &e);
        b->w += n;
        if (e) {
            b->err = e;
            return;
        }
        if (n > 0) return;
    }
    b->err = E_OTHER; // io.ErrNoProgress
}

static int breaderr(Bufio *b) {
    int e = b->err;
    b->err = 0;
    return e;
}

static i64 buffered(Bufio *b) { return b->w - b->r; }

static const u8 *bpeek(Bufio *b, i64 n, i64 *got, int *err) {
    b->last = -1;
    *err = 0;
    while (b->w - b->r < n && b->w - b->r < b->size && b->err == 0) bfill(b);
    if (n > b->size) {
        *got = b->w - b->r, *err = E_BUFFER_FULL;
        return b->buf + b->r;
    }
    i64 avail = b->w - b->r;
    if (avail < n) {
        n = avail;
        *err = breaderr(b);
        if (!*err) *err = E_BUFFER_FULL;
    }
    *got = n;
    return b->buf + b->r;
}

static i64 bread(Bufio *b, u8 *p, i64 n, int *err) {
    *err = 0;
    if (n == 0) {
        if (buffered(b) > 0) return 0;
        *err = breaderr(b);
        return 0;
    }
    if (b->r == b->w) {
        if (b->err) return *err = breaderr(b), 0;
        if (n >= b->size) {
            int e;
            i64 k = b->rd->read(b->rd, p, n, &e);
            b->err = e;
            if (k > 0) b->last = p[k - 1];
            *err = breaderr(b);
            return k;
        }
        b->r = b->w = 0;
        int e;
        i64 k = b->rd->read(b->rd, b->buf, b->size, &e);
        b->err = e;
        if (k == 0) return *err = breaderr(b), 0;
        b->w += k;
    }
    i64 k = b->w - b->r < n ? b->w - b->r : n;
    memcpy(p, b->buf + b->r, k);
    b->r += k;
    b->last = b->buf[b->r - 1];
    return k;
}

static int breadbyte(Bufio *b, u8 *c) {
    while (b->r == b->w) {
        if (b->err) return breaderr(b);
        bfill(b);
    }
    *c = b->buf[b->r++];
    b->last = *c;
    return 0;
}

static void bunreadbyte(Bufio *b) {
    if (b->last < 0 || (b->r == 0 && b->w > 0)) return;
    if (b->r > 0) b->r--;
    else b->w = 1;
    b->buf[b->r] = (u8)b->last;
    b->last = -1;
}

// ReadSlice: the line points into the buffer until the next read
static const u8 *bslice(Bufio *b, u8 delim, i64 *len, int *err) {
    i64 s = 0;
    const u8 *line;
    *err = 0;
    for (;;) {
        i64 i = -1;
        for (i64 k = b->r + s; k < b->w; k++)
            if (b->buf[k] == delim) {
                i = k - b->r;
                break;
            }
        if (i >= 0) {
            line = b->buf + b->r, *len = i + 1;
            b->r += i + 1;
            break;
        }
        if (b->err) {
            line = b->buf + b->r, *len = b->w - b->r;
            b->r = b->w;
            *err = breaderr(b);
            break;
        }
        if (buffered(b) >= b->size) {
            b->r = b->w;
            line = b->buf, *len = b->size;
            *err = E_BUFFER_FULL;
            break;
        }
        s = b->w - b->r;
        bfill(b);
    }
    if (*len > 0) b->last = line[*len - 1];
    return line;
}

static const u8 *breadline(Bufio *b, i64 *len, bool *more, int *err) {
    const u8 *line = bslice(b, '\n', len, err);
    *more = false;
    if (*err == E_BUFFER_FULL) {
        if (*len > 0 && line[*len - 1] == '\r') b->r--, (*len)--;
        *more = true, *err = 0;
        return line;
    }
    if (*len == 0) return line;
    *err = 0;
    if (line[*len - 1] == '\n') {
        i64 drop = *len > 1 && line[*len - 2] == '\r' ? 2 : 1;
        *len -= drop;
    }
    return line;
}

// --- textproto: the header lines of a part ---

typedef struct {
    Str **k, **v; // canonical keys, a value for each line in order
    i64 n, cap;
    i64 size;     // bytes of all values, and of every key once with 200 more
    void *seen;   // the keys, once there are many
} Hdr;

// Is key, of the next line, one that h does not have yet?
static bool new_key(Hdr *h, Str *key) {
    if (h->n < 16) {
        for (i64 i = 0; i < h->n; i++)
            if (strEq(h->k[i], key)) return false;
        return true;
    }
    if (!h->seen) {
        h->seen = text_map();
        for (i64 i = 0; i < h->n; i++) map_set(h->seen, (u64)h->k[i], 0);
    }
    if (map_find(h->seen, (u64)key)) return false;
    map_set(h->seen, (u64)key, 0);
    return true;
}

static Str *hdr_get(Hdr *h, const char *key) {
    for (i64 i = 0; i < h->n; i++)
        if (h->k[i] && eq_c(h->k[i], key)) return h->v[i];
    return 0;
}

static i64 readlineslice(Bufio *br, i64 lim, Buf *out, int *err) { // into out; -1 on an error
    out->n = 0;
    for (;;) {
        i64 n;
        bool more;
        const u8 *l = breadline(br, &n, &more, err);
        if (*err) return -1;
        if (lim >= 0 && out->n + n > lim) return *err = E_OTHER, -1;
        buf_add(out, l, n);
        if (!more) break;
    }
    return out->n;
}

static void trim_sp(const u8 **p, i64 *n) {
    while (*n > 0 && ((*p)[0] == ' ' || (*p)[0] == '\t')) (*p)++, (*n)--;
    while (*n > 0 && ((*p)[*n - 1] == ' ' || (*p)[*n - 1] == '\t')) (*n)--;
}

static bool letter(u8 c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); }

// readContinuedLineSlice with mustHaveFieldNameColon; the line in *out (0 bytes: the blank line)
static Str *continued(Bufio *br, i64 lim, int *err) {
    Buf line = {0};
    if (readlineslice(br, lim, &line, err) < 0) return 0;
    if (line.n == 0) return S("");
    bool colon = false;
    for (i64 i = 0; i < line.n; i++) colon = colon || line.p[i] == ':';
    if (!colon) return *err = E_OTHER, (Str *)0;
    const u8 *p = line.p;
    i64 n = line.n;
    if (buffered(br) > 1) {
        i64 got;
        int e;
        const u8 *pk = bpeek(br, 2, &got, &e);
        if ((got > 0 && (letter(pk[0]) || pk[0] == '\n')) || (got == 2 && pk[0] == '\r' && pk[1] == '\n')) {
            trim_sp(&p, &n);
            return str_new(p, n);
        }
    }
    trim_sp(&p, &n);
    Buf b = {0};
    buf_add(&b, p, n);
    if (lim < 0) lim = (i64)(~(u64)0 >> 1);
    lim -= b.n;
    for (;;) { // skipSpace
        i64 sp = 0;
        u8 c;
        for (;;) {
            if (breadbyte(br, &c)) break;
            if (c != ' ' && c != '\t') {
                bunreadbyte(br);
                break;
            }
            sp++;
        }
        if (sp == 0) break;
        buf_c(&b, " ");
        if (b.n >= lim) return *err = E_OTHER, (Str *)0;
        Buf l2 = {0};
        if (readlineslice(br, lim - b.n, &l2, err) < 0) return 0;
        const u8 *q = l2.p;
        i64 m = l2.n;
        trim_sp(&q, &m);
        buf_add(&b, q, m);
    }
    return buf_done(&b);
}

static bool field_byte(u8 c) { // validHeaderFieldByte
    if ((c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')) return true;
    for (const char *t = "!#$%&'*+-.^_`|~"; *t; t++)
        if (*t == c) return true;
    return false;
}

static bool value_byte(u8 c) { return c >= 0x80 || (c >= 0x20 && c < 0x7f) || c == '\t'; }

// readMIMEHeader: 0, or the error (E_EOF when the input ends where a line should begin: the end of
// the form for ReadForm, which compares the error of newPart with io.EOF)
static int read_header(Bufio *br, Hdr *h, i64 maxMemory, i64 maxHeaders) {
    h->n = h->size = 0, h->seen = 0, h->cap = 8, h->k = rt_alloc(8 * 8, SCAN), h->v = rt_alloc(8 * 8, SCAN);
    if (maxMemory < 0) return E_OTHER;
    i64 got;
    int e;
    bpeek(br, 1, &got, &e); // upcomingHeaderKeys loads the buffer
    const u8 *pk = bpeek(br, 1, &got, &e);
    if (!e && got == 1 && (pk[0] == ' ' || pk[0] == '\t')) return E_OTHER; // malformed initial line
    for (;;) {
        Str *kv = continued(br, maxMemory, &e);
        if (!kv) return e ? e : E_OTHER;
        if (kv->len == 0) return e;
        i64 colon = 0;
        while (colon < kv->len && kv->p[colon] != ':') colon++;
        if (colon == 0) return E_OTHER;
        bool spaced = false;
        for (i64 i = 0; i < colon; i++) {
            u8 c = kv->p[i];
            if (field_byte(c)) continue;
            if (c == ' ') {
                spaced = true;
                continue;
            }
            return E_OTHER;
        }
        for (i64 i = colon + 1; i < kv->len; i++)
            if (!value_byte(kv->p[i])) return E_OTHER;
        if (--maxHeaders < 0) return E_OTHER;
        u8 *kb;
        Str *key = str_buf(colon, &kb);
        bool up = true;
        for (i64 i = 0; i < colon; i++) {
            u8 c = kv->p[i];
            if (!spaced) {
                if (up && c >= 'a' && c <= 'z') c -= 32;
                else if (!up && c >= 'A' && c <= 'Z') c += 32;
                up = c == '-';
            }
            kb[i] = c;
        }
        i64 a = colon + 1;
        while (a < kv->len && (kv->p[a] == ' ' || kv->p[a] == '\t')) a++;
        Str *value = str_new(kv->p + a, kv->len - a);
        i64 size = value->len + (new_key(h, key) ? key->len + 200 : 0);
        h->size += size, maxMemory -= size;
        if (maxMemory < 0) return E_OTHER;
        if (h->n == h->cap) {
            Str **nk = rt_alloc(16 * h->cap, SCAN), **nv = rt_alloc(16 * h->cap, SCAN);
            memcpy(nk, h->k, 8 * h->n), memcpy(nv, h->v, 8 * h->n);
            h->k = nk, h->v = nv, h->cap *= 2;
        }
        h->k[h->n] = key, h->v[h->n] = value, h->n++;
    }
}

// --- multipart ---

typedef struct MR MR;

typedef struct Part {
    Rd rd;  // the partReader
    MR *mr;
    Hdr h;
    i64 n, total;
    int err, readErr;
    Rd *r;  // what Read reads: the partReader, or a quotedprintable.Reader over it
} Part;

struct MR {
    StrRd src;
    Bufio br;
    Str *nl, *nlDash, *dashDash, *dash;
    Part *cur;
    i64 partsRead;
    u8 *tmp; // of COPY bytes, for all parts: what is read of one goes through it
};
enum { COPY = 32768 };

static u8 *copy_buffer(MR *r) {
    if (!r->tmp) r->tmp = rt_alloc(COPY, ATOMIC);
    return r->tmp;
}

static bool has_prefix(const u8 *p, i64 n, Str *pre) { return n >= pre->len && memcmp(p, pre->p, pre->len) == 0; }

static int match_after(const u8 *buf, i64 n, Str *prefix, int readErr) { // matchAfterPrefix
    if (n == prefix->len) return readErr ? 1 : 0;
    u8 c = buf[prefix->len];
    if (c == ' ' || c == '\t' || c == '\r' || c == '\n') return 1;
    if (c == '-') {
        if (n == prefix->len + 1) return readErr ? -1 : 0;
        if (buf[prefix->len + 1] == '-') return 1;
    }
    return -1;
}

static i64 scan_until(const u8 *buf, i64 n, Str *dash, Str *nlDash, i64 total, int readErr, int *err) {
    *err = 0;
    if (total == 0) {
        if (has_prefix(buf, n, dash)) {
            switch (match_after(buf, n, dash, readErr)) {
            case -1: return dash->len;
            case 0: return 0;
            case 1: return *err = E_EOF, 0;
            }
        }
        if (dash->len >= n && memcmp(dash->p, buf, n) == 0) return *err = readErr, 0;
    }
    i64 m = nlDash->len;
    if (m > 0 && m <= n) {
        u8 c0 = nlDash->p[0];
        i64 lim = n - m;
        u64 needle = (u64)c0 * 0x0101010101010101ull;
        for (i64 i = 0; i <= lim; i++) {
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
            while (i + 8 <= lim + 1) {
                u64 w;
                __builtin_memcpy(&w, buf + i, 8);
                u64 v = w ^ needle;
                u64 has0 = (v - 0x0101010101010101ull) & ~v & 0x8080808080808080ull;
                if (has0) {
                    i += (i64)(__builtin_ctzll(has0) >> 3);
                    goto check_nl;
                }
                i += 8;
            }
            if (i > lim) break;
#endif
            if (buf[i] != c0) continue;
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
        check_nl:
#endif
            if (memcmp(buf + i, nlDash->p, (size_t)m) == 0) {
                switch (match_after(buf + i, n - i, nlDash, readErr)) {
                case -1: return i + m;
                case 0: return i;
                case 1: return *err = E_EOF, i;
                }
            }
        }
    }
    if (m >= n && memcmp(nlDash->p, buf, (size_t)n) == 0) return *err = readErr, 0;
    i64 lo = n > m ? n - m : 0;
    for (i64 i = n - 1; i >= lo; i--)
        if (buf[i] == nlDash->p[0]) {
            if (m >= n - i && memcmp(nlDash->p, buf + i, (size_t)(n - i)) == 0) return i;
            break;
        }
    return *err = readErr, n;
}

static i64 part_read(Rd *r_, u8 *d, i64 nd, int *err) {
    Part *p = (Part *)r_;
    Bufio *br = &p->mr->br;
    *err = 0;
    while (p->n == 0 && p->err == 0) {
        i64 got;
        int e;
        const u8 *peek = bpeek(br, buffered(br), &got, &e);
        p->n = scan_until(peek, got, p->mr->dash, p->mr->nlDash, p->total, p->readErr, &p->err);
        if (p->n == 0 && p->err == 0) {
            bpeek(br, got + 1, &got, &p->readErr);
            if (p->readErr == E_EOF) p->readErr = E_UNEXPECTED_EOF;
        }
    }
    if (p->n == 0) return *err = p->err, 0;
    i64 n = nd > p->n ? p->n : nd;
    int e;
    n = bread(br, d, n, &e);
    p->total += n;
    p->n -= n;
    if (p->n == 0) *err = p->err;
    return n;
}

typedef struct {
    Rd rd;
    Bufio br;
    Buf line; // the rest of the current line
    i64 at;
    int rerr;
} QP;

static i64 qp_read(Rd *r_, u8 *p, i64 np, int *err) {
    QP *r = (QP *)r_;
    i64 n = 0;
    *err = 0;
    while (np > 0) {
        if (r->at == r->line.n) {
            if (r->rerr) return *err = r->rerr, n;
            i64 ln;
            const u8 *l = bslice(&r->br, '\n', &ln, &r->rerr);
            bool lf = ln >= 1 && l[ln - 1] == '\n', crlf = ln >= 2 && l[ln - 2] == '\r' && lf;
            i64 t = ln;
            while (t > 0 && (l[t - 1] == '\n' || l[t - 1] == '\r' || l[t - 1] == ' ' || l[t - 1] == '\t')) t--;
            r->line.n = 0, r->at = 0;
            buf_add(&r->line, l, t);
            if (t > 0 && l[t - 1] == '=') {
                i64 k = t;
                while (k < ln && (l[k] == ' ' || l[k] == '\t')) k++;
                r->line.n--;
                bool ok = (k < ln && l[k] == '\n') || (k + 1 < ln && l[k] == '\r' && l[k + 1] == '\n') || (k == ln && r->line.n > 0 && r->rerr == E_EOF);
                if (!ok) r->rerr = E_OTHER;
            } else if (lf) {
                buf_c(&r->line, crlf ? "\r\n" : "\n");
            }
            continue;
        }
        const u8 *l = r->line.p + r->at;
        i64 ln = r->line.n - r->at;
        u8 b = l[0];
        if (b == '=') {
            int e = 0;
            if (ln - 1 < 2) e = E_UNEXPECTED_EOF;
            else if (!ishex(l[1]) || !ishex(l[2])) e = E_OTHER;
            if (e) {
                if (ln >= 2 && l[1] != '\r' && l[1] != '\n') {
                    b = '=';
                } else {
                    return *err = e, n;
                }
            } else {
                b = (u8)(unhex(l[1]) << 4 | unhex(l[2]));
                r->at += 2;
            }
        } else if (b == '\t' || b == '\r' || b == '\n' || b >= 0x80) {
        } else if (b < ' ' || b > '~') {
            return *err = E_OTHER, n;
        }
        p[0] = b;
        p++, np--, r->at++, n++;
    }
    return n;
}

static void part_close(Part *p) { // io.Copy(io.Discard, p)
    u8 *tmp = copy_buffer(p->mr);
    for (;;) {
        int e;
        p->r->read(p->r, tmp, 8192, &e);
        if (e) return;
    }
}

static bool is_final(MR *r, const u8 *l, i64 n) {
    if (!has_prefix(l, n, r->dashDash)) return false;
    i64 i = r->dashDash->len;
    while (i < n && (l[i] == ' ' || l[i] == '\t')) i++;
    return i == n || (n - i == r->nl->len && memcmp(l + i, r->nl->p, r->nl->len) == 0);
}

static bool is_delimiter(MR *r, const u8 *l, i64 n) {
    if (!has_prefix(l, n, r->dash)) return false;
    i64 i = r->dash->len;
    while (i < n && (l[i] == ' ' || l[i] == '\t')) i++;
    if (r->partsRead == 0 && n - i == 1 && l[i] == '\n') {
        r->nl = S("\n");
        r->nlDash = str_new(r->nlDash->p + 1, r->nlDash->len - 1);
    }
    return n - i == r->nl->len && memcmp(l + i, r->nl->p, r->nl->len) == 0;
}

// nextPart: the part, or 0 with *eof at the end and without it on an error
static Part *next_part(MR *r, i64 maxSize, i64 maxHeaders, bool *eof) {
    *eof = false;
    if (r->cur) part_close(r->cur);
    if (r->dash->len == 2) return 0; // the boundary is empty
    bool expect = false;
    for (;;) {
        i64 n;
        int e;
        const u8 *l = bslice(&r->br, '\n', &n, &e);
        if (e == E_EOF && is_final(r, l, n)) return *eof = true, (Part *)0;
        if (e) return 0;
        if (is_delimiter(r, l, n)) {
            r->partsRead++;
            Part *p = rt_alloc(sizeof(Part), SCAN);
            p->mr = r, p->rd.read = part_read;
            int he = read_header(&r->br, &p->h, maxSize, maxHeaders);
            if (he) return *eof = he == E_EOF, (Part *)0;
            p->r = &p->rd;
            Str *cte = hdr_get(&p->h, "Content-Transfer-Encoding");
            if (cte && eqfold_c(cte->p, cte->len, "quoted-printable")) {
                p->h.size -= 25 + 200;
                for (i64 i = 0; i < p->h.n; i++)
                    if (eq_c(p->h.k[i], "Content-Transfer-Encoding")) p->h.k[i] = 0, p->h.size -= p->h.v[i]->len;
                QP *q = rt_alloc(sizeof(QP), SCAN);
                q->rd.read = qp_read;
                bufio_init(&q->br, &p->rd, 4096);
                p->r = &q->rd;
            }
            r->cur = p;
            return p;
        }
        if (is_final(r, l, n)) return *eof = true, (Part *)0;
        if (expect) return 0;
        if (r->partsRead == 0) continue;
        if (n == r->nl->len && memcmp(l, r->nl->p, n) == 0) {
            expect = true;
            continue;
        }
        return 0;
    }
}

// filepath.Base on Linux
static Str *base_name(Str *s) {
    if (s->len == 0) return S(".");
    i64 n = s->len;
    while (n > 0 && s->p[n - 1] == '/') n--;
    if (n == 0) return S("/");
    i64 a = n;
    while (a > 0 && s->p[a - 1] != '/') a--;
    return str_new(s->p + a, n - a);
}

// Part.FormName and Part.FileName: Content-Disposition by mediatype.Parse and ParseParams
static void disposition(Part *p, Str **name, Str **file) {
    *name = S(""), *file = S("");
    Str *v = hdr_get(&p->h, "Content-Disposition");
    if (!v) v = S("");
    i64 rest;
    Str *d = media_parse(v, &rest);
    if (!d) return;
    Str *nm = 0, *fn = 0, *fnext = 0;
    for (;;) {
        Str *k, *x;
        int r = next_param(v, &rest, &k, &x);
        if (r < 0) return;
        if (r == 0) break;
        bool ext = k->len && k->p[k->len - 1] == '*';
        if (ext) k = str_new(k->p, k->len - 1);
        if (eq_c(k, "name")) {
            if (ext) continue; // AllowExt is false: the parameter is passed over
            if (nm && !strEq(nm, x)) return;
            nm = x;
        } else if (eq_c(k, "filename")) {
            Str **slot = ext ? &fnext : &fn;
            if (*slot && !strEq(*slot, x)) return;
            *slot = x;
        }
    }
    if (fnext) {
        Str *dec = decode_ext(fnext);
        if (dec) fn = dec;
    }
    if (eq_c(d, "form-data") && nm) *name = nm;
    if (fn && fn->len) *file = base_name(fn);
}

bool valid_utf8_str(Str *s);

// Upload of runtime/web.go's readUpload: {filename, type, data}
static u64 *upload_of(Str *filename, Hdr *h, Str *data) {
    u8 *b;
    Str *f = str_buf(filename->len, &b);
    for (i64 i = 0; i < filename->len; i++) b[i] = filename->p[i] == '\\' ? '/' : filename->p[i];
    f = base_name(f);
    if (eq_c(f, ".") || eq_c(f, "..") || eq_c(f, "/") || !valid_utf8_str(f)) f = S("");
    Str *kind = hdr_get(h, "Content-Type");
    if (!kind || kind->len == 0) kind = S("application/octet-stream");
    u64 *u = rt_alloc(3 * 8, SCAN);
    u[0] = (u64)f, u[1] = (u64)kind, u[2] = (u64)data;
    return u;
}

// Reads all of a part, as io.CopyN into a bytes.Buffer does: false on an error other than EOF.
static bool read_all(Part *p, Buf *b) {
    u8 *tmp = copy_buffer(p->mr);
    for (;;) {
        int e;
        i64 n = p->r->read(p->r, tmp, COPY, &e);
        buf_add(b, tmp, n);
        if (e == E_EOF) return true;
        if (e) return false;
    }
}

// multipart.NewReader(body, boundary).ReadForm(maxMemory): false on an error. The values by key
// (keys sorted, as the Go build orders them) and the first file of each name.
bool multipart_form(Str *body, Str *boundary, i64 maxMemory, List *keys, List *vals, List *fnames, List *files) {
    MR *r = rt_alloc(sizeof(MR), SCAN);
    r->src.rd.read = strrd_read, r->src.s = body->p, r->src.n = body->len;
    bufio_init(&r->br, &r->src.rd, 4096);
    Str *b = rt_cat(rt_cat(S("\r\n--"), boundary), S("--"));
    r->nl = str_new(b->p, 2), r->nlDash = str_new(b->p, b->len - 2), r->dashDash = str_new(b->p + 2, b->len - 2), r->dash = str_new(b->p + 2, b->len - 4);
    i64 maxParts = 1000, maxHeaders = 10000;
    if (maxMemory < 0) maxMemory = 0;
    i64 maxFile = maxMemory, maxMem = maxMemory + (10 << 20);
    for (;;) {
        bool eof;
        Part *p = next_part(r, maxMem, maxHeaders, &eof);
        if (!p) {
            if (!eof) return false;
            break;
        }
        if (maxParts <= 0) return false;
        maxParts--;
        Str *name, *file;
        disposition(p, &name, &file);
        if (name->len == 0) continue;
        maxMem -= name->len + 200;
        if (maxMem < 0) return false;
        Buf data = {0};
        if (file->len == 0) {
            if (!read_all(p, &data)) return false;
            maxMem -= data.n;
            if (maxMem < 0) return false;
            i64 j = 0;
            while (j < keys->len && !strEq(((Str **)keys->data)[j], name)) j++;
            if (j == keys->len) {
                i64 at = 0; // sorted
                while (at < keys->len && strCmp(((Str **)keys->data)[at], name) < 0) at++;
                list_push(keys, 0), list_push(vals, 0);
                for (i64 k = keys->len - 1; k > at; k--) ((u64 *)keys->data)[k] = ((u64 *)keys->data)[k - 1], ((u64 *)vals->data)[k] = ((u64 *)vals->data)[k - 1];
                ((u64 *)keys->data)[at] = (u64)name, ((u64 *)vals->data)[at] = (u64)list_new(0, 8, SCAN);
                j = at;
            }
            list_push(((List **)vals->data)[j], (u64)buf_done(&data));
            continue;
        }
        maxMem -= 400 + p->h.size + 200 + 100;
        if (maxMem < 0) return false;
        for (i64 i = 0; i < p->h.n; i++) maxHeaders -= p->h.k[i] != 0;
        if (!read_all(p, &data)) return false;
        if (data.n <= maxFile) maxFile -= data.n, maxMem -= data.n; // else on the disk in Go (cannot happen here)
        bool have = false;
        for (i64 j = 0; j < fnames->len; j++) have = have || strEq(((Str **)fnames->data)[j], name);
        if (!have) list_push(fnames, (u64)name), list_push(files, (u64)upload_of(file, &p->h, buf_done(&data)));
    }
    return true;
}

// --- cookies ---

static bool cookie_token(const u8 *p, i64 n) {
    if (n == 0) return false;
    for (i64 i = 0; i < n; i++)
        if (!field_byte(p[i])) return false;
    return true;
}

static bool trim_ws(u8 c) { return c == ' ' || c == '\t' || c == '\n' || c == '\r'; } // textproto.TrimString

// http.ParseCookie: false on an error; the cookies are appended to names and values
static bool parse_cookie(const u8 *p, i64 n, List *names, List *values) {
    i64 parts = 1;
    for (i64 i = 0; i < n; i++) parts += p[i] == ';';
    if (parts > 3000) return false;
    if (parts == 1) {
        i64 a = 0, b = n;
        while (a < b && trim_ws(p[a])) a++;
        if (a == b) return false;
    }
    i64 nn = names->len;
    for (i64 s = 0; s <= n;) {
        i64 e = s;
        while (e < n && p[e] != ';') e++;
        i64 a = s, b = e;
        while (a < b && trim_ws(p[a])) a++;
        while (b > a && trim_ws(p[b - 1])) b--;
        i64 eq = a;
        while (eq < b && p[eq] != '=') eq++;
        if (eq == b || !cookie_token(p + a, eq - a)) goto bad;
        i64 va = eq + 1, vb = b;
        if (vb - va > 1 && p[va] == '"' && p[vb - 1] == '"') va++, vb--;
        for (i64 i = va; i < vb; i++)
            if (!(p[i] >= 0x20 && p[i] < 0x7f && p[i] != '"' && p[i] != ';' && p[i] != '\\')) goto bad;
        list_push(names, (u64)str_new(p + a, eq - a)), list_push(values, (u64)str_new(p + va, vb - va));
        s = e + 1;
    }
    return true;
bad:
    names->len = nn, values->len = nn;
    return false;
}

// cookie_(headers, name) of runtime/web.go: the first cookie of that name, or none
Str *cookie_(void *headers, Str *name) {
    u64 *got = map_find(headers, (u64)S("cookie"));
    Str *line = got ? (Str *)*got : S("");
    List *names = list_new(0, 8, SCAN), *values = list_new(0, 8, SCAN);
    if (!parse_cookie(line->p, line->len, names, values)) { // one bad cookie spoils Go's whole line
        for (i64 s = 0; s <= line->len;) {
            i64 e = s;
            while (e < line->len && line->p[e] != ';') e++;
            Str *t = str_trim_space(str_new(line->p + s, e - s));
            parse_cookie(t->p, t->len, names, values);
            s = e + 1;
        }
    }
    for (i64 i = 0; i < names->len; i++)
        if (strEq(((Str **)names->data)[i], name)) return ((Str **)values->data)[i];
    return 0;
}

// set_cookie_(headers, name, value, max_age): one line of Set-Cookie with the safe attributes
void set_cookie_(void *headers, Str *name, Str *value, i64 *maxAge) {
    bool bad = name->len == 0;
    for (i64 i = 0; i < name->len; i++) {
        u8 c = name->p[i];
        bool special = false;
        for (const char *t = "()<>@,;:\\\"/[]?={}"; *t; t++) special = special || *t == c;
        bad = bad || c <= ' ' || c >= 0x7f || special;
    }
    if (bad) failf("set_cookie: %s is not a name for a cookie: use letters, digits and - _", quote(name));
    for (i64 i = 0; i < value->len; i++) {
        u8 c = value->p[i];
        if (c <= ' ' || c >= 0x7f || c == '"' || c == ',' || c == ';' || c == '\\')
            failf("set_cookie: the value of %s may not hold spaces, quotes, commas, semicolons, backslashes or other characters than ASCII; use quote_url(value)", name);
    }
    Str *line = rt_cat(rt_cat(rt_cat(name, S("=")), value), S("; Path=/"));
    if (maxAge) line = rt_cat(rt_cat(line, S("; Max-Age=")), showInt(*maxAge > 0 ? *maxAge : 0));
    line = rt_cat(line, S("; HttpOnly; SameSite=Lax; Secure"));
    u64 *old = map_find(headers, (u64)S("Set-Cookie"));
    if (old) line = rt_cat(rt_cat((Str *)*old, S("\n")), line);
    map_set(headers, (u64)S("Set-Cookie"), (u64)line);
}
