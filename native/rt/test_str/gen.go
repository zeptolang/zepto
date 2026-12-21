//go:build ignore

// Reference answers for native/rt/strings.c and native/rt/fmt.c, from Go itself.
//
//	go run gen.go [-seed N] [-n CASES] | ./harness
//
// Every line is one case, fields separated by tabs: the group, the function, its arguments and
// the answer Go gives. A string argument is "-" and the hex of its bytes, an int is decimal, a
// float the hex of its bits, a list of strings "L" and its strings joined by ",". An answer is
// "s" and hex (a string), "i" and decimal (an int or bool), "f" and hex bits (a float), "l" and
// strings joined by "," (a list or tuple of strings), "n" (none), or "!" and the hex of the error.
// The functions between the "from runtime/rt.go" lines are copied from there unchanged: keep them
// in step.
package main

import (
	"bufio"
	hx "encoding/hex"
	"flag"
	"fmt"
	"math"
	"math/big"
	"math/rand/v2"
	"os"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"unicode"
	"unicode/utf8"
	"unsafe"
)

type Big = big.Int

type List[T any] struct{ a []T }

type Opt[T any] struct {
	v  T
	ok bool
}

type Tup3[A, B, C any] struct {
	F0 A
	F1 B
	F2 C
}

type zeptoError string

func fail(m string)                 { panic(zeptoError(m)) }
func failf(format string, a ...any) { panic(zeptoError(fmt.Sprintf(format, a...))) }

func errorText(r any) string {
	switch r := r.(type) {
	case zeptoError:
		return string(r)
	case runtime.Error:
		s := strings.TrimPrefix(r.Error(), "runtime error: ")
		return strings.Replace(s, "integer divide by zero", "division by zero", 1)
	}
	return fmt.Sprint(r)
}

// --- from runtime/rt.go, unchanged ---

func bigOf(a int) *Big { return big.NewInt(int64(a)) }

func bigToInt(a *Big) int {
	if !a.IsInt64() {
		fail("the value does not fit in an int")
	}
	return int(a.Int64())
}

// --- text to numbers ---

func parseInt(s string, base int) (int, bool) {
	s = strings.TrimSpace(s)
	if base < 2 || base > 36 {
		fail("the base must be from 2 to 36")
	}
	low := strings.ToLower(s)
	for b, p := range map[int]string{16: "0x", 2: "0b", 8: "0o"} {
		if base == b {
			if t, ok := strings.CutPrefix(low, p); ok {
				s = t
			}
		}
	}
	n, err := strconv.ParseInt(s, base, 64)
	return int(n), err == nil
}

func strToIntBase(s string) int { return intBase(s, 10) }

func strToInt(s string) int {
	n, err := strconv.Atoi(s)
	if err == nil {
		return n
	}
	return intBase(s, 10)
}

func intBase(s string, base int) int {
	n, ok := parseInt(s, base)
	if !ok {
		if _, isBig := new(Big).SetString(strings.TrimSpace(s), base); isBig {
			failf("%s does not fit in an int (use big)", strings.TrimSpace(s))
		}
		failf("invalid number for int: %s", quote(s))
	}
	return n
}

func bigBase(s string, base int) *Big {
	t := strings.TrimSpace(s)
	b, ok := new(Big).SetString(t, base)
	if !ok || strings.Contains(t, "_") {
		failf("invalid number for big: %s", quote(s))
	}
	return b
}

func strToBig(s string) *Big { return bigBase(s, 10) }

func parseFloat(s string) (float64, bool) {
	s = strings.TrimSpace(s)
	f, err := strconv.ParseFloat(s, 64)
	if err != nil && !math.IsInf(f, 0) || strings.ContainsAny(s, "_xXpP") {
		return 0, false
	}
	return f, true
}

func strToFloat(s string) float64 {
	f, ok := parseFloat(s)
	if !ok {
		failf("invalid number for float: %s", quote(s))
	}
	return f
}

func parse_int(s string) Opt[int] {
	if n, ok := parseInt(s, 10); ok {
		return Opt[int]{n, true}
	}
	return Opt[int]{}
}

func parse_float(s string) Opt[float64] {
	if f, ok := parseFloat(s); ok {
		return Opt[float64]{f, true}
	}
	return Opt[float64]{}
}

func showFloat(f float64) string {
	switch {
	case math.IsNaN(f):
		return "nan"
	case math.IsInf(f, 1):
		return "inf"
	case math.IsInf(f, -1):
		return "-inf"
	}
	if a := math.Abs(f); a != 0 && (a < 1e-4 || a >= 1e16) {
		return strconv.FormatFloat(f, 'e', -1, 64)
	}
	s := strconv.FormatFloat(f, 'f', -1, 64)
	if !strings.Contains(s, ".") {
		s += ".0"
	}
	return s
}

func quote(s string) string {
	q := byte('\'')
	if strings.Contains(s, "'") && !strings.Contains(s, `"`) {
		q = '"'
	}
	b := []byte{q}
	for i := 0; i < len(s); {
		r, n := utf8.DecodeRuneInString(s[i:])
		switch {
		case r == rune(q) || r == '\\':
			b = append(b, '\\', byte(r))
		case r == '\n':
			b = append(b, `\n`...)
		case r == '\t':
			b = append(b, `\t`...)
		case r == '\r':
			b = append(b, `\r`...)
		case r < 32 || r == 127 || r == utf8.RuneError && n == 1:
			b = fmt.Appendf(b, `\x%02x`, s[i])
		default:
			b = append(b, s[i:i+n]...)
		}
		i += n
	}
	return string(append(b, q))
}

const (
	noBound = iota
	fromStart
	fromEnd
)

// bounds works out a slice as Python does, except that a computed negative bound is an error.
func bounds(n, a, ka, b, kb, step int) (lo, hi int) {
	if step == 0 {
		fail("a slice step cannot be 0")
	}
	low, high := 0, n
	if step < 0 {
		low, high = -1, n-1
	}
	fix := func(x, k, def int) int {
		switch {
		case k == noBound:
			return def
		case k == fromEnd:
			x += n
		case x < 0:
			failf("negative slice bound %d", x)
		}
		return min(max(x, low), high)
	}
	if step > 0 {
		return fix(a, ka, low), fix(b, kb, high)
	}
	return fix(a, ka, high), fix(b, kb, low)
}

// --- strings ---

func strAt(s string, i int) string {
	if uint(i) >= uint(len(s)) {
		badIndex(i, len(s))
	}
	return s[i : i+1]
}

func byteAt(s string, i int) byte {
	if uint(i) >= uint(len(s)) {
		badIndex(i, len(s))
	}
	return s[i]
}

func badIndex(i, n int) { failf("index out of range [%d] with length %d", i, n) }

func strBack(s string, i int) string { return strAt(s, len(s)+i) }

func strSlice(s string, a, ka, b, kb, step int) string {
	lo, hi := bounds(len(s), a, ka, b, kb, step)
	if step == 1 {
		if hi <= lo {
			return ""
		}
		return s[lo:hi]
	}
	if step == -1 && ka == noBound && kb == noBound { // reverse whole characters
		r := make([]byte, 0, len(s))
		for len(s) > 0 {
			_, n := utf8.DecodeLastRuneInString(s)
			r = append(r, s[len(s)-n:]...)
			s = s[:len(s)-n]
		}
		return string(r)
	}
	var r []byte
	for i := lo; step > 0 && i < hi || step < 0 && i > hi; i += step {
		r = append(r, s[i])
	}
	return string(r)
}

type strIter struct {
	s, c string
	i    int
}

func (it *strIter) next() bool {
	if it.i >= len(it.s) {
		return false
	}
	n := 1
	if it.s[it.i] >= utf8.RuneSelf {
		_, n = utf8.DecodeRuneInString(it.s[it.i:])
	}
	it.c = it.s[it.i : it.i+n]
	it.i += n
	return true
}

func strChars(s string) *List[string] {
	l := &List[string]{make([]string, 0, len(s))}
	for it := (strIter{s: s}); it.next(); {
		l.a = append(l.a, it.c)
	}
	return l
}

// Building a string with s += x in a loop is fast: buffers of recent results are kept, and a
// string that still ends where its buffer ends is extended in place. Only bytes that no
// string refers to yet are written.
var (
	catBufs [8][]byte
	catNext int
	catLock sync.Mutex
)

func strCat(a, b string) string {
	if len(a) < 256 || b == "" {
		return a + b
	}
	if !catLock.TryLock() { // another request is building a string
		return a + b
	}
	defer catLock.Unlock()
	p := unsafe.StringData(a)
	for i := range catBufs {
		if c := &catBufs[i]; len(*c) == len(a) && unsafe.SliceData(*c) == p {
			*c = append(*c, b...)
			return unsafe.String(unsafe.SliceData(*c), len(*c))
		}
	}
	buf := append(append(make([]byte, 0, 2*(len(a)+len(b))), a...), b...)
	catBufs[catNext] = buf
	catNext = (catNext + 1) % len(catBufs)
	return unsafe.String(unsafe.SliceData(buf), len(buf))
}

func strRepeat(s string, n int) string { return strings.Repeat(s, max(n, 0)) }

// strHasLower is sub in s.lower(), without making the lower-case copy for plain ASCII text.
func strHasLower(s, sub string) bool {
	if sub == "" {
		return true
	}
	c := sub[0]
	if c >= utf8.RuneSelf {
		return strings.Contains(strings.ToLower(s), sub)
	}
	for i := 0; i < len(s); i++ {
		b := s[i]
		if b >= utf8.RuneSelf {
			return strings.Contains(strings.ToLower(s), sub)
		}
		if b >= 'A' && b <= 'Z' {
			b += 'a' - 'A'
		}
		if b == c && len(s)-i >= len(sub) {
			j := 1
			for ; j < len(sub); j++ {
				b := s[i+j]
				if b >= 'A' && b <= 'Z' {
					b += 'a' - 'A'
				}
				if b != sub[j] {
					break
				}
			}
			if j == len(sub) {
				return true
			}
		}
	}
	return false
}

func strHas(s, sub string) bool { return strings.Contains(s, sub) }

func ord(s string) int {
	if len(s) == 1 {
		return int(s[0])
	}
	r, n := utf8.DecodeRuneInString(s)
	if n == 0 || n != len(s) {
		failf("ord needs exactly one character, got %s", quote(s))
	}
	return int(r)
}

func chr(n int) string {
	if n < 0 || n > 0x10FFFF {
		failf("chr: %d is not a code point", n)
	}
	return string(rune(n))
}

func hex(n int) string { return baseText(n, 16, "0x") }
func bin(n int) string { return baseText(n, 2, "0b") }
func oct(n int) string { return baseText(n, 8, "0o") }

func baseText(n, base int, prefix string) string {
	if n < 0 {
		return "-" + prefix + strconv.FormatInt(int64(n), base)[1:]
	}
	return prefix + strconv.FormatInt(int64(n), base)
}

func str_split(s string) *List[string] { return &List[string]{strings.Fields(s)} }

func str_split_(s, sep string) *List[string] { return str_split__(s, sep, -1) }

func str_split__(s, sep string, n int) *List[string] {
	if sep == "" {
		fail("empty separator (use list(s) for the characters)")
	}
	if n < 0 {
		return &List[string]{strings.Split(s, sep)}
	}
	return &List[string]{strings.SplitN(s, sep, n+1)}
}

func str_splitlines(s string) *List[string] {
	l := &List[string]{}
	for s != "" {
		i := strings.IndexByte(s, '\n')
		if i < 0 {
			l.a = append(l.a, strings.TrimSuffix(s, "\r"))
			break
		}
		l.a = append(l.a, strings.TrimSuffix(s[:i], "\r"))
		s = s[i+1:]
	}
	return l
}

func str_strip(s string) string                 { return strings.TrimSpace(s) }
func str_lstrip(s string) string                { return strings.TrimLeftFunc(s, unicode.IsSpace) }
func str_rstrip(s string) string                { return strings.TrimRightFunc(s, unicode.IsSpace) }
func str_strip_(s, c string) string             { return strings.Trim(s, c) }
func str_lstrip_(s, c string) string            { return strings.TrimLeft(s, c) }
func str_rstrip_(s, c string) string            { return strings.TrimRight(s, c) }
func str_join(s string, l *List[string]) string { return strings.Join(l.a, s) }
func str_replace(s, a, b string) string         { return strings.ReplaceAll(s, a, b) }
func str_replace_(s, a, b string, n int) string { return strings.Replace(s, a, b, n) }
func str_find(s, x string) int                  { return strings.Index(s, x) }
func str_rfind(s, x string) int                 { return strings.LastIndex(s, x) }

func str_find_(s, x string, from int) int {
	if from < 0 {
		failf("negative start %d", from)
	}
	if from > len(s) {
		return -1
	}
	if i := strings.Index(s[from:], x); i >= 0 {
		return i + from
	}
	return -1
}

func str_count(s, x string) int {
	if x == "" {
		return utf8.RuneCountInString(s) + 1
	}
	return strings.Count(s, x)
}

func str_startswith(s, x string) bool     { return strings.HasPrefix(s, x) }
func str_endswith(s, x string) bool       { return strings.HasSuffix(s, x) }
func str_removeprefix(s, x string) string { return strings.TrimPrefix(s, x) }
func str_removesuffix(s, x string) string { return strings.TrimSuffix(s, x) }
func str_upper(s string) string           { return strings.ToUpper(s) }
func str_lower(s string) string           { return strings.ToLower(s) }

func str_capitalize(s string) string {
	_, n := utf8.DecodeRuneInString(s)
	return strings.ToUpper(s[:n]) + strings.ToLower(s[n:])
}

func str_partition(s, sep string) Tup3[string, string, string] {
	if a, b, ok := strings.Cut(s, sep); ok {
		return Tup3[string, string, string]{a, sep, b}
	}
	return Tup3[string, string, string]{s, "", ""}
}

func str_bytes(s string) *List[int] {
	l := &List[int]{make([]int, len(s))}
	for i := range l.a {
		l.a[i] = int(s[i])
	}
	return l
}

func allBytes(s string, f func(c byte) bool) bool {
	for i := 0; i < len(s); i++ {
		if !f(s[i]) {
			return false
		}
	}
	return s != ""
}

func isLower(c byte) bool { return c >= 'a' && c <= 'z' }
func isUpper(c byte) bool { return c >= 'A' && c <= 'Z' }
func isDig(c byte) bool   { return c >= '0' && c <= '9' }

func str_isdigit(s string) bool { return allBytes(s, isDig) }
func str_isalpha(s string) bool {
	return allBytes(s, func(c byte) bool { return isLower(c) || isUpper(c) })
}
func str_isalnum(s string) bool {
	return allBytes(s, func(c byte) bool { return isLower(c) || isUpper(c) || isDig(c) })
}
func str_isspace(s string) bool {
	return allBytes(s, func(c byte) bool { return c == ' ' || c >= 9 && c <= 13 })
}
func str_isupper(s string) bool {
	return strings.ContainsFunc(s, func(r rune) bool { return r < 128 && isUpper(byte(r)) }) && !strings.ContainsFunc(s, func(r rune) bool { return r < 128 && isLower(byte(r)) })
}
func str_islower(s string) bool {
	return strings.ContainsFunc(s, func(r rune) bool { return r < 128 && isLower(byte(r)) }) && !strings.ContainsFunc(s, func(r rune) bool { return r < 128 && isUpper(byte(r)) })
}

func pad(s, fill string, align byte, width int) string {
	n := width - utf8.RuneCountInString(s)
	if n <= 0 {
		return s
	}
	switch align {
	case '<':
		return s + strings.Repeat(fill, n)
	case '^':
		return strings.Repeat(fill, n/2) + s + strings.Repeat(fill, n-n/2)
	}
	return strings.Repeat(fill, n) + s
}

func str_ljust(s string, n int) string            { return pad(s, " ", '<', n) }
func str_rjust(s string, n int) string            { return pad(s, " ", '>', n) }
func str_center(s string, n int) string           { return str_center_(s, n, " ") }
func str_ljust_(s string, n int, f string) string { return pad(s, f, '<', n) }
func str_rjust_(s string, n int, f string) string { return pad(s, f, '>', n) }

// center puts the extra space on the left when the width is odd, as Python does.
func str_center_(s string, w int, f string) string {
	n := w - utf8.RuneCountInString(s)
	if n <= 0 {
		return s
	}
	left := n/2 + n&w&1
	return strings.Repeat(f, left) + s + strings.Repeat(f, n-left)
}

func str_zfill(s string, n int) string {
	if s != "" && (s[0] == '-' || s[0] == '+') {
		return s[:1] + pad(s[1:], "0", '>', n-1)
	}
	return pad(s, "0", '>', n)
}

// --- f-string formats ---

type spec struct {
	fill  string
	align byte
	sign  byte
	alt   bool
	zero  bool
	width int
	comma byte
	prec  int
	typ   byte
}

// number lays out a sign, an optional prefix and digits.
func (f spec) number(neg bool, prefix, digits string) string {
	sign := ""
	if neg {
		sign = "-"
	} else if f.sign == '+' || f.sign == ' ' {
		sign = string(f.sign)
	}
	group := func(d string) string {
		if f.comma == 0 {
			return d
		}
		end := 0
		for end < len(d) && isAlnum(d[end]) && d[end] != 'e' {
			end++
		}
		step := 3
		if f.typ == 'x' || f.typ == 'X' || f.typ == 'b' || f.typ == 'o' {
			step = 4
			end = len(d)
		}
		s := d[:end]
		var parts []string
		for len(s) > step {
			parts = append([]string{s[len(s)-step:]}, parts...)
			s = s[:len(s)-step]
		}
		return strings.Join(append([]string{s}, parts...), string(f.comma)) + d[end:]
	}
	sign += prefix
	body := group(digits)
	if f.zero && f.align == 0 || f.align == '=' {
		fill := f.fill
		if f.zero && f.align == 0 {
			fill = "0"
			for f.comma != 0 && len(sign)+len(group(digits)) < f.width {
				digits = "0" + digits
			}
			body = group(digits)
		}
		return sign + pad(body, fill, '>', f.width-len(sign))
	}
	align := f.align
	if align == 0 {
		align = '>'
	}
	return pad(sign+body, f.padFill(), align, f.width)
}

func (f spec) padFill() string {
	if f.zero && f.fill == " " {
		return "0"
	}
	return f.fill
}

func isAlnum(c byte) bool { return isDig(c) || isLower(c) || isUpper(c) }

func fmtInt(n int, f spec) string { return fmtBig(bigOf(n), f) }

func fmtBig(n *Big, f spec) string {
	if f.typ == 'c' {
		if f.align == 0 {
			f.align = '<'
		}
		return pad(chr(bigToInt(n)), f.fill, f.align, f.width)
	}
	base := map[byte]int{'x': 16, 'X': 16, 'b': 2, 'o': 8}[f.typ]
	prefix := ""
	if base == 0 {
		base = 10
	} else if f.alt {
		prefix = "0" + string(f.typ)
	}
	d := new(Big).Abs(n).Text(base)
	if f.typ == 'X' {
		d = strings.ToUpper(d)
	}
	return f.number(n.Sign() < 0, prefix, d)
}

func fmtFloat(x float64, f spec) string {
	neg := math.Signbit(x) && !math.IsNaN(x)
	a := math.Abs(x)
	if math.IsNaN(x) || math.IsInf(x, 0) {
		f.zero = false
		return f.number(neg, "", showFloat(a))
	}
	prec := f.prec
	if prec < 0 {
		prec = 6
	}
	var d string
	switch f.typ {
	case 'f', 'F':
		d = strconv.FormatFloat(a, 'f', prec, 64)
	case 'e', 'E':
		d = strconv.FormatFloat(a, f.typ, prec, 64)
	case '%':
		d = strconv.FormatFloat(a*100, 'f', prec, 64) + "%"
	case 'g', 'G':
		d = general(a, max(prec, 1), false)
		if f.typ == 'G' {
			d = strings.ToUpper(d)
		}
	default:
		if f.prec < 0 {
			d = showFloat(a)
		} else {
			d = general(a, max(prec, 1), true)
		}
	}
	return f.number(neg, "", d)
}

func general(a float64, prec int, point bool) string {
	s := strconv.FormatFloat(a, 'e', prec-1, 64)
	exp, _ := strconv.Atoi(s[strings.IndexByte(s, 'e')+1:])
	limit := prec
	if point {
		limit = prec - 1
	}
	trim := func(m string) string {
		if strings.Contains(m, ".") {
			m = strings.TrimRight(strings.TrimRight(m, "0"), ".")
		}
		return m
	}
	if exp < -4 || exp >= limit {
		i := strings.IndexByte(s, 'e')
		return trim(s[:i]) + s[i:]
	}
	d := trim(strconv.FormatFloat(a, 'f', max(prec-1-exp, 0), 64))
	if point && !strings.Contains(d, ".") {
		d += ".0"
	}
	return d
}

func fmtStr(s string, f spec) string {
	if f.prec >= 0 {
		i := 0
		for j := range s {
			if i == f.prec {
				s = s[:j]
				break
			}
			i++
		}
	}
	if f.align == 0 {
		f.align = '<'
	}
	return pad(s, f.padFill(), f.align, f.width)
}

// --- end of the copy ---

// --- cases ---

var (
	seed = flag.Uint64("seed", 1, "random seed")
	ncas = flag.Int("n", 300000, "cases per group")
	rng  *rand.Rand
	out  = bufio.NewWriterSize(os.Stdout, 1<<20)
)

func sx(s string) string { return "-" + hx.EncodeToString([]byte(s)) }
func ix(n int) string    { return strconv.Itoa(n) }
func bx(b bool) string {
	if b {
		return "i1"
	}
	return "i0"
}
func lx(l []string) string {
	e := make([]string, len(l))
	for i, s := range l {
		e[i] = hx.EncodeToString([]byte(s))
	}
	return "l" + strings.Join(e, ",")
}
func fbits(f float64) string { return fmt.Sprintf("%016x", math.Float64bits(f)) }

// run gives the answer of f, or its error.
func run(f func() string) (r string) {
	defer func() {
		if e := recover(); e != nil {
			r = "!" + hx.EncodeToString([]byte(errorText(e)))
		}
	}()
	return f()
}

func emit(group, op string, args []string, f func() string) {
	out.WriteString(group)
	out.WriteByte('\t')
	out.WriteString(op)
	for _, a := range args {
		out.WriteByte('\t')
		out.WriteString(a)
	}
	out.WriteByte('\t')
	out.WriteString(run(f))
	out.WriteByte('\n')
}

var ascii = []string{"a", "b", "c", "A", "B", "Z", "z", "0", "1", "9", " ", " ", "\t", "\n", "\r", "\v", "\f", "-", "+", "_", ".", "e", "E", "x", "X", "p", "'", "\"", "\\", ",", "ab", "aa", "\x00", "\x1f", "\x7f", "o", "O", "i", "I", "k", "K", "s"}

var multi = []string{"é", "É", "ß", "ẞ", "€", "𝄞", "İ", "ı", "ǅ", "ǆ", "ǈ", "Σ", "σ", "ς", "ﬀ", "\u0085", "\u00a0", "\u1680", "\u2000", "\u200a", "\u200b", "\u2028", "\u2029", "\u202f", "\u205f", "\u3000", "\ufeff", "\ufffd", "\u212a", "Ω", "ω", "ä", "Ä", "ǰ", "ͅ", "ᾈ", "ꞵ", "Ꞵ", "𐐀", "𐐨", "١", "µ", "ÿ", "Ÿ", "ɐ", "Ɐ", "ſ", "ﬃ", "Ⓐ", "ⓐ", "𞤀", "𞤢"}

var bad = []string{"\x80", "\xbf", "\xc0", "\xc1\xbf", "\xc2", "\xe2\x82", "\xed\xa0\x80", "\xed\xbf\xbf", "\xf4\x90\x80\x80", "\xf5", "\xff", "\xfe", "\xe0\x80\x80", "\xe0\x9f\xbf", "\xf0\x80\x80\x80", "\xf0\x8f\xbf\xbf", "\xf0\x9f\x98", "\xe2\x80", "\xc2\x20", "\xe2\x80\x20"}

func randRune() string {
	for {
		var r rune
		switch rng.IntN(4) {
		case 0:
			r = rune(0x80 + rng.IntN(0x780))
		case 1:
			r = rune(0x800 + rng.IntN(0xF800))
		case 2:
			r = rune(0x10000 + rng.IntN(0x100000))
		default:
			r = rune(0x80 + rng.IntN(0x3000))
		}
		if utf8.ValidRune(r) {
			return string(r)
		}
	}
}

// piece gives one piece of a string of the group's kind.
func piece(kind string) string {
	switch kind {
	case "ascii":
		return ascii[rng.IntN(len(ascii))]
	case "utf8":
		switch rng.IntN(4) {
		case 0, 1:
			return ascii[rng.IntN(len(ascii))]
		case 2:
			return multi[rng.IntN(len(multi))]
		}
		return randRune()
	case "invalid":
		switch rng.IntN(6) {
		case 0, 1:
			return ascii[rng.IntN(len(ascii))]
		case 2:
			return multi[rng.IntN(len(multi))]
		case 3:
			return bad[rng.IntN(len(bad))]
		case 4:
			return string([]byte{byte(0x80 + rng.IntN(0x80))})
		}
		m := multi[rng.IntN(len(multi))]
		return m[:1+rng.IntN(len(m))]
	}
	return piece([]string{"ascii", "utf8", "invalid"}[rng.IntN(3)])
}

func randStr(kind string) string {
	var n int
	switch kind {
	case "empty":
		if rng.IntN(2) == 0 {
			return ""
		}
		n = rng.IntN(3)
	case "long":
		n = 60 + rng.IntN(300)
		if rng.IntN(3) == 0 { // a pattern repeated, for overlapping matches
			p := randStr("ascii")
			if p == "" {
				p = "ab"
			}
			return strings.Repeat(p, n/len(p)+1)[:n] + randStr("utf8")
		}
	default:
		n = rng.IntN(13)
	}
	var b strings.Builder
	for range n {
		b.WriteString(piece(kind))
	}
	return b.String()
}

var patterns = []string{"a", "aa", "aaa", "ab", "aba", "abab", "ba", " ", "  ", "\n", "\r\n", "é", "\u2000", "\xff", "\xe2", ",", "-", "\ufffd"}

// needle gives a second string: often a part of s, so that it matches.
func needle(kind, s string) string {
	switch rng.IntN(10) {
	case 0, 1, 2, 3:
		if s != "" {
			i := rng.IntN(len(s))
			j := i + rng.IntN(min(len(s)-i, 4)+1)
			return s[i:j]
		}
	case 4, 5, 6:
		return patterns[rng.IntN(len(patterns))]
	case 7:
		return ""
	}
	if kind == "long" {
		kind = "utf8"
	}
	var b strings.Builder
	for range 1 + rng.IntN(3) {
		b.WriteString(piece(kind))
	}
	return b.String()
}

var extremes = []int{math.MinInt64, math.MaxInt64, math.MinInt64 + 1, math.MaxInt64 - 1, -1 << 62, 1 << 62, -1 << 32, 1 << 32}

func randIndex(n int) int {
	switch rng.IntN(10) {
	case 0:
		return extremes[rng.IntN(len(extremes))]
	case 1:
		return int(rng.Uint64())
	case 2, 3:
		return rng.IntN(101) - 50
	}
	return rng.IntN(n+7) - 3 - rng.IntN(2)*(n+3)
}

// randWidth avoids widths for which Go itself runs out of memory.
func randWidth() int {
	switch rng.IntN(20) {
	case 0:
		return -1 << 62
	case 1:
		return -rng.IntN(1 << 40)
	}
	return rng.IntN(46) - 5
}

func randFill() string {
	return []string{" ", " ", " ", "*", "0", "é", "€", "𝄞", "_", "ab", "", "\xff", "-"}[rng.IntN(13)]
}

func randBase() int {
	if rng.IntN(20) == 0 {
		return []int{0, 1, 37, -1, 100, math.MinInt64}[rng.IntN(6)]
	}
	if rng.IntN(2) == 0 {
		return []int{2, 8, 10, 16, 36}[rng.IntN(5)]
	}
	return 2 + rng.IntN(35)
}

func numStr() string {
	var b strings.Builder
	if rng.IntN(4) == 0 {
		b.WriteString([]string{" ", "\t", "\u00a0", "\n ", "\u3000"}[rng.IntN(5)])
	}
	if rng.IntN(3) == 0 {
		b.WriteString([]string{"-", "+", "--", "+-"}[rng.IntN(4)])
	}
	if rng.IntN(4) == 0 {
		b.WriteString([]string{"0x", "0X", "0b", "0B", "0o", "0O", "0"}[rng.IntN(7)])
	}
	digits := "0123456789"
	switch rng.IntN(5) {
	case 0:
		digits = "0123456789abcdefABCDEFxyzXYZ"
	case 1:
		digits = "01"
	case 2:
		digits = "0123456789_.eE+-"
	}
	n := rng.IntN(25)
	if rng.IntN(4) == 0 {
		n = 17 + rng.IntN(6)
	}
	for range n {
		b.WriteByte(digits[rng.IntN(len(digits))])
	}
	if rng.IntN(5) == 0 {
		b.WriteString([]string{".5", "e10", "e-400", "e400", "E+5", "p3", "_1", "\u212a", " ", "\xff"}[rng.IntN(10)])
	}
	if rng.IntN(4) == 0 {
		b.WriteString([]string{" ", "\t", "\u2000", "\r\n"}[rng.IntN(4)])
	}
	if rng.IntN(15) == 0 {
		return []string{"inf", "-Inf", "+INF", "infinity", "nan", "NaN", "-nan", "1e308", "1.8e308", "-1.8e308", "4.9e-324", "2e-324", "0x1p3", "1_000", ".", "-.5", "5.", "9223372036854775807", "9223372036854775808", "-9223372036854775808", "-9223372036854775809", "18446744073709551616", "0x7fffffffffffffff", "0x8000000000000000", "-0x8000000000000000", "0b1111", "0o777", "0x-1", "0x+f", "zz", "Zz"}[rng.IntN(31)]
	}
	return b.String()
}

func randFloat() float64 {
	switch rng.IntN(8) {
	case 0:
		return math.Float64frombits(rng.Uint64())
	case 1:
		return []float64{0, math.Copysign(0, -1), math.Inf(1), math.Inf(-1), math.NaN(), -math.NaN(), 1e16, 1e-4, 9.9999e-5, 0.5, 1.5, 2.5, 1e300, 5e-324, 123456789.125, 0.1, 1e21, 1e22, 999999.5, 9.5, 0.00001234}[rng.IntN(21)]
	case 2:
		return float64(rng.IntN(20001)-10000) / 8
	case 3:
		return (rng.Float64() - 0.5) * math.Pow(10, float64(rng.IntN(40)-20))
	}
	return (rng.Float64() - 0.5) * math.Pow(10, float64(rng.IntN(600)-300))
}

func randBig() string {
	var b strings.Builder
	if rng.IntN(2) == 0 {
		b.WriteByte('-')
	}
	n := 1 + rng.IntN(40)
	for i := range n {
		c := byte('0' + rng.IntN(10))
		if i == 0 && n > 1 && c == '0' {
			c = '1'
		}
		b.WriteByte(c)
	}
	return b.String()
}

func flagsOf(f spec) int {
	a := 0
	if f.alt {
		a = 1
	}
	z := 0
	if f.zero {
		z = 1
	}
	return int(f.align) | int(f.sign)<<8 | int(f.typ)<<16 | int(f.comma)<<24 | a<<32 | z<<33
}

func randSpec(types string) spec {
	f := spec{fill: randFill(), prec: -1}
	f.align = "\x00\x00<>^="[rng.IntN(6)]
	f.sign = "\x00\x00+- "[rng.IntN(5)]
	f.typ = types[rng.IntN(len(types))]
	f.comma = "\x00\x00,_"[rng.IntN(4)]
	f.alt = rng.IntN(3) == 0
	f.zero = rng.IntN(3) == 0
	f.width = rng.IntN(31)
	if rng.IntN(3) == 0 {
		f.width = 0
	}
	if rng.IntN(2) == 0 {
		f.prec = rng.IntN(13)
		if rng.IntN(8) == 0 {
			f.prec = rng.IntN(41)
		}
	}
	return f
}

func specArgs(f spec) []string {
	return []string{sx(f.fill), ix(flagsOf(f)), ix(f.width), ix(f.prec)}
}

// strCases adds one case of a function on strings of the given kind.
func strCase(g string) {
	s := randStr(g)
	t := needle(g, s)
	i := randIndex(len(s))
	switch rng.IntN(62) {
	case 0:
		emit(g, "quote", []string{sx(s)}, func() string { return "s" + hx.EncodeToString([]byte(quote(s))) })
	case 1:
		emit(g, "strAt", []string{sx(s), ix(i)}, func() string { return hs(strAt(s, i)) })
	case 2:
		emit(g, "byteAt", []string{sx(s), ix(i)}, func() string { return "i" + ix(int(byteAt(s, i))) })
	case 3:
		emit(g, "strBack", []string{sx(s), ix(i)}, func() string { return hs(strBack(s, i)) })
	case 4, 5, 6:
		a, b := randIndex(len(s)), randIndex(len(s))
		ka, kb := rng.IntN(3), rng.IntN(3)
		step := []int{1, 1, 1, -1, -1, 2, -2, 3, -3, 0, 5, -7}[rng.IntN(12)]
		if rng.IntN(15) == 0 {
			step = extremes[rng.IntN(len(extremes))]
		}
		emit(g, "strSlice", []string{sx(s), ix(a), ix(ka), ix(b), ix(kb), ix(step)}, func() string { return hs(strSlice(s, a, ka, b, kb, step)) })
	case 7:
		emit(g, "strChars", []string{sx(s)}, func() string { return lx(strChars(s).a) })
	case 8:
		emit(g, "strCat", []string{sx(s), sx(t)}, func() string { return hs(strCat(s, t)) })
	case 9:
		n := rng.IntN(16) - 3
		if rng.IntN(20) == 0 { // too long for Go and C alike: the same error
			n = extremes[rng.IntN(len(extremes))]
			if n > 1000 && n < 1<<62 {
				n = math.MaxInt64
			}
			if len(s) == 1 {
				s += "x"
			}
		}
		emit(g, "strRepeat", []string{sx(s), ix(n)}, func() string { return hs(strRepeat(s, n)) })
	case 10:
		if rng.IntN(2) == 0 {
			t = strings.ToLower(t)
		}
		emit(g, "strHasLower", []string{sx(s), sx(t)}, func() string { return bx(strHasLower(s, t)) })
	case 11:
		emit(g, "strHas", []string{sx(s), sx(t)}, func() string { return bx(strHas(s, t)) })
	case 12:
		if len(s) > 0 && rng.IntN(2) == 0 {
			s = string([]rune(s)[:1])
		}
		emit(g, "ord", []string{sx(s)}, func() string { return "i" + ix(ord(s)) })
	case 13:
		n := rng.IntN(0x110010) - 8
		if rng.IntN(10) == 0 {
			n = randIndex(5)
		}
		emit(g, "chr", []string{ix(n)}, func() string { return hs(chr(n)) })
	case 14:
		emit(g, "hex", []string{ix(i)}, func() string { return hs(hex(i)) })
	case 15:
		emit(g, "bin", []string{ix(i)}, func() string { return hs(bin(i)) })
	case 16:
		emit(g, "oct", []string{ix(i)}, func() string { return hs(oct(i)) })
	case 17:
		emit(g, "str_split", []string{sx(s)}, func() string { return lx(str_split(s).a) })
	case 18:
		emit(g, "str_split_", []string{sx(s), sx(t)}, func() string { return lx(str_split_(s, t).a) })
	case 19:
		n := rng.IntN(6) - 2
		if rng.IntN(10) == 0 {
			n = extremes[rng.IntN(len(extremes))]
		}
		emit(g, "str_split__", []string{sx(s), sx(t), ix(n)}, func() string { return lx(str_split__(s, t, n).a) })
	case 20:
		emit(g, "str_splitlines", []string{sx(s)}, func() string { return lx(str_splitlines(s).a) })
	case 21:
		emit(g, "str_strip", []string{sx(s)}, func() string { return hs(str_strip(s)) })
	case 22:
		emit(g, "str_lstrip", []string{sx(s)}, func() string { return hs(str_lstrip(s)) })
	case 23:
		emit(g, "str_rstrip", []string{sx(s)}, func() string { return hs(str_rstrip(s)) })
	case 24:
		emit(g, "str_strip_", []string{sx(s), sx(t)}, func() string { return hs(str_strip_(s, t)) })
	case 25:
		emit(g, "str_lstrip_", []string{sx(s), sx(t)}, func() string { return hs(str_lstrip_(s, t)) })
	case 26:
		emit(g, "str_rstrip_", []string{sx(s), sx(t)}, func() string { return hs(str_rstrip_(s, t)) })
	case 27:
		l := strings.Split(s, "a")
		if rng.IntN(5) == 0 {
			l = nil
		}
		e := make([]string, len(l))
		for k, x := range l {
			e[k] = hx.EncodeToString([]byte(x))
		}
		emit(g, "str_join", []string{sx(t), "L" + strings.Join(e, ",")}, func() string { return hs(str_join(t, &List[string]{l})) })
	case 28:
		u := needle(g, s)
		emit(g, "str_replace", []string{sx(s), sx(t), sx(u)}, func() string { return hs(str_replace(s, t, u)) })
	case 29:
		u := needle(g, s)
		n := rng.IntN(6) - 2
		emit(g, "str_replace_", []string{sx(s), sx(t), sx(u), ix(n)}, func() string { return hs(str_replace_(s, t, u, n)) })
	case 30:
		emit(g, "str_find", []string{sx(s), sx(t)}, func() string { return "i" + ix(str_find(s, t)) })
	case 31:
		emit(g, "str_rfind", []string{sx(s), sx(t)}, func() string { return "i" + ix(str_rfind(s, t)) })
	case 32:
		emit(g, "str_find_", []string{sx(s), sx(t), ix(i)}, func() string { return "i" + ix(str_find_(s, t, i)) })
	case 33:
		emit(g, "str_count", []string{sx(s), sx(t)}, func() string { return "i" + ix(str_count(s, t)) })
	case 34:
		emit(g, "str_startswith", []string{sx(s), sx(t)}, func() string { return bx(str_startswith(s, t)) })
	case 35:
		emit(g, "str_endswith", []string{sx(s), sx(t)}, func() string { return bx(str_endswith(s, t)) })
	case 36:
		emit(g, "str_removeprefix", []string{sx(s), sx(t)}, func() string { return hs(str_removeprefix(s, t)) })
	case 37:
		emit(g, "str_removesuffix", []string{sx(s), sx(t)}, func() string { return hs(str_removesuffix(s, t)) })
	case 38, 39:
		emit(g, "str_upper", []string{sx(s)}, func() string { return hs(str_upper(s)) })
	case 40, 41:
		emit(g, "str_lower", []string{sx(s)}, func() string { return hs(str_lower(s)) })
	case 42:
		emit(g, "str_capitalize", []string{sx(s)}, func() string { return hs(str_capitalize(s)) })
	case 43:
		emit(g, "str_partition", []string{sx(s), sx(t)}, func() string {
			p := str_partition(s, t)
			return lx([]string{p.F0, p.F1, p.F2})
		})
	case 44:
		emit(g, "str_bytes", []string{sx(s)}, func() string {
			l := str_bytes(s).a
			e := make([]string, len(l))
			for k, x := range l {
				e[k] = ix(x)
			}
			return "b" + strings.Join(e, ",")
		})
	case 45:
		emit(g, "str_isdigit", []string{sx(s)}, func() string { return bx(str_isdigit(s)) })
	case 46:
		emit(g, "str_isalpha", []string{sx(s)}, func() string { return bx(str_isalpha(s)) })
	case 47:
		emit(g, "str_isalnum", []string{sx(s)}, func() string { return bx(str_isalnum(s)) })
	case 48:
		emit(g, "str_isspace", []string{sx(s)}, func() string { return bx(str_isspace(s)) })
	case 49:
		emit(g, "str_isupper", []string{sx(s)}, func() string { return bx(str_isupper(s)) })
	case 50:
		emit(g, "str_islower", []string{sx(s)}, func() string { return bx(str_islower(s)) })
	case 51, 52, 53:
		w := randWidth()
		op := []string{"str_ljust", "str_rjust", "str_center", "str_zfill"}[rng.IntN(4)]
		if op == "str_zfill" && rng.IntN(2) == 0 {
			s = "-+"[rng.IntN(2):][:1] + s
		}
		emit(g, op, []string{sx(s), ix(w)}, func() string {
			switch op {
			case "str_ljust":
				return hs(str_ljust(s, w))
			case "str_rjust":
				return hs(str_rjust(s, w))
			case "str_center":
				return hs(str_center(s, w))
			}
			return hs(str_zfill(s, w))
		})
	case 54, 55:
		w := randWidth()
		f := randFill()
		if rng.IntN(30) == 0 {
			f, w = "", extremes[rng.IntN(len(extremes))]
		}
		if rng.IntN(40) == 0 {
			f, w = "ab", math.MaxInt64
		}
		op := []string{"str_ljust_", "str_rjust_", "str_center_"}[rng.IntN(3)]
		if op == "str_center_" && w == math.MaxInt64 && f != "" {
			w = 7
		}
		emit(g, op, []string{sx(s), ix(w), sx(f)}, func() string {
			switch op {
			case "str_ljust_":
				return hs(str_ljust_(s, w, f))
			case "str_rjust_":
				return hs(str_rjust_(s, w, f))
			}
			return hs(str_center_(s, w, f))
		})
	case 56:
		j := rng.IntN(len(s) + 1)
		emit(g, "strRuneLen", []string{sx(s), ix(j)}, func() string {
			if j >= len(s) {
				return "i0"
			}
			n := 1
			if s[j] >= utf8.RuneSelf {
				_, n = utf8.DecodeRuneInString(s[j:])
			}
			return "i" + ix(n)
		})
	case 57:
		// s += x from a long string, twice from the same left side: the second must not see the first.
		a := s + strings.Repeat("x", 256)
		u := needle(g, s) + "y"
		emit(g, "catTwice", []string{sx(a), sx(t), sx(u)}, func() string {
			x := strCat(a, t)
			y := strCat(x, u)
			z := strCat(x, t+u)
			w := strCat(y, u)
			return lx([]string{x, y, z, w})
		})
	default: // the f-string format of a string
		f := randSpec("\x00s")
		emit(g, "fmtStr", append([]string{sx(s)}, specArgs(f)...), func() string { return hs(fmtStr(s, f)) })
	}
}

func hs(s string) string { return "s" + hx.EncodeToString([]byte(s)) }

func numCase(g string) {
	s := numStr()
	switch rng.IntN(6) {
	case 0:
		emit(g, "strToInt", []string{sx(s)}, func() string { return "i" + ix(strToInt(s)) })
	case 1, 2:
		b := randBase()
		emit(g, "intBase", []string{sx(s), ix(b)}, func() string { return "i" + ix(intBase(s, b)) })
	case 3:
		emit(g, "parse_int", []string{sx(s)}, func() string {
			o := parse_int(s)
			if !o.ok {
				return "n"
			}
			return "i" + ix(o.v)
		})
	case 4:
		emit(g, "parse_float", []string{sx(s)}, func() string {
			o := parse_float(s)
			if !o.ok {
				return "n"
			}
			return "f" + fbits(o.v)
		})
	default:
		emit(g, "strToFloat", []string{sx(s)}, func() string { return "f" + fbits(strToFloat(s)) })
	}
}

func fmtCase(g string) {
	switch rng.IntN(4) {
	case 0:
		f := randSpec("\x00\x00dxXbocn")
		n := randIndex(100)
		if f.typ == 'c' && rng.IntN(5) != 0 {
			n = rng.IntN(0x110000)
		}
		emit(g, "fmtInt", append([]string{ix(n)}, specArgs(f)...), func() string { return hs(fmtInt(n, f)) })
	case 1:
		f := randSpec("\x00\x00dxXbocn")
		b := randBig()
		if f.typ == 'c' && rng.IntN(3) != 0 {
			b = ix(rng.IntN(0x110000))
		}
		n, _ := new(Big).SetString(b, 10)
		emit(g, "fmtBig", append([]string{sx(b)}, specArgs(f)...), func() string { return hs(fmtBig(n, f)) })
	default:
		f := randSpec("\x00\x00fFeE%gG")
		x := randFloat()
		emit(g, "fmtFloat", append([]string{fbits(x)}, specArgs(f)...), func() string { return hs(fmtFloat(x, f)) })
	}
}

// caseCases maps every code point through upper and lower, 64 at a time, then random mixes.
func caseCases(g string) {
	for r := rune(0); r <= unicode.MaxRune+64; r += 64 {
		var b strings.Builder
		for k := r; k < r+64; k++ {
			b.WriteRune(k) // surrogates and too large runes become U+FFFD
		}
		s := b.String()
		emit(g, "str_upper", []string{sx(s)}, func() string { return hs(str_upper(s)) })
		emit(g, "str_lower", []string{sx(s)}, func() string { return hs(str_lower(s)) })
	}
	for range *ncas - 2*(unicode.MaxRune/64) {
		s := randStr([]string{"utf8", "invalid"}[rng.IntN(2)])
		switch rng.IntN(4) {
		case 0:
			emit(g, "str_upper", []string{sx(s)}, func() string { return hs(str_upper(s)) })
		case 1:
			emit(g, "str_lower", []string{sx(s)}, func() string { return hs(str_lower(s)) })
		case 2:
			emit(g, "str_capitalize", []string{sx(s)}, func() string { return hs(str_capitalize(s)) })
		default:
			t := needle("utf8", s)
			emit(g, "strHasLower", []string{sx(s), sx(t)}, func() string { return bx(strHasLower(s, t)) })
		}
	}
}

func main() {
	flag.Parse()
	rng = rand.New(rand.NewPCG(*seed, 0x5eed))
	defer out.Flush()
	for _, g := range []string{"ascii", "utf8", "invalid", "empty", "long"} {
		for range *ncas {
			strCase(g)
		}
	}
	for range *ncas {
		numCase("numbers")
	}
	for range *ncas {
		fmtCase("formats")
	}
	caseCases("case")
	out.WriteString("END\n")
}
