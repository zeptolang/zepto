// Runtime of compiled Zepto programs. It is built together with the generated code.
package main

import (
	"bufio"
	"cmp"
	"errors"
	"fmt"
	"io"
	"math"
	"math/big"
	"math/bits"
	"os"
	"runtime"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"sync"
	"unicode"
	"unicode/utf8"
	"unsafe"
)

type Big = big.Int

// --- start, errors, input and output ---

var out = bufio.NewWriterSize(os.Stdout, 1<<16)

// zeptoError is what fail() and the checks in this file raise.
type zeptoError string

func fail(m string)                 { panic(zeptoError(m)) }
func failf(format string, a ...any) { panic(zeptoError(fmt.Sprintf(format, a...))) }
func unreachable() int              { panic("unreachable") }

func errorText(r any) string {
	switch r := r.(type) {
	case zeptoError:
		return string(r)
	case httpError:
		return r.msg
	case runtime.Error:
		s := strings.TrimPrefix(r.Error(), "runtime error: ")
		return strings.Replace(s, "integer divide by zero", "division by zero", 1)
	}
	return fmt.Sprint(r)
}

func main() {
	debug.SetGCPercent(400)
	if inTest {
		runTests()
	}
	if goCallsBack {
		lock.Lock()
	}
	defer func() {
		if r := recover(); r != nil {
			out.Flush()
			fmt.Fprintln(os.Stderr, "runtime error: "+errorText(r))
			pcs := make([]uintptr, 64)
			frames := runtime.CallersFrames(pcs[:runtime.Callers(1, pcs)])
			shown := 0
			for {
				f, more := frames.Next()
				if name := strings.TrimPrefix(f.Function, "main."); strings.HasSuffix(f.File, ".zepto") && shown < 8 {
					if i := strings.IndexByte(name, '_'); i >= 0 && i < 3 {
						name = name[i+1:]
					}
					if i := strings.Index(name, ".func"); i >= 0 {
						name = name[:i]
					}
					fmt.Fprintf(os.Stderr, "    at %s:%d in %s\n", zeptoFile(f.File), f.Line, name)
					shown++
				}
				if !more {
					break
				}
			}
			os.Exit(1)
		}
	}()
	initGlobals()
	f_main()
	out.Flush()
}

// zeptoFile is the name of a Zepto file as the compiler was given it: its path inside the program's
// folder. Go reports it below the folder in which this file was compiled.
func zeptoFile(path string) string { return strings.TrimPrefix(path, buildDir) }

var buildDir = func() string {
	_, here, _, _ := runtime.Caller(0)
	return here[:strings.LastIndexByte(here, '/')+1]
}()

// --- the border to Go packages ---

// While Zepto code runs it holds this lock; it is given up during calls into Go. So functions that
// Go calls from several threads, such as web request handlers, take turns.
var lock sync.RWMutex

func goEnter() { lock.Unlock() }
func goLeave() { lock.Lock() }

func flushOut() {
	if out.Buffered() > 0 {
		out.Flush()
	}
}

func failGo(err error) { fail(err.Error()) }

func goError(s string) error { return errors.New(s) }

func goPtr[T any](p *T) Opt[*T] { return Opt[*T]{p, p != nil} }

func addr[T any](v T) *T { return &v }

func goList[T any](s []T) *List[T] { return &List[T]{s} }

func goListMap[A, B any](s []A, f func(A) B) *List[B] {
	r := make([]B, len(s))
	for i, x := range s {
		r[i] = f(x)
	}
	return &List[B]{r}
}

func toGoList[A, B any](l *List[A], f func(A) B) []B { return goListMap(l.a, f).a }

// goMap copies a Go map in the order of its keys, because Go's own order is random.
func goMap[K, K2 comparable, V, V2 any](m map[K]V, fk func(K) K2, fv func(V) V2) *Map[K2, V2] {
	type pair struct {
		k K2
		v V
	}
	ps := make([]pair, 0, len(m))
	for k, v := range m {
		ps = append(ps, pair{fk(k), v})
	}
	slices.SortFunc(ps, func(a, b pair) int {
		switch x := any(a.k).(type) {
		case string:
			return cmp.Compare(x, any(b.k).(string))
		case int:
			return cmp.Compare(x, any(b.k).(int))
		}
		return cmp.Compare(fmt.Sprint(a.k), fmt.Sprint(b.k))
	})
	r := &Map[K2, V2]{}
	for _, p := range ps {
		r.set(p.k, fv(p.v))
	}
	return r
}

func toGoMap[K, K2 comparable, V, V2 any](m *Map[K, V], fk func(K) K2, fv func(V) V2) map[K2]V2 {
	r := make(map[K2]V2, m.len())
	for it := m.iter(); it.next(); {
		r[fk(it.k)] = fv(it.v)
	}
	return r
}

func fromUint(n uint64) int {
	if n > math.MaxInt64 {
		fail("the value does not fit in an int")
	}
	return int(n)
}

func sized[T ~int8 | ~int16 | ~int32 | ~int64 | ~uint | ~uint8 | ~uint16 | ~uint32 | ~uint64 | ~uintptr](n int) T {
	r := T(n)
	if int(r) != n || (r < 0) != (n < 0) {
		failf("%d does not fit in a Go %T", n, r)
	}
	return r
}

func showGo[T any](x T) string { return fmt.Sprint(x) }

func anyPlain[T any](x T) any { return x }

func anyList[T any](f func(T) any) func(*List[T]) any {
	return func(l *List[T]) any { return toGoList(l, f) }
}

func anyMap[K comparable, V any](f func(V) any) func(*Map[K, V]) any {
	return func(m *Map[K, V]) any { return toGoMap(m, func(k K) K { return k }, f) }
}

func anyOpt[T any](f func(T) any) func(Opt[T]) any {
	return func(o Opt[T]) any {
		if !o.ok {
			return nil
		}
		return f(o.v)
	}
}

func exit_(code int) {
	if inTest { // the other tests must still run
		failf("exit(%d) was called in a test", code)
	}
	out.Flush()
	os.Exit(code)
}

func printOut(sep, end string, xs ...string) {
	for i, x := range xs {
		if i > 0 {
			out.WriteString(sep)
		}
		out.WriteString(x)
	}
	out.WriteString(end)
}

func printErr(sep, end string, xs ...string) { os.Stderr.WriteString(strings.Join(xs, sep) + end) }

var (
	stdin     string
	stdinRead bool
)

func rest() string {
	if !stdinRead {
		b, _ := io.ReadAll(os.Stdin)
		stdin, stdinRead = string(b), true
	}
	return stdin
}

func read_all_() string {
	s := rest()
	stdin = ""
	return s
}

func read_lines_() *List[string] { return str_splitlines(read_all_()) }

func read_line_() Opt[string] {
	s := rest()
	if s == "" {
		return Opt[string]{}
	}
	i := strings.IndexByte(s, '\n')
	if i < 0 {
		i = len(s)
		stdin = ""
	} else {
		stdin = s[i+1:]
	}
	return Opt[string]{strings.TrimSuffix(s[:i], "\r"), true}
}

func input_() string {
	l := read_line_()
	if !l.ok {
		fail("end of input")
	}
	return l.v
}

// --- optionals and enums ---

type Opt[T any] struct {
	v  T
	ok bool
}

func (o Opt[T]) get() T {
	if !o.ok {
		fail("the value is none")
	}
	return o.v
}

func flat[T any](o Opt[Opt[T]]) Opt[T] { return o.v }

func is[V any](x any) bool { _, ok := x.(V); return ok }

func copyStruct[T any](p *T) *T { c := *p; return &c }

// hasValue checks the use of a global variable that a first value above it may reach through a function value.
func hasValue[T any](ok bool, v T, name string) T {
	if !ok {
		failf("the global `%s` is used before it has its first value", name)
	}
	return v
}

func splitCheck(have, want int) {
	if have != want {
		failf("expected %d values, got %d", want, have)
	}
}

// --- int: every operation checks for overflow ---

func overflow() int { fail("integer overflow (use big for larger values)"); return 0 }

func iadd(a, b int) int {
	c := a + b
	if (a^c)&(b^c) < 0 {
		overflow()
	}
	return c
}

func isub(a, b int) int {
	c := a - b
	if (a^b)&(a^c) < 0 {
		overflow()
	}
	return c
}

func imul(a, b int) int {
	if int(int32(a)) == a && int(int32(b)) == b {
		return a * b
	}
	return imulSlow(a, b)
}

func imulSlow(a, b int) int {
	c := a * b
	if a != 0 && (c/a != b || a == -1 && b == math.MinInt) {
		overflow()
	}
	return c
}

// listAt is xs[i] for an index that Go can compute when it compiles, such as xs[0 - 1] or xs[~1]: Go
// refuses a bad one of these, or reports another number, where it must be an ordinary runtime error.
func listAt[T any](l *List[T], i int) T {
	if i < 0 || i >= len(l.a) {
		failf("index out of range [%d] with length %d", i, len(l.a))
	}
	return l.a[i]
}

func ineg(a int) int {
	if a == math.MinInt {
		overflow()
	}
	return -a
}

func iabs(a int) int {
	if a < 0 {
		return ineg(a)
	}
	return a
}

func idiv(a, b int) int {
	q := iQuo(a, b)
	if a%b != 0 && (a < 0) != (b < 0) {
		q--
	}
	return q
}

func imod(a, b int) int {
	m := a % b
	if m != 0 && (m < 0) != (b < 0) {
		m += b
	}
	return m
}

func idivPos(a, b int) int {
	q := a / b
	if a%b < 0 {
		q--
	}
	return q
}

func imodPos(a, b int) int {
	m := a % b
	if m < 0 {
		m += b
	}
	return m
}

func iQuo(a, b int) int {
	if a == math.MinInt && b == -1 {
		overflow()
	}
	return a / b
}

func iRem(a, b int) int { return a % b }

func iDivMod(a, b int) Tup2[int, int] { return Tup2[int, int]{idiv(a, b), imod(a, b)} }

func ipow(a, b int) int {
	if b < 0 {
		fail("negative exponent for an integer power")
	}
	r := 1
	for {
		if b&1 == 1 {
			r = imul(r, a)
		}
		if b >>= 1; b == 0 {
			return r
		}
		a = imul(a, a)
	}
}

func ipowMod(a, b, m int) int {
	if b < 0 || m == 0 {
		fail("pow(a, b, m) needs b >= 0 and m != 0")
	}
	if m < 0 { // the result has the sign of m, as in Python
		if r := ipowMod(a, b, ineg(m)); r != 0 {
			return r + m
		}
		return 0
	}
	mul := func(x, y uint) uint {
		hi, lo := bits.Mul(x, y)
		_, r := bits.Div(hi, lo, uint(m))
		return r
	}
	r, x := uint(1)%uint(m), uint(imod(a, m))
	for ; b > 0; b >>= 1 {
		if b&1 == 1 {
			r = mul(r, x)
		}
		x = mul(x, x)
	}
	return int(r)
}

func ishl(a, n int) int {
	if n < 0 {
		fail("negative shift count")
	}
	if a == 0 {
		return 0
	}
	if n > 63 || a<<n>>n != a {
		overflow()
	}
	return a << n
}

func ishr(a, n int) int {
	if n < 0 {
		fail("negative shift count")
	}
	return a >> n
}

func iGCD(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	return iabs(a)
}

func iLCM(a, b int) int {
	if a == 0 || b == 0 {
		return 0
	}
	return iabs(imul(a/iGCD(a, b), b))
}

func isqrt(a int) int {
	if a < 0 {
		fail("isqrt of a negative number")
	}
	r := int(math.Sqrt(float64(a)))
	for r > 3037000499 || r*r > a {
		r--
	}
	for r < 3037000499 && (r+1)*(r+1) <= a {
		r++
	}
	return r
}

func both(a, b bool) bool   { return a && b }
func either(a, b bool) bool { return a || b }

func boolInt(b bool) int {
	if b {
		return 1
	}
	return 0
}

// --- big ---

func bigOf(a int) *Big { return big.NewInt(int64(a)) }

func bigLit(s string) *Big { b, _ := new(Big).SetString(s, 10); return b }

func bigAdd(a, b *Big) *Big { return new(Big).Add(a, b) }
func bigSub(a, b *Big) *Big { return new(Big).Sub(a, b) }
func bigMul(a, b *Big) *Big { return new(Big).Mul(a, b) }
func bigAnd(a, b *Big) *Big { return new(Big).And(a, b) }
func bigOr(a, b *Big) *Big  { return new(Big).Or(a, b) }
func bigXor(a, b *Big) *Big { return new(Big).Xor(a, b) }
func bigNot(a *Big) *Big    { return new(Big).Not(a) }
func bigNeg(a *Big) *Big    { return new(Big).Neg(a) }
func bigAbs(a *Big) *Big    { return new(Big).Abs(a) }

func nonZero(b *Big) {
	if b.Sign() == 0 {
		fail("division by zero")
	}
}

func bigDivMod(a, b *Big) Tup2[*Big, *Big] {
	nonZero(b)
	q, m := new(Big).QuoRem(a, b, new(Big))
	if m.Sign() != 0 && m.Sign() != b.Sign() {
		q.Sub(q, big.NewInt(1))
		m.Add(m, b)
	}
	return Tup2[*Big, *Big]{q, m}
}

func bigDiv(a, b *Big) *Big { return bigDivMod(a, b).F0 }
func bigMod(a, b *Big) *Big { return bigDivMod(a, b).F1 }
func bigQuo(a, b *Big) *Big { nonZero(b); return new(Big).Quo(a, b) }
func bigRem(a, b *Big) *Big { nonZero(b); return new(Big).Rem(a, b) }

func bigPow(a, b *Big) *Big {
	if b.Sign() < 0 {
		fail("negative exponent for an integer power")
	}
	return new(Big).Exp(a, b, nil)
}

func bigPowMod(a, b, m *Big) *Big {
	if b.Sign() < 0 || m.Sign() == 0 {
		fail("pow(a, b, m) needs b >= 0 and m != 0")
	}
	r := new(Big).Exp(a, b, new(Big).Abs(m))
	if m.Sign() < 0 && r.Sign() != 0 { // the result has the sign of m, as in Python
		r.Add(r, m)
	}
	return r
}

func bigShift(n int) uint {
	if n < 0 {
		fail("negative shift count")
	}
	return uint(n)
}

func bigShl(a *Big, n int) *Big { return new(Big).Lsh(a, bigShift(n)) }
func bigShr(a *Big, n int) *Big { return new(Big).Rsh(a, bigShift(n)) }

func bigGCD(a, b *Big) *Big {
	return new(Big).GCD(nil, nil, new(Big).Abs(a), new(Big).Abs(b))
}

func bigLCM(a, b *Big) *Big {
	if a.Sign() == 0 || b.Sign() == 0 {
		return new(Big)
	}
	q := new(Big).Quo(a, bigGCD(a, b))
	return q.Abs(q.Mul(q, b))
}

func bigSqrt(a *Big) *Big {
	if a.Sign() < 0 {
		fail("isqrt of a negative number")
	}
	return new(Big).Sqrt(a)
}

func bigToInt(a *Big) int {
	if !a.IsInt64() {
		fail("the value does not fit in an int")
	}
	return int(a.Int64())
}

// wrap64 keeps the low 64 bits as a signed number.
func wrap64(a *Big) int {
	return int(int64(new(Big).And(a, bigLit("18446744073709551615")).Uint64()))
}

func bigToFloat(a *Big) float64 { f, _ := new(big.Float).SetInt(a).Float64(); return f }

func floatToBig(f float64) *Big {
	if math.IsNaN(f) || math.IsInf(f, 0) {
		fail("cannot convert " + showFloat(f) + " to an integer")
	}
	b, _ := big.NewFloat(f).Int(nil)
	return b
}

// --- float ---

// fadd, fsub, fmul and fneg are for numbers that are written in the program: Go would compute them when it
// compiles, and refuse a result that is too large.
func fadd(a, b float64) float64 { return a + b }
func fsub(a, b float64) float64 { return a - b }
func fmul(a, b float64) float64 { return float64(a * b) }
func fneg(a float64) float64    { return -a }

func fdiv(a, b float64) float64 {
	if b == 0 {
		fail("division by zero")
	}
	return a / b
}

// fdivmod is a // b and a % b for floats, computed as Python does: the remainder has the sign of b, also
// when it is zero, and the quotient is the whole number below the exact one.
func fdivmod(a, b float64) (div, mod float64) {
	if b == 0 {
		fail("division by zero")
	}
	mod = math.Mod(a, b)
	div = (a - mod) / b
	if mod != 0 {
		if (b < 0) != (mod < 0) {
			mod += b
			div--
		}
	} else {
		mod = math.Copysign(0, b)
	}
	if div != 0 {
		whole := math.Floor(div)
		if div-whole > 0.5 {
			whole++
		}
		return whole, mod
	}
	return math.Copysign(0, a/b), mod
}

func fmod(a, b float64) float64 {
	_, m := fdivmod(a, b)
	return m
}

func ffloorDiv(a, b float64) float64 {
	d, _ := fdivmod(a, b)
	return d
}

func fpow(a, b float64) float64 {
	if a == 0 && b < 0 {
		fail("zero to a negative power")
	}
	r := math.Pow(a, b)
	if math.IsNaN(r) && !math.IsNaN(a) && !math.IsNaN(b) {
		fail("a negative number to a fractional power")
	}
	if math.IsInf(r, 0) && !math.IsInf(a, 0) && !math.IsInf(b, 0) {
		failf("%s ** %s is too large for a float", showFloat(a), showFloat(b))
	}
	return r
}

// math1 and math2 call a function of Go's math package the way Python's math module does: a result
// that is not a number, or infinite, is an error unless an argument already was.
func math1(name string, f func(float64) float64, x float64) float64 {
	return mathResult(f(x), name, x)
}

func math2(name string, f func(a, b float64) float64, x, y float64) float64 {
	return mathResult(f(x, y), name, x, y)
}

func mathResult(r float64, name string, xs ...float64) float64 {
	if !math.IsNaN(r) && !math.IsInf(r, 0) {
		return r
	}
	var shown []string
	for _, x := range xs {
		if math.IsNaN(x) || math.IsInf(x, 0) && !math.IsNaN(r) {
			return r
		}
		shown = append(shown, showFloat(x))
	}
	if math.IsNaN(r) || name != "exp" { // log(0.0) is -inf for Go
		failf("%s(%s) is not defined", name, strings.Join(shown, ", "))
	}
	failf("%s(%s) is too large for a float", name, strings.Join(shown, ", "))
	return r
}

func fsqrt(a float64) float64 {
	if a < 0 {
		fail("sqrt of a negative number")
	}
	return math.Sqrt(a)
}

func floatToInt(f float64) int {
	if !(f >= -9223372036854775808 && f < 9223372036854775808) {
		fail("cannot convert " + showFloat(f) + " to int")
	}
	return int(f)
}

func roundInt(f float64) int { return floatToInt(math.RoundToEven(f)) }

// roundIntTo rounds to tens, hundreds, ... if n is negative; halves go to the even side.
func roundIntTo(a, n int) int {
	if n >= 0 {
		return a
	}
	r := bigRoundTo(bigOf(a), n)
	if !r.IsInt64() {
		overflow()
	}
	return int(r.Int64())
}

func bigRoundTo(a *Big, n int) *Big {
	if n >= 0 {
		return a
	}
	if n < -a.BitLen()/3-2 { // more digits than a has
		return new(Big)
	}
	p := new(Big).Exp(big.NewInt(10), big.NewInt(int64(-n)), nil)
	q, r := new(Big).DivMod(a, p, new(Big))
	if c := r.Lsh(r, 1).Cmp(p); c > 0 || c == 0 && q.Bit(0) == 1 {
		q.Add(q, big.NewInt(1))
	}
	return q.Mul(q, p)
}

func roundTo(f float64, n int) float64 {
	if math.IsNaN(f) || math.IsInf(f, 0) || n > 300 {
		return f
	}
	if n < 0 {
		p := math.Pow(10, float64(-n))
		return math.RoundToEven(f/p) * p
	}
	r, _ := strconv.ParseFloat(strconv.FormatFloat(f, 'f', n, 64), 64)
	return r
}

// --- text to numbers ---

// plainDigits rewrites a number the way Python reads it: a single _ may stand between two digits, and
// the decimal digits of other scripts count as digits. It is for int(s), float(s), big(s), parse_int and
// parse_float of the language; numbers from a request or in a CSV cell are read strictly.
func plainDigits(s string) string {
	if strings.IndexFunc(s, func(r rune) bool { return r == '_' || r >= utf8.RuneSelf }) < 0 {
		return s
	}
	rs := []rune(s)
	digit := func(i int) bool { return i >= 0 && i < len(rs) && unicode.IsDigit(rs[i]) }
	var b []rune
	for i, r := range rs {
		switch {
		case r == '_' && digit(i-1) && digit(i+1):
		case r >= utf8.RuneSelf && unicode.IsDigit(r):
			for _, t := range unicode.Nd.R16 {
				if r >= rune(t.Lo) && r <= rune(t.Hi) {
					r = '0' + (r-rune(t.Lo))%10
				}
			}
			for _, t := range unicode.Nd.R32 {
				if r >= rune(t.Lo) && r <= rune(t.Hi) {
					r = '0' + (r-rune(t.Lo))%10
				}
			}
			b = append(b, r)
		default:
			b = append(b, r)
		}
	}
	return string(b)
}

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
	n, ok := parseInt(plainDigits(strings.TrimSpace(s)), base)
	if !ok {
		if _, isBig := new(Big).SetString(plainDigits(strings.TrimSpace(s)), base); isBig && !strings.Contains(plainDigits(s), "_") {
			failf("%s does not fit in an int (use big)", strings.TrimSpace(s))
		}
		failf("invalid number for int: %s", quote(s))
	}
	return n
}

func bigBase(s string, base int) *Big {
	t := plainDigits(strings.TrimSpace(s))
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
	f, ok := parseFloat(plainDigits(strings.TrimSpace(s)))
	if !ok {
		failf("invalid number for float: %s", quote(s))
	}
	return f
}

func parse_int(s string) Opt[int] {
	if n, ok := parseInt(plainDigits(strings.TrimSpace(s)), 10); ok {
		return Opt[int]{n, true}
	}
	return Opt[int]{}
}

func parse_float(s string) Opt[float64] {
	if f, ok := parseFloat(plainDigits(strings.TrimSpace(s))); ok {
		return Opt[float64]{f, true}
	}
	return Opt[float64]{}
}

// --- values to text ---

func plain(s string) string  { return s }
func showInt(n int) string   { return strconv.Itoa(n) }
func showBig(b *Big) string  { return b.String() }
func showBool(b bool) string { return strconv.FormatBool(b) }
func showFn[T any](T) string { return "<function>" }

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
		case !unicode.IsPrint(r) && r < 0x100: // as Python's repr: a separator or an invisible character is written out
			b = fmt.Appendf(b, `\x%02x`, r)
		case !unicode.IsPrint(r) && r < 0x10000:
			b = fmt.Appendf(b, `\u%04x`, r)
		case !unicode.IsPrint(r):
			b = fmt.Appendf(b, `\U%08x`, r)
		default:
			b = append(b, s[i:i+n]...)
		}
		i += n
	}
	return string(append(b, q))
}

func joinShow[T any](xs []T, f func(T) string) string {
	s := make([]string, len(xs))
	for i, x := range xs {
		s[i] = f(x)
	}
	return strings.Join(s, ", ")
}

func showList[T any](f func(T) string) func(*List[T]) string {
	return func(l *List[T]) string { return "[" + joinShow(l.a, f) + "]" }
}

func showSet[T comparable](f func(T) string) func(*Set[T]) string {
	return func(s *Set[T]) string {
		if s.len() == 0 {
			return "set()"
		}
		return "{" + joinShow(setList(s).a, f) + "}"
	}
}

func showMap[K comparable, V any](f func(K) string, h func(V) string) func(*Map[K, V]) string {
	return func(m *Map[K, V]) string {
		var s []string
		for it := m.iter(); it.next(); {
			s = append(s, f(it.k)+": "+h(it.v))
		}
		return "{" + strings.Join(s, ", ") + "}"
	}
}

func showOpt[T any](f func(T) string) func(Opt[T]) string {
	return func(o Opt[T]) string {
		if !o.ok {
			return "none"
		}
		return f(o.v)
	}
}

// --- comparing ---

func eqv[T comparable](a, b T) bool  { return a == b }
func eqNever[T any](a, b T) bool     { return false }
func eqBig(a, b *Big) bool           { return a.Cmp(b) == 0 }
func cmpv[T cmp.Ordered](a, b T) int { return cmp.Compare(a, b) }
func cmpBig(a, b *Big) int           { return a.Cmp(b) }
func cmpBool(a, b bool) int          { return boolInt(a) - boolInt(b) }

func eqList[T any](f func(a, b T) bool) func(a, b *List[T]) bool {
	return func(a, b *List[T]) bool { return slices.EqualFunc(a.a, b.a, f) }
}

func cmpList[T any](f func(a, b T) int) func(a, b *List[T]) int {
	return func(a, b *List[T]) int { return slices.CompareFunc(a.a, b.a, f) }
}

func eqOpt[T any](f func(a, b T) bool) func(a, b Opt[T]) bool {
	return func(a, b Opt[T]) bool { return a.ok == b.ok && (!a.ok || f(a.v, b.v)) }
}

func eqSet[T comparable](a, b *Set[T]) bool { return a.len() == b.len() && a.issubset(b) }

func eqMap[K comparable, V any](f func(a, b V) bool) func(a, b *Map[K, V]) bool {
	return func(a, b *Map[K, V]) bool {
		if a.len() != b.len() {
			return false
		}
		for it := a.iter(); it.next(); {
			if v := b.get(it.k); !v.ok || !f(it.v, v.v) {
				return false
			}
		}
		return true
	}
}

// --- lists ---

type List[T any] struct{ a []T }

func (l *List[T]) len() int          { return len(l.a) }
func (l *List[T]) append(x T)        { l.a = append(l.a, x) }
func (l *List[T]) extend(m *List[T]) { l.a = append(l.a, m.a...) }
func (l *List[T]) back(i int) T      { return l.a[len(l.a)+i] }
func (l *List[T]) reverse()          { slices.Reverse(l.a) }
func (l *List[T]) copy() *List[T]    { return &List[T]{slices.Clone(l.a)} }
func (l *List[T]) clear()            { l.a = nil }

func (l *List[T]) insert(i int, x T) {
	if i < 0 {
		i = max(0, i+len(l.a))
	}
	l.a = slices.Insert(l.a, min(i, len(l.a)), x)
}

func (l *List[T]) pop() T {
	if len(l.a) == 0 {
		fail("pop from an empty list")
	}
	var zero T
	n := len(l.a) - 1
	x := l.a[n]
	l.a[n] = zero
	l.a = l.a[:n]
	return x
}

func (l *List[T]) popFront() T {
	if len(l.a) == 0 {
		fail("pop from an empty list")
	}
	var zero T
	x := l.a[0]
	l.a[0] = zero
	l.a = l.a[1:]
	return x
}

func (l *List[T]) popAt(i int) T {
	if i < 0 || i >= len(l.a) {
		failf("pop position %d out of range for a list of %d", i, len(l.a))
	}
	x := l.a[i]
	l.a = slices.Delete(l.a, i, i+1)
	return x
}

func listFind[T any](l *List[T], x T, eq func(a, b T) bool) int {
	for i := range l.a {
		if eq(l.a[i], x) {
			return i
		}
	}
	return -1
}

func listHas[T any](l *List[T], x T, eq func(a, b T) bool) bool { return listFind(l, x, eq) >= 0 }

func listIndex[T any](l *List[T], x T, eq func(a, b T) bool) int {
	i := listFind(l, x, eq)
	if i < 0 {
		fail("the value is not in the list")
	}
	return i
}

func listRemove[T any](l *List[T], x T, eq func(a, b T) bool) {
	i := listIndex(l, x, eq)
	l.a = slices.Delete(l.a, i, i+1)
}

func listCount[T any](l *List[T], x T, eq func(a, b T) bool) int {
	n := 0
	for i := range l.a {
		if eq(l.a[i], x) {
			n++
		}
	}
	return n
}

func listConcat[T any](a, b *List[T]) *List[T] {
	r := make([]T, 0, len(a.a)+len(b.a))
	return &List[T]{append(append(r, a.a...), b.a...)}
}

func listRepeat[T any](a *List[T], n int) *List[T] {
	if len(a.a) == 1 && n > 0 {
		r := make([]T, n)
		for i := range r {
			r[i] = a.a[0]
		}
		return &List[T]{r}
	}
	return &List[T]{slices.Repeat(a.a, max(n, 0))}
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

func listSlice[T any](l *List[T], a, ka, b, kb, step int) *List[T] {
	lo, hi := bounds(len(l.a), a, ka, b, kb, step)
	if step == 1 {
		if hi <= lo {
			return &List[T]{}
		}
		return &List[T]{slices.Clone(l.a[lo:hi])}
	}
	r := &List[T]{}
	for i := lo; step > 0 && i < hi || step < 0 && i > hi; i += step {
		r.a = append(r.a, l.a[i])
	}
	return r
}

type rangeIter struct {
	v, step int
	n       uint // how many numbers are still to come
}

func newRange(lo, hi, step int) *rangeIter {
	if step == 0 {
		fail("the step of range cannot be 0")
	}
	n := uint(0)
	if step > 0 && lo < hi {
		n = (uint(hi)-uint(lo)-1)/uint(step) + 1
	} else if step < 0 && lo > hi {
		n = (uint(lo)-uint(hi)-1)/-uint(step) + 1
	}
	return &rangeIter{v: lo - step, step: step, n: n}
}

func (r *rangeIter) next() bool {
	if r.n == 0 {
		return false
	}
	r.n--
	r.v += r.step
	return true
}

// after is the next number of a range with a fixed step, or the last int if there is none.
func after(i, step int) int {
	if j := i + step; (j > i) == (step > 0) {
		return j
	}
	if step > 0 {
		return math.MaxInt
	}
	return math.MinInt
}

func rangeList(lo, hi, step int) *List[int] {
	l := &List[int]{}
	for r := newRange(lo, hi, step); r.next(); {
		l.a = append(l.a, r.v)
	}
	return l
}

func enumerate[T any](l *List[T], start int) *List[Tup2[int, T]] {
	r := make([]Tup2[int, T], len(l.a))
	for i, x := range l.a {
		r[i] = Tup2[int, T]{i + start, x}
	}
	return &List[Tup2[int, T]]{r}
}

func zip2[A, B any](a *List[A], b *List[B]) *List[Tup2[A, B]] {
	r := make([]Tup2[A, B], min(len(a.a), len(b.a)))
	for i := range r {
		r[i] = Tup2[A, B]{a.a[i], b.a[i]}
	}
	return &List[Tup2[A, B]]{r}
}

func zip3[A, B, C any](a *List[A], b *List[B], c *List[C]) *List[Tup3[A, B, C]] {
	r := make([]Tup3[A, B, C], min(len(a.a), len(b.a), len(c.a)))
	for i := range r {
		r[i] = Tup3[A, B, C]{a.a[i], b.a[i], c.a[i]}
	}
	return &List[Tup3[A, B, C]]{r}
}

func mapList[A, B any](l *List[A], f func(A) B) *List[B] {
	r := make([]B, len(l.a))
	for i, x := range l.a {
		r[i] = f(x)
	}
	return &List[B]{r}
}

func filterList[A any](l *List[A], f func(A) bool) *List[A] {
	r := &List[A]{}
	for _, x := range l.a {
		if f(x) {
			r.a = append(r.a, x)
		}
	}
	return r
}

func reversed[T any](l *List[T]) *List[T] { r := l.copy(); r.reverse(); return r }

func sortList[T any](l *List[T], c func(a, b T) int, rev bool) {
	if rev {
		slices.SortStableFunc(l.a, func(a, b T) int { return c(b, a) })
	} else {
		slices.SortStableFunc(l.a, c)
	}
}

func sortListBy[T, K any](l *List[T], key func(T) K, c func(a, b K) int, rev bool) {
	type pair struct {
		k K
		x T
	}
	ps := make([]pair, len(l.a))
	for i, x := range l.a {
		ps[i] = pair{key(x), x}
	}
	slices.SortStableFunc(ps, func(a, b pair) int {
		if rev {
			return c(b.k, a.k)
		}
		return c(a.k, b.k)
	})
	for i := range ps {
		l.a[i] = ps[i].x
	}
}

// sortListTop puts the first n elements of the sorted list in their places. The rest of the list is
// not used any more when this is called.
func sortListTop[T any](l *List[T], c func(a, b T) int, rev bool, n int) {
	sortListByTop(l, func(x T) T { return x }, c, rev, n)
}

func sortListByTop[T, K any](l *List[T], key func(T) K, c func(a, b K) int, rev bool, n int) {
	if n < 0 || n >= len(l.a)/8 {
		sortListBy(l, key, c, rev)
		return
	}
	if n == 0 {
		return
	}
	type item struct {
		k K
		i int
	}
	worse := func(a, b *item) bool { // a comes after b
		d := c(a.k, b.k)
		if rev {
			d = -d
		}
		return d > 0 || d == 0 && a.i > b.i
	}
	h := make([]item, 0, n) // a heap with the worst of the best n on top
	down := func(i int) {
		for {
			m := 2*i + 1
			if m >= len(h) {
				return
			}
			if m+1 < len(h) && worse(&h[m+1], &h[m]) {
				m++
			}
			if !worse(&h[m], &h[i]) {
				return
			}
			h[i], h[m] = h[m], h[i]
			i = m
		}
	}
	for i, x := range l.a {
		it := item{key(x), i}
		if len(h) < n {
			if h = append(h, it); len(h) == n {
				for j := n/2 - 1; j >= 0; j-- {
					down(j)
				}
			}
		} else if worse(&h[0], &it) {
			h[0] = it
			down(0)
		}
	}
	slices.SortFunc(h, func(a, b item) int {
		if worse(&a, &b) {
			return 1
		}
		return -1
	})
	best := make([]T, n)
	for i := range h {
		best[i] = l.a[h[i].i]
	}
	copy(l.a, best)
}

func sortedTop[T any](l *List[T], c func(a, b T) int, rev bool, n int) *List[T] {
	r := l.copy()
	sortListTop(r, c, rev, n)
	return r
}

func sortedByTop[T, K any](l *List[T], key func(T) K, c func(a, b K) int, rev bool, n int) *List[T] {
	r := l.copy()
	sortListByTop(r, key, c, rev, n)
	return r
}

func sorted[T any](l *List[T], c func(a, b T) int, rev bool) *List[T] {
	r := l.copy()
	sortList(r, c, rev)
	return r
}

func sortedBy[T, K any](l *List[T], key func(T) K, c func(a, b K) int, rev bool) *List[T] {
	r := l.copy()
	sortListBy(r, key, c, rev)
	return r
}

// best returns the first smallest (sign -1) or largest (sign 1) element.
func best[T any](l *List[T], sign int, c func(a, b T) int, def ...T) T {
	return bestBy(l, sign, func(x T) T { return x }, c, def...)
}

func bestBy[T, K any](l *List[T], sign int, key func(T) K, c func(a, b K) int, def ...T) T {
	if len(l.a) == 0 {
		if len(def) == 0 {
			fail("min or max of an empty list")
		}
		return def[0]
	}
	x, k := l.a[0], key(l.a[0])
	for _, y := range l.a[1:] {
		if ky := key(y); c(ky, k)*sign > 0 {
			x, k = y, ky
		}
	}
	return x
}

func sumInt(l *List[int]) int {
	s := 0
	for _, x := range l.a {
		s = iadd(s, x)
	}
	return s
}

func sumFloat(l *List[float64]) float64 { return sumFloatFrom(l, 0) }

// sumFloatFrom adds floats as Python's sum does: what each addition loses is collected and added at the
// end (Neumaier), so sum([0.1, 0.2, 0.3]) is 0.6 and sum([1e100, 1.0, -1e100]) is 1.0.
func sumFloatFrom(l *List[float64], s float64) float64 {
	lost := 0.0
	for _, x := range l.a {
		t := s + x
		if math.Abs(s) >= math.Abs(x) {
			lost += (s - t) + x
		} else {
			lost += (x - t) + s
		}
		s = t
	}
	if lost != 0 && !math.IsInf(lost, 0) && !math.IsNaN(lost) {
		s += lost
	}
	return s
}

func sumBig(l *List[*Big]) *Big {
	s := new(Big)
	for _, x := range l.a {
		s.Add(s, x)
	}
	return s
}

func anyOf(l *List[bool]) bool { return slices.Contains(l.a, true) }
func allOf(l *List[bool]) bool { return !slices.Contains(l.a, false) }

// --- priority queue ---

func heappush[T any](h *List[T], x T, c func(a, b T) int) {
	h.a = append(h.a, x)
	i := len(h.a) - 1
	for i > 0 {
		p := (i - 1) / 2
		if c(h.a[i], h.a[p]) >= 0 {
			return
		}
		h.a[i], h.a[p] = h.a[p], h.a[i]
		i = p
	}
}

func siftDown[T any](a []T, i int, c func(a, b T) int) {
	for {
		k := 2*i + 1
		if k >= len(a) {
			return
		}
		if k+1 < len(a) && c(a[k+1], a[k]) < 0 {
			k++
		}
		if c(a[k], a[i]) >= 0 {
			return
		}
		a[i], a[k] = a[k], a[i]
		i = k
	}
}

func heappop[T any](h *List[T], c func(a, b T) int) T {
	if len(h.a) == 0 {
		fail("heappop from an empty list")
	}
	x := h.a[0]
	last := h.pop()
	if len(h.a) > 0 {
		h.a[0] = last
		siftDown(h.a, 0, c)
	}
	return x
}

func heapify[T any](h *List[T], c func(a, b T) int) {
	for i := len(h.a)/2 - 1; i >= 0; i-- {
		siftDown(h.a, i, c)
	}
}

// --- maps and sets keep insertion order ---

type entry[K comparable, V any] struct {
	k    K
	v    V
	dead bool
}

type Map[K comparable, V any] struct {
	idx map[K]int
	es  []entry[K, V]
}

func (m *Map[K, V]) len() int { return len(m.idx) }

func (m *Map[K, V]) has(k K) bool { _, ok := m.idx[k]; return ok }

func (m *Map[K, V]) at(k K) V {
	i, ok := m.idx[k]
	if !ok {
		failf("key %v is not in the map", keyText(k))
	}
	return m.es[i].v
}

func keyText(k any) string {
	if s, ok := k.(string); ok {
		return quote(s)
	}
	return fmt.Sprint(k)
}

func (m *Map[K, V]) set(k K, v V) {
	if i, ok := m.idx[k]; ok {
		m.es[i].v = v
		return
	}
	if m.idx == nil {
		m.idx = map[K]int{}
	}
	m.idx[k] = len(m.es)
	m.es = append(m.es, entry[K, V]{k: k, v: v})
}

func (m *Map[K, V]) get(k K) Opt[V] {
	if i, ok := m.idx[k]; ok {
		return Opt[V]{m.es[i].v, true}
	}
	return Opt[V]{}
}

func (m *Map[K, V]) getOr(k K, d V) V {
	if i, ok := m.idx[k]; ok {
		return m.es[i].v
	}
	return d
}

func (m *Map[K, V]) setdefault(k K, d V) V {
	if i, ok := m.idx[k]; ok {
		return m.es[i].v
	}
	m.set(k, d)
	return d
}

func (m *Map[K, V]) pop(k K) V {
	v := m.at(k)
	i := m.idx[k]
	delete(m.idx, k)
	m.es[i] = entry[K, V]{dead: true}
	if i == len(m.es)-1 {
		m.es = m.es[:i]
	} else if len(m.es) > 16 && len(m.idx) < len(m.es)/2 { // squeeze out removed entries
		live := make([]entry[K, V], 0, len(m.idx)+len(m.idx)/2)
		for _, e := range m.es {
			if !e.dead {
				m.idx[e.k] = len(live)
				live = append(live, e)
			}
		}
		m.es = live
	}
	return v
}

func (m *Map[K, V]) popOr(k K, d V) V {
	if !m.has(k) {
		return d
	}
	return m.pop(k)
}

type mapIter[K comparable, V any] struct {
	m    *Map[K, V]
	i, n int
	k    K
	v    V
}

func (m *Map[K, V]) iter() *mapIter[K, V] { return &mapIter[K, V]{m: m, n: len(m.idx)} }

func (it *mapIter[K, V]) next() bool {
	if len(it.m.idx) != it.n {
		fail("the map or set changed size during the loop (loop over a copy: list(m))")
	}
	for it.i < len(it.m.es) {
		e := &it.m.es[it.i]
		it.i++
		if !e.dead {
			it.k, it.v = e.k, e.v
			return true
		}
	}
	return false
}

func (m *Map[K, V]) keys() *List[K] {
	l := &List[K]{make([]K, 0, len(m.idx))}
	for it := m.iter(); it.next(); {
		l.a = append(l.a, it.k)
	}
	return l
}

func (m *Map[K, V]) values() *List[V] {
	l := &List[V]{make([]V, 0, len(m.idx))}
	for it := m.iter(); it.next(); {
		l.a = append(l.a, it.v)
	}
	return l
}

func mapItems[K comparable, V any](m *Map[K, V]) *List[Tup2[K, V]] {
	l := &List[Tup2[K, V]]{make([]Tup2[K, V], 0, len(m.idx))}
	for it := m.iter(); it.next(); {
		l.a = append(l.a, Tup2[K, V]{it.k, it.v})
	}
	return l
}

func (m *Map[K, V]) update(o *Map[K, V]) {
	for _, e := range slices.Clone(o.es) {
		if !e.dead {
			m.set(e.k, e.v)
		}
	}
}

func (m *Map[K, V]) copy() *Map[K, V] { r := &Map[K, V]{}; r.update(m); return r }
func (m *Map[K, V]) clear()           { m.idx, m.es = nil, nil }

type Set[T comparable] struct{ m Map[T, struct{}] }

func setOf[T comparable](xs ...T) *Set[T] {
	s := &Set[T]{}
	for _, x := range xs {
		s.add(x)
	}
	return s
}

func setFrom[T comparable](l *List[T]) *Set[T] { return setOf(l.a...) }
func setList[T comparable](s *Set[T]) *List[T] { return s.m.keys() }

func (s *Set[T]) len() int     { return s.m.len() }
func (s *Set[T]) has(x T) bool { return s.m.has(x) }
func (s *Set[T]) add(x T)      { s.m.set(x, struct{}{}) }
func (s *Set[T]) remove(x T) {
	if !s.m.has(x) {
		failf("%v is not in the set", keyText(x))
	}
	s.m.pop(x)
}
func (s *Set[T]) discard(x T)   { s.m.popOr(x, struct{}{}) }
func (s *Set[T]) clear()        { s.m.clear() }
func (s *Set[T]) copy() *Set[T] { return setOf(setList(s).a...) }

func (s *Set[T]) pop() T {
	if s.len() == 0 {
		fail("pop from an empty set")
	}
	it := s.m.iter()
	it.next()
	s.remove(it.k)
	return it.k
}

func (s *Set[T]) update(l *List[T]) {
	for _, x := range l.a {
		s.add(x)
	}
}

func (s *Set[T]) pick(f func(T) bool) *Set[T] {
	r := &Set[T]{}
	for it := s.m.iter(); it.next(); {
		if f(it.k) {
			r.add(it.k)
		}
	}
	return r
}

func (s *Set[T]) union(o *Set[T]) *Set[T]        { r := s.copy(); r.update(setList(o)); return r }
func (s *Set[T]) intersection(o *Set[T]) *Set[T] { return s.pick(o.has) }
func (s *Set[T]) difference(o *Set[T]) *Set[T] {
	return s.pick(func(x T) bool { return !o.has(x) })
}
func (s *Set[T]) symmetric(o *Set[T]) *Set[T] { return s.difference(o).union(o.difference(s)) }
func (s *Set[T]) issubset(o *Set[T]) bool     { return s.intersection(o).len() == s.len() }
func (s *Set[T]) issuperset(o *Set[T]) bool   { return o.issubset(s) }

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
	for s != "" { // a line ends with \n, \r\n or \r
		i := strings.IndexAny(s, "\r\n")
		if i < 0 {
			l.a = append(l.a, s)
			break
		}
		l.a = append(l.a, s[:i])
		if strings.HasPrefix(s[i:], "\r\n") {
			i++
		}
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

// bytes_ is the reverse of str_bytes: a str of exactly these bytes, which need not be UTF-8.
func bytes_(xs *List[int]) string {
	b := make([]byte, len(xs.a))
	for i, x := range xs.a {
		if x < 0 || x > 255 {
			failf("bytes: %d is not a byte (0..255)", x)
		}
		b[i] = byte(x)
	}
	return string(b)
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
		for end < len(d) && isAlnum(d[end]) && d[end] != 'e' && d[end] != 'E' {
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
		fill := f.padFill()
		if fill == "0" {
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
		f.comma = 0
		d := showFloat(a)
		if f.typ == 'E' || f.typ == 'F' || f.typ == 'G' {
			d = strings.ToUpper(d)
		} else if f.typ == '%' {
			d += "%"
		}
		return f.number(neg, "", d)
	}
	if f.typ == '%' && math.IsInf(a*100, 0) {
		f.comma = 0
		return f.number(neg, "", "inf%")
	}
	prec := f.prec
	if prec < 0 {
		prec = 6
	}
	point := func(d string) string { // the flag # keeps the point even if no digit follows it
		i := len(d)
		if j := strings.IndexAny(d, "eE%"); j >= 0 {
			i = j
		}
		if f.alt && !strings.Contains(d, ".") {
			return d[:i] + "." + d[i:]
		}
		return d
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
		d = general(a, max(prec, 1), false, f.alt)
		if f.typ == 'G' {
			d = strings.ToUpper(d)
		}
	default:
		if f.prec < 0 {
			d = showFloat(a)
		} else {
			d = general(a, max(prec, 1), true, f.alt)
		}
	}
	return f.number(neg, "", point(d))
}

// general is the format g. all keeps the zeros at the end (the flag #).
func general(a float64, prec int, point, all bool) string {
	s := strconv.FormatFloat(a, 'e', prec-1, 64)
	exp, _ := strconv.Atoi(s[strings.IndexByte(s, 'e')+1:])
	limit := prec
	if point {
		limit = prec - 1
	}
	trim := func(m string) string {
		if strings.Contains(m, ".") && !all {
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
