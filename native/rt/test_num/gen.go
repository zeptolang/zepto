//go:build ignore

// Reference answers for native/rt/big.c and native/rt/float.c, from Go itself.
//
//	go run gen.go [-seed N] [-scale F] | ./harness
//
// Every line is one case: a kind, the arguments and the answer Go gives (see harness.c). The
// functions below marked "from runtime/rt.go" are copied from there unchanged: keep them in step.
package main

import (
	"bufio"
	"encoding/hex"
	"flag"
	"fmt"
	"math"
	"math/big"
	"math/rand/v2"
	"os"
	"runtime"
	"strconv"
	"strings"
	"unicode/utf8"
)

type Big = big.Int

type Tup2[A, B any] struct {
	F0 A
	F1 B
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

// --- from runtime/rt.go ---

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
	if b.Sign() < 0 || m.Sign() <= 0 {
		fail("pow(a, b, m) needs b >= 0 and m > 0")
	}
	return new(Big).Exp(a, b, m)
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

func bigBase(s string, base int) *Big {
	t := strings.TrimSpace(s)
	b, ok := new(Big).SetString(t, base)
	if !ok || strings.Contains(t, "_") {
		failf("invalid number for big: %s", quote(s))
	}
	return b
}

func strToBig(s string) *Big { return bigBase(s, 10) }

func showBig(b *Big) string { return b.String() }

func cmpBig(a, b *Big) int { return a.Cmp(b) }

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

// --- output ---

var (
	out   = bufio.NewWriterSize(os.Stdout, 1<<20)
	count int
	rng   *rand.Rand
)

func emit(fields ...string) {
	for i, f := range fields {
		if i > 0 {
			out.WriteByte(' ')
		}
		out.WriteString(f)
	}
	out.WriteByte('\n')
	count++
}

func hx(b *Big) string     { return b.Text(16) }
func fb(f float64) string  { return strconv.FormatUint(math.Float64bits(f), 16) }
func sx(s string) string   { return "-" + hex.EncodeToString([]byte(s)) }
func ix(n int) string      { return strconv.Itoa(n) }
func errx(m string) string { return "!" + hex.EncodeToString([]byte(m)) }

// try runs f and returns its answer, or "!" and the hex of the error message it raised.
func try(f func() string) (s string) {
	defer func() {
		if r := recover(); r != nil {
			s = errx(errorText(r))
		}
	}()
	return f()
}

// --- random floats ---

var specials = []float64{
	0, math.Copysign(0, -1), math.NaN(), math.Inf(1), math.Inf(-1), 5e-324, -5e-324, math.MaxFloat64, -math.MaxFloat64,
	math.SmallestNonzeroFloat64, 2.2250738585072014e-308, 2.225073858507201e-308, 0.1, 0.2, 0.3, 1.0 / 3, 2.0 / 3,
	123.456e-7, 1e23, 1e22, 1e21, 9007199254740993, 1 << 53, 1 << 63, 1 << 64, 1e16, 1e15, 9999999999999998, 1e-4,
	0.0001, 0.00009999999999999999, 0.5, 1.5, 2.5, 0.125, 0.375, 2.675, 1.005, 0.045, 1e-5, 1e300, 1e-300, 1e308,
	1.7976931348623157e308, 4.9406564584124654e-324, 8.98846567431158e307, 3.141592653589793, 2.718281828459045,
	100, 1000000, 1e100, 123456789012345678, 0.1 + 0.2, 1 - 1e-16, 1e-7, 5e-7, 4.35, 0.15, 0.25, 0.35, 9.5, 10.5,
	1e-323, 1.5e-323, 2e-323, 999999999999999.9, 0.000123, 1234.5678,
}

func sign(f float64) float64 {
	if rng.IntN(2) == 0 {
		return -f
	}
	return f
}

func randFloat() float64 {
	switch rng.IntN(12) {
	case 0:
		return math.Float64frombits(rng.Uint64())
	case 1:
		m := rng.Uint64() & (1<<52 - 1)
		if rng.IntN(3) == 0 {
			m = rng.Uint64N(1000)
		}
		return sign(math.Float64frombits(m))
	case 2:
		return specials[rng.IntN(len(specials))]
	case 3, 4:
		d := rng.Uint64N(uint64(math.Pow10(1 + rng.IntN(17))))
		f, _ := strconv.ParseFloat(fmt.Sprintf("%de%d", d, rng.IntN(650)-340), 64)
		return sign(f)
	case 5:
		m := rng.Uint64N(1<<uint(1+rng.IntN(20))) | 1
		return sign(math.Ldexp(float64(m), -rng.IntN(70)))
	case 6:
		return sign(math.Ldexp(float64(rng.Uint64N(1<<53)), rng.IntN(80)))
	case 7:
		p := math.Pow10(rng.IntN(640) - 320)
		switch rng.IntN(3) {
		case 0:
			p = math.Nextafter(p, 0)
		case 1:
			p = math.Nextafter(p, math.Inf(1))
		}
		return sign(p)
	default:
		e := uint64(1 + rng.IntN(2046))
		return math.Float64frombits(rng.Uint64()&(1<<63|1<<52-1) | e<<52)
	}
}

func pick(s string) byte { return s[rng.IntN(len(s))] }

func genFormat(n int) {
	for range n {
		x := randFloat()
		f := pick("eeeeeefffffffEEgggGbxX")
		if rng.IntN(500) == 0 {
			f = pick("zqa%") // not a format: Go writes '%' and the letter
		}
		var prec int
		switch q := rng.IntN(1000); {
		case q < 400:
			prec = -1
		case q < 405:
			prec = -2 - rng.IntN(5)
		case q < 950:
			prec = rng.IntN(41)
		case q < 990:
			prec = 41 + rng.IntN(60)
		default:
			prec = 100 + rng.IntN(1100)
		}
		emit("F", fb(x), string(f), ix(prec), strconv.FormatFloat(x, f, prec, 64))
	}
	// exact ties: odd / 2^k has k fraction digits, so precision k-1 rounds a final 5
	for range n / 10 {
		k := rng.IntN(80)
		x := sign(math.Ldexp(float64(rng.Uint64N(1<<uint(1+rng.IntN(53)))|1), -k))
		exact := strconv.FormatFloat(math.Abs(x), 'e', 800, 64)
		sig := len(strings.TrimRight(exact[:strings.IndexByte(exact, 'e')], "0")) - 1 // digits incl. first
		pf, pe := max(k-1, 0), max(sig-2, 0)
		for _, c := range []struct {
			f byte
			p int
		}{{'f', pf}, {'e', pe}, {'f', pf + rng.IntN(3) - 1}, {'e', pe + rng.IntN(3) - 1}} {
			if c.p >= 0 {
				emit("F", fb(x), string(c.f), ix(c.p), strconv.FormatFloat(x, c.f, c.p, 64))
			}
		}
	}
}

func genShow(n int) {
	for _, x := range []float64{1e-4, math.Nextafter(1e-4, 0), 1e16, math.Nextafter(1e16, 0), 0, math.Copysign(0, -1)} {
		emit("S", fb(x), showFloat(x))
	}
	for range n {
		x := randFloat()
		emit("S", fb(x), showFloat(x))
	}
}

func genRound(n int) {
	for range n {
		x := randFloat()
		var k int
		switch q := rng.IntN(4); q {
		case 0:
			k = -1 - rng.IntN(22)
		case 1, 2:
			k = rng.IntN(21)
		default:
			k = rng.IntN(320)
		}
		emit("R", fb(x), ix(k), fb(roundTo(x, k)))
	}
}

// --- parsing ---

func parseCase(s string) {
	f, err := strconv.ParseFloat(s, 64)
	code := 0
	if err != nil {
		code = 2
		if ne, ok := err.(*strconv.NumError); ok && ne.Err == strconv.ErrRange {
			code = 1
		}
	}
	emit("P", sx(s), ix(code), fb(f))
}

// exactMid is the exact decimal text of the midpoint between x > 0 and the next float above it.
func exactMid(x float64) string {
	m, e := math.Frexp(x) // x = m * 2^e, 0.5 <= m < 1
	mant := new(Big).SetUint64(uint64(math.Ldexp(m, 53)))
	e -= 53
	if x < 2.2250738585072014e-308 { // subnormal: fixed exponent
		mant = new(Big).SetUint64(math.Float64bits(x))
		e = -1074
	}
	n := new(Big).Lsh(mant, 1)
	n.Add(n, big.NewInt(1)) // (2m+1) * 2^(e-1)
	e--
	if e >= 0 {
		return n.Lsh(n, uint(e)).String()
	}
	k := -e
	n.Mul(n, new(Big).Exp(big.NewInt(5), big.NewInt(int64(k)), nil)) // (2m+1) * 5^k / 10^k
	return n.String() + "e-" + strconv.Itoa(k)
}

const garbage = "0123456789+-._eEpPxXiInNaAfFtTyY \t"

func mutate(s string) string {
	b := []byte(s)
	for range 1 + rng.IntN(2) {
		i := rng.IntN(len(b) + 1)
		switch rng.IntN(3) {
		case 0:
			b = append(b[:i], append([]byte{pick(garbage)}, b[i:]...)...)
		case 1:
			if i < len(b) {
				b = append(b[:i], b[i+1:]...)
			}
		default:
			if i < len(b) {
				b[i] = pick(garbage)
			}
		}
	}
	return string(b)
}

func underscores(s string) string {
	b := []byte(s)
	for range 1 + rng.IntN(3) {
		i := rng.IntN(len(b) + 1)
		b = append(b[:i], append([]byte{'_'}, b[i:]...)...)
	}
	return string(b)
}

func randCase(s string) string {
	b := []byte(s)
	for i := range b {
		if rng.IntN(2) == 0 {
			b[i] = strings.ToUpper(string(b[i]))[0]
		}
	}
	return string(b)
}

func randDigits(n int) string {
	b := make([]byte, n)
	for i := range b {
		b[i] = byte('0' + rng.IntN(10))
	}
	return string(b)
}

func randHexFloat() string {
	var b strings.Builder
	if rng.IntN(3) == 0 {
		b.WriteByte(pick("+-"))
	}
	b.WriteString([]string{"0x", "0X"}[rng.IntN(2)])
	digits := "0123456789abcdefABCDEF"
	n := rng.IntN(25)
	dot := -1
	if rng.IntN(2) == 0 {
		dot = rng.IntN(n + 1)
	}
	for i := 0; i <= n; i++ {
		if i == dot {
			b.WriteByte('.')
		}
		if i < n {
			b.WriteByte(pick(digits))
		}
	}
	if rng.IntN(20) != 0 {
		b.WriteByte(pick("pP"))
		if rng.IntN(2) == 0 {
			b.WriteByte(pick("+-"))
		}
		var e int
		switch rng.IntN(4) {
		case 0:
			e = rng.IntN(20)
		case 1:
			e = 1000 + rng.IntN(150)
		default:
			e = rng.IntN(1200)
		}
		b.WriteString(strconv.Itoa(e))
	}
	return b.String()
}

var parseFixed = []string{
	"", "0", "-0", "+0", "1", "-1", ".5", "5.", ".", "e5", "-.5e-3", "1e", "1e+", "1e-", "1e+5", "1E5", "1e309",
	"-1e309", "1e-400", "-1e-400", "1.7976931348623157e308", "1.7976931348623158e308", "1.7976931348623159e308",
	"179769313486231580793728971405301e276", "2e-324", "3e-324", "2.4703282292062327e-324", "2.4703282292062328e-324",
	"1e99999999999", "1e-99999999999", "0e99999999", "0x1p-1074", "0x1p-1075", "0x1.8p-1075", "0x1p1023", "0x1p1024",
	"0x1.fffffffffffff8p1023", "0x1.fffffffffffff7ffp1023", "0x.8p1", "0X1P0", "0x1", "0x", "0x1.0", "0xp1", "0x_1p0",
	"0x1_0p0", "1_000", "1__0", "_1", "1_", "1_.5", "1._5", "1e1_0", "1e_10", "0b1", "0o7", "inf", "+inf", "-inf",
	"Inf", "INF", "infinity", "-Infinity", "+INFINITY", "infinit", "infinityy", "infx", "in", "nan", "NaN", "NAN",
	"+nan", "-nan", "nana", "na", " 1", "1 ", "1\x00", "١", "0.000000000000000000000000000000000000000000001",
	"100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
	"9007199254740993", "9007199254740992.5", "9007199254740993.0000000000000000001", "0.1e1_0",
	"4.9406564584124654e-324", "2.2250738585072011e-308", "2.2250738585072012e-308",
}

func genParse(n int) {
	for _, s := range parseFixed {
		parseCase(s)
	}
	for range n {
		var s string
		switch rng.IntN(16) {
		case 0, 1:
			s = strconv.FormatFloat(randFloat(), pick("efgEG"), -1, 64)
		case 2, 3:
			s = strconv.FormatFloat(randFloat(), pick("efgE"), rng.IntN(40), 64)
		case 4, 5, 6:
			x := math.Abs(randFloat())
			if x == 0 || math.IsInf(x, 0) || math.IsNaN(x) {
				x = 1.5
			}
			if rng.IntN(40) == 0 {
				x = []float64{math.MaxFloat64, 2.2250738585072014e-308, 2.225073858507201e-308}[rng.IntN(3)]
			}
			s = exactMid(x) // digits, or digits "e-" k
			digits, k := s, 0
			if i := strings.IndexByte(s, 'e'); i >= 0 {
				digits = s[:i]
				k, _ = strconv.Atoi(s[i+2:])
			}
			exp := func(e int) string {
				if e < 0 {
					return "e" + strconv.Itoa(e)
				}
				return []string{"e", "e+"}[rng.IntN(2)] + strconv.Itoa(e)
			}
			switch rng.IntN(5) {
			case 1: // a little above the midpoint
				s = digits + "000001" + exp(-(k + 6))
			case 2: // truncated to 17 or more digits: a little below
				if len(digits) > 20 {
					cut := 17 + rng.IntN(len(digits)-17)
					s = digits[:cut] + exp(-(k - (len(digits) - cut)))
				}
			case 3:
				s = mutate(s)
			case 4: // over 800 digits: zeros, then maybe a final 1
				z := rng.IntN(400)
				s = digits + strings.Repeat("0", z) + []string{"", "1"}[rng.IntN(2)]
				s += exp(-(k + len(s) - len(digits)))
			}
			if rng.IntN(4) == 0 {
				s = "+" + s
			}
		case 7:
			s = randDigits(1+rng.IntN(800)) + "e" + strconv.Itoa(rng.IntN(1400)-800)
			if rng.IntN(2) == 0 {
				i := rng.IntN(len(s))
				s = s[:i] + "." + s[i:]
			}
		case 8:
			s = strings.Repeat("0", rng.IntN(30)) + "." + strings.Repeat("0", rng.IntN(400)) + randDigits(1+rng.IntN(40))
		case 9:
			n := 1 + rng.IntN(12)
			b := make([]byte, n)
			for i := range b {
				b[i] = pick(garbage)
			}
			s = string(b)
		case 10:
			s = mutate(strconv.FormatFloat(randFloat(), pick("efg"), -1, 64))
		case 11:
			s = underscores(strconv.FormatFloat(randFloat(), pick("ef"), rng.IntN(5)-1, 64))
		case 12, 13:
			s = randHexFloat()
			if rng.IntN(5) == 0 {
				s = underscores(s)
			}
		case 14:
			w := []string{"inf", "infinity", "nan", "infin", "infinityy", "nanx", "in", "i", "n"}[rng.IntN(9)]
			s = string([]string{"", "+", "-"}[rng.IntN(3)]) + randCase(w)
		default:
			b := make([]byte, rng.IntN(10))
			for i := range b {
				b[i] = byte(rng.IntN(256))
			}
			s = string(b)
		}
		parseCase(s)
	}
}

// --- big integers ---

func pow2(k int) *Big { return new(Big).Lsh(big.NewInt(1), uint(k)) }

// randBig returns a number of up to about maxBits bits in one of several shapes.
func randBig(maxBits int) *Big {
	var x *Big
	bits := func() int {
		switch rng.IntN(4) {
		case 0:
			return rng.IntN(65)
		case 1:
			return rng.IntN(min(maxBits, 300) + 1)
		default:
			return rng.IntN(maxBits + 1)
		}
	}
	nearLimb := func() int { return max(0, 64*rng.IntN(maxBits/64+1)+rng.IntN(5)-2) }
	switch rng.IntN(12) {
	case 0:
		x = new(Big)
	case 1:
		x = big.NewInt(int64(rng.IntN(5)) - 2)
	case 2:
		x = pow2(nearLimb())
	case 3:
		x = new(Big).Sub(pow2(nearLimb()), big.NewInt(1))
	case 4:
		x = new(Big).Add(pow2(nearLimb()), big.NewInt(int64(rng.IntN(7))-3))
	case 5: // sparse
		x = new(Big)
		for range 1 + rng.IntN(4) {
			x.SetBit(x, rng.IntN(maxBits+1), 1)
		}
	case 6: // all ones in a few runs
		x = new(Big)
		for range 1 + rng.IntN(3) {
			lo := rng.IntN(maxBits + 1)
			hi := min(maxBits, lo+rng.IntN(200))
			for i := lo; i <= hi; i++ {
				x.SetBit(x, i, 1)
			}
		}
	default:
		n := bits()
		x = new(Big)
		for i := 0; i < n; i += 64 {
			x.Lsh(x, 64)
			x.Or(x, new(Big).SetUint64(rng.Uint64()))
		}
		if n > 0 {
			x.Rsh(x, uint((n+63)/64*64-n))
		}
	}
	if rng.IntN(2) == 0 {
		x.Neg(x)
	}
	return x
}

func nonneg(x *Big) *Big { return new(Big).Abs(x) }

func bigCase1(op string, a *Big, f func() string) { emit("B", op, hx(a), try(f)) }
func bigCase2(op string, a, b *Big, f func() string) {
	emit("B", op, hx(a), hx(b), try(f))
}

func shiftCount() int {
	switch rng.IntN(10) {
	case 0:
		return -1 - rng.IntN(100)
	case 1:
		return math.MinInt64
	case 2:
		return 1<<62 + rng.IntN(5)
	case 3:
		return 64 * rng.IntN(40)
	default:
		return rng.IntN(3000)
	}
}

var bigOps = []string{"add", "sub", "mul", "div", "mod", "quo", "rem", "pow", "powmod", "and", "or", "xor", "not",
	"neg", "abs", "shl", "shr", "gcd", "lcm", "sqrt", "toint", "wrap", "tofloat", "fromfloat", "base", "strtobig",
	"lit", "text", "show", "cmp", "sign"}

func genBigOp(op string, maxBits int) {
	a, b := randBig(maxBits), randBig(maxBits)
	switch op {
	case "add":
		bigCase2(op, a, b, func() string { return hx(bigAdd(a, b)) })
	case "sub":
		if rng.IntN(8) == 0 {
			b = new(Big).Set(a)
		}
		bigCase2(op, a, b, func() string { return hx(bigSub(a, b)) })
	case "mul":
		bigCase2(op, a, b, func() string { return hx(bigMul(a, b)) })
	case "div", "mod", "quo", "rem":
		switch rng.IntN(10) {
		case 0:
			b = new(Big)
		case 1: // a = b*q + r with r at the edges
			q := randBig(maxBits / 2)
			r := []*Big{new(Big), new(Big).Sub(nonneg(b), big.NewInt(1)), big.NewInt(1)}[rng.IntN(3)]
			if b.Sign() != 0 && r.Sign() >= 0 {
				a = new(Big).Add(new(Big).Mul(b, q), r)
			}
		case 2:
			b = randBig(64)
		}
		f := map[string]func(a, b *Big) *Big{"div": bigDiv, "mod": bigMod, "quo": bigQuo, "rem": bigRem}[op]
		bigCase2(op, a, b, func() string { return hx(f(a, b)) })
	case "pow":
		switch rng.IntN(6) {
		case 0:
			a, b = randBig(300), big.NewInt(int64(rng.IntN(40)))
		case 1:
			a, b = randBig(64), big.NewInt(int64(rng.IntN(300)))
		case 2:
			a, b = big.NewInt(int64(rng.IntN(7))-3), big.NewInt(int64(rng.IntN(5000)))
		case 3:
			a, b = randBig(64), big.NewInt(-1-int64(rng.IntN(10)))
		case 4:
			a, b = randBig(2000), big.NewInt(int64(rng.IntN(4)))
		default:
			a, b = randBig(30), big.NewInt(int64(rng.IntN(600)))
		}
		bigCase2(op, a, b, func() string { return hx(bigPow(a, b)) })
	case "powmod":
		m := nonneg(randBig(min(maxBits, 600)))
		b = nonneg(randBig(min(maxBits, 300)))
		switch rng.IntN(12) {
		case 0:
			m = new(Big).Neg(m)
		case 1:
			b = new(Big).Neg(b)
		case 2:
			m = big.NewInt(int64(rng.IntN(3)))
		case 3:
			m = nonneg(randBig(min(maxBits, 4000)))
		case 4:
			b = nonneg(randBig(2000))
		}
		emit("B", op, hx(a), hx(b), hx(m), try(func() string { return hx(bigPowMod(a, b, m)) }))
	case "and":
		bigCase2(op, a, b, func() string { return hx(bigAnd(a, b)) })
	case "or":
		bigCase2(op, a, b, func() string { return hx(bigOr(a, b)) })
	case "xor":
		bigCase2(op, a, b, func() string { return hx(bigXor(a, b)) })
	case "not":
		bigCase1(op, a, func() string { return hx(bigNot(a)) })
	case "neg":
		bigCase1(op, a, func() string { return hx(bigNeg(a)) })
	case "abs":
		bigCase1(op, a, func() string { return hx(bigAbs(a)) })
	case "shl", "shr":
		n := shiftCount()
		if op == "shl" && a.Sign() != 0 {
			words := (a.BitLen() + 63) / 64
			switch {
			case rng.IntN(20) == 0:
				// make(nat, len, len+4) with len near 2^45 words: Go panics before allocating
				n = (1<<45-words-4+rng.IntN(6))*64 + rng.IntN(64)
			case n > 100000 && n < 1<<51:
				n = rng.IntN(5000)
			}
		}
		f := map[string]func(*Big, int) *Big{"shl": bigShl, "shr": bigShr}[op]
		emit("B", op, hx(a), ix(n), try(func() string { return hx(f(a, n)) }))
	case "gcd", "lcm":
		if rng.IntN(3) == 0 {
			g := randBig(maxBits / 3)
			a = new(Big).Mul(g, randBig(maxBits/2))
			b = new(Big).Mul(g, randBig(maxBits/2))
		}
		f := map[string]func(a, b *Big) *Big{"gcd": bigGCD, "lcm": bigLCM}[op]
		bigCase2(op, a, b, func() string { return hx(f(a, b)) })
	case "sqrt":
		switch rng.IntN(6) {
		case 0:
			s := nonneg(randBig(maxBits / 2))
			a = new(Big).Mul(s, s)
		case 1:
			s := nonneg(randBig(maxBits / 2))
			a = new(Big).Sub(new(Big).Mul(s, s), big.NewInt(1))
		case 2:
		default:
			a = nonneg(a)
		}
		bigCase1(op, a, func() string { return hx(bigSqrt(a)) })
	case "toint", "wrap":
		if rng.IntN(3) == 0 {
			a = new(Big).Add(pow2(63), big.NewInt(int64(rng.IntN(5))-2))
			if rng.IntN(2) == 0 {
				a.Neg(a)
			}
		}
		if op == "toint" {
			bigCase1(op, a, func() string { return ix(bigToInt(a)) })
		} else {
			bigCase1(op, a, func() string { return ix(wrap64(a)) })
		}
	case "tofloat":
		switch rng.IntN(5) {
		case 0: // around the largest float and 2^1024
			a = new(Big).Sub(pow2(1024), pow2(970))
			a.Add(a, big.NewInt(int64(rng.IntN(5))-2))
		case 1: // ties: a 53-bit odd mantissa with a half bit below it
			m := new(Big).SetUint64(rng.Uint64N(1<<53) | 1<<52)
			k := rng.IntN(900)
			a = new(Big).Lsh(m, uint(k+1))
			a.Add(a, pow2(k))
			switch rng.IntN(3) {
			case 0:
				a.Add(a, big.NewInt(1))
			case 1:
				a.Sub(a, big.NewInt(1))
			}
		}
		bigCase1(op, a, func() string { return fb(bigToFloat(a)) })
	case "fromfloat":
		x := randFloat()
		emit("B", op, fb(x), try(func() string { return hx(floatToBig(x)) }))
	case "base", "strtobig":
		s, base := randNumText(a)
		if op == "base" {
			emit("B", op, sx(s), ix(base), try(func() string { return hx(bigBase(s, base)) }))
		} else {
			emit("B", op, sx(s), try(func() string { return hx(strToBig(s)) }))
		}
	case "lit":
		s := a.String()
		emit("B", op, sx(s), hx(bigLit(s)))
	case "text":
		base := 2 + rng.IntN(61)
		switch rng.IntN(20) {
		case 0:
			base = []int{0, 1, 63, -5}[rng.IntN(4)]
		case 1, 2, 3:
			base = []int{2, 8, 10, 16}[rng.IntN(4)]
		}
		emit("B", op, hx(a), ix(base), try(func() string { return sx(new(Big).Abs(a).Text(base)) }))
	case "show":
		bigCase1(op, a, func() string { return sx(showBig(a)) })
	case "cmp":
		if rng.IntN(5) == 0 {
			b = new(Big).Set(a)
		}
		bigCase2(op, a, b, func() string { return ix(cmpBig(a, b)) })
	case "sign":
		bigCase1(op, a, func() string { return ix(a.Sign()) })
	default:
		panic(op)
	}
}

var spaces = []string{" ", "\t", "\n", "\r", "\v", "\f", "\u0085", "\u00a0", "\u1680", "\u2000", "\u200a", "\u2028",
	"\u2029", "\u202f", "\u205f", "\u3000", "\ufeff", "\u200b", "\xc2", "\xe2\x80", "\x80"}

const digits62 = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"

// randNumText returns some text for big(s, base): mostly valid numbers, often with something wrong.
func randNumText(a *Big) (string, int) {
	base := []int{0, 10, 10, 16, 2, 8, 36, 62}[rng.IntN(8)]
	if rng.IntN(3) == 0 {
		base = 2 + rng.IntN(61)
	}
	if rng.IntN(40) == 0 {
		base = []int{1, 63, -1, 100}[rng.IntN(4)]
	}
	tb := base
	if tb == 0 || tb > 62 || tb < 2 {
		tb = 10
	}
	s := new(Big).Abs(a).Text(tb)
	if tb <= 36 && rng.IntN(3) == 0 {
		s = randCase(s)
	}
	if a.Sign() < 0 {
		s = "-" + s
	} else if rng.IntN(8) == 0 {
		s = "+" + s
	}
	if base == 0 && rng.IntN(2) == 0 {
		p := []string{"0x", "0X", "0b", "0B", "0o", "0O", "0"}[rng.IntN(7)]
		v := map[byte]int{'x': 16, 'X': 16, 'b': 2, 'B': 2, 'o': 8, 'O': 8}[p[len(p)-1]]
		if p == "0" {
			v = 8
		}
		t := new(Big).Abs(a).Text(v)
		if a.Sign() < 0 {
			s = "-" + p + t
		} else {
			s = p + t
		}
	}
	switch rng.IntN(14) {
	case 0:
		s = spaces[rng.IntN(len(spaces))] + s
	case 1:
		s = s + spaces[rng.IntN(len(spaces))] + spaces[rng.IntN(len(spaces))]
	case 2:
		b := []byte(s)
		i := rng.IntN(len(b) + 1)
		s = string(b[:i]) + string(pick(digits62+"_-+. 'xob\"\\\n\x00\x7f\xff")) + string(b[i:])
	case 3:
		s = []string{"", " ", "-", "+", "0x", "0b", "0o", "0", "00", "08", "09", "-0", "0x_1", "1_0", "--1", "+-1",
			"'", "\"", "'\"", "\t\n", "é", "\xff\xfe", "\xed\xa0\x80", "\xef\xbf\xbd", "0X", "0B1", "0O7", "😀", "1😀",
			"\xf0\x9f\x98", "\xf4\x90\x80\x80", "\xf0\x80\x80\x80", "\xf4\x8f\xbf\xbf", "\xf0\x90\x80\x80 ",
			"\xe0\x80\xaf", "\xc1\xbf", "\xf8\x88\x80\x80\x80"}[rng.IntN(37)]
	case 4:
		if len(s) > 1 {
			i := 1 + rng.IntN(len(s)-1)
			s = s[:i] + "_" + s[i:]
		}
	}
	return s, base
}

func genBig(n, maxBits int) {
	for i := range n {
		genBigOp(bigOps[i%len(bigOps)], maxBits)
	}
}

var selfOps = []string{"add", "sub", "mul", "div", "mod", "quo", "rem", "and", "or", "xor", "gcd", "lcm", "cmp",
	"pow", "powmod"}

// genSelf passes the same number as every operand ("B self op a answer").
func genSelf(n, maxBits int) {
	for i := range n {
		op := selfOps[i%len(selfOps)]
		a := randBig(maxBits)
		var f func() string
		switch op {
		case "add":
			f = func() string { return hx(bigAdd(a, a)) }
		case "sub":
			f = func() string { return hx(bigSub(a, a)) }
		case "mul":
			f = func() string { return hx(bigMul(a, a)) }
		case "div":
			f = func() string { return hx(bigDiv(a, a)) }
		case "mod":
			f = func() string { return hx(bigMod(a, a)) }
		case "quo":
			f = func() string { return hx(bigQuo(a, a)) }
		case "rem":
			f = func() string { return hx(bigRem(a, a)) }
		case "and":
			f = func() string { return hx(bigAnd(a, a)) }
		case "or":
			f = func() string { return hx(bigOr(a, a)) }
		case "xor":
			f = func() string { return hx(bigXor(a, a)) }
		case "gcd":
			f = func() string { return hx(bigGCD(a, a)) }
		case "lcm":
			f = func() string { return hx(bigLCM(a, a)) }
		case "cmp":
			f = func() string { return ix(cmpBig(a, a)) }
		case "pow":
			a = big.NewInt(int64(rng.IntN(60)) - 10)
			f = func() string { return hx(bigPow(a, a)) }
		case "powmod":
			a = randBig(min(maxBits, 300))
			f = func() string { return hx(bigPowMod(a, a, a)) }
		}
		emit("B", "self", op, hx(a), try(f))
	}
}

var edgeLimbs = []uint64{0, 1, 2, 3, 1<<62 - 1, 1 << 62, 1<<63 - 1, 1 << 63, 1<<63 + 1, 1<<64 - 2, 1<<64 - 1}

// limbBig builds a number from 1 to 6 limbs that are mostly edge values: long division takes
// its rare branches (adding back, a top limb equal to the divisor's) on such numbers.
func limbBig() *Big {
	x := new(Big)
	for range 1 + rng.IntN(6) {
		v := rng.Uint64()
		if rng.IntN(4) != 0 {
			v = edgeLimbs[rng.IntN(len(edgeLimbs))]
		}
		x.Lsh(x, 64)
		x.Or(x, new(Big).SetUint64(v))
	}
	if rng.IntN(2) == 0 {
		x.Neg(x)
	}
	return x
}

var limbOps = []string{"div", "mod", "quo", "rem", "mul", "add", "sub", "sqrt", "gcd", "show", "tofloat", "and",
	"or", "xor", "shr", "powmod"}

func genLimbs(n int) {
	for i := range n {
		a, b := limbBig(), limbBig()
		switch op := limbOps[i%len(limbOps)]; op {
		case "div", "mod", "quo", "rem":
			if rng.IntN(2) == 0 && b.Sign() != 0 { // a = b*q + r with q made of edge limbs too
				r := new(Big).Rem(limbBig(), b)
				a = new(Big).Add(new(Big).Mul(b, limbBig()), r)
			}
			f := map[string]func(a, b *Big) *Big{"div": bigDiv, "mod": bigMod, "quo": bigQuo, "rem": bigRem}[op]
			bigCase2(op, a, b, func() string { return hx(f(a, b)) })
		case "mul":
			bigCase2(op, a, b, func() string { return hx(bigMul(a, b)) })
		case "add":
			bigCase2(op, a, b, func() string { return hx(bigAdd(a, b)) })
		case "sub":
			bigCase2(op, a, b, func() string { return hx(bigSub(a, b)) })
		case "sqrt":
			a = nonneg(a)
			bigCase1(op, a, func() string { return hx(bigSqrt(a)) })
		case "gcd":
			bigCase2(op, a, b, func() string { return hx(bigGCD(a, b)) })
		case "show":
			bigCase1(op, a, func() string { return sx(showBig(a)) })
		case "tofloat":
			bigCase1(op, a, func() string { return fb(bigToFloat(a)) })
		case "and":
			bigCase2(op, a, b, func() string { return hx(bigAnd(a, b)) })
		case "or":
			bigCase2(op, a, b, func() string { return hx(bigOr(a, b)) })
		case "xor":
			bigCase2(op, a, b, func() string { return hx(bigXor(a, b)) })
		case "shr":
			k := rng.IntN(400)
			emit("B", op, hx(a), ix(k), try(func() string { return hx(bigShr(a, k)) }))
		case "powmod":
			m := nonneg(limbBig())
			e := nonneg(b)
			emit("B", op, hx(a), hx(e), hx(m), try(func() string { return hx(bigPowMod(a, e, m)) }))
		}
	}
}

// randBits is a number of exactly k bits (k > 0) in one of a few shapes.
func randBits(k int) *Big {
	x := new(Big)
	switch rng.IntN(5) {
	case 0: // all ones
		x.Sub(pow2(k), big.NewInt(1))
	case 1: // sparse
		x.SetBit(x, k-1, 1)
		for range rng.IntN(6) {
			x.SetBit(x, rng.IntN(k), 1)
		}
	default:
		for x.BitLen() < k {
			x.Lsh(x, 64)
			x.Or(x, new(Big).SetUint64(rng.Uint64()))
		}
		x.Rsh(x, uint(x.BitLen()-k))
		x.SetBit(x, k-1, 1)
	}
	if rng.IntN(2) == 0 {
		x.Neg(x)
	}
	return x
}

// genLarge multiplies and divides numbers of thousands of limbs, around and far above the
// Karatsuba threshold, balanced and not.
func genLarge(n int) {
	for range n {
		var ka, kb int
		switch rng.IntN(5) {
		case 0: // around 40 limbs
			ka, kb = 64*(36+rng.IntN(10))-rng.IntN(64), 64*(36+rng.IntN(10))-rng.IntN(64)
		case 1: // unbalanced
			ka = 20000 + rng.IntN(100000)
			kb = 2560 + rng.IntN(ka/2)
		default:
			ka, kb = 2500+rng.IntN(60000), 2500+rng.IntN(60000)
		}
		a, b := randBits(ka), randBits(kb)
		emit("B", "mul", hx(a), hx(b), hx(bigMul(a, b)))
		if rng.IntN(4) == 0 {
			emit("B", "self", "mul", hx(a), hx(bigMul(a, a)))
		}
		if rng.IntN(4) == 0 {
			p := new(Big).Add(new(Big).Mul(a, b), randBits(1+rng.IntN(kb)))
			emit("B", "div", hx(p), hx(b), hx(bigDiv(p, b)))
			emit("B", "mod", hx(p), hx(b), hx(bigMod(p, b)))
		}
	}
}

func main() {
	seed := flag.Uint64("seed", 1, "random seed")
	scale := flag.Float64("scale", 1, "multiplies every number of cases")
	flag.Parse()
	rng = rand.New(rand.NewPCG(*seed, *seed^0x9e3779b97f4a7c15))
	n := func(k int) int { return max(1, int(float64(k)**scale)) }
	genFormat(n(1000000))
	genShow(n(200000))
	genRound(n(100000))
	genParse(n(1100000))
	genBig(n(250000), 2000)
	genSelf(n(15000), 2000)
	genLimbs(n(150000))
	genBig(n(3000), 40000)
	genLarge(n(2000))
	emit("END", ix(count+1))
	if err := out.Flush(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
