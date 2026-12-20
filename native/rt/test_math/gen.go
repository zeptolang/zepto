//go:build ignore

// gen writes test inputs for native/rt/math.c together with what Go's math package returns for
// them, as raw 64-bit patterns, to stdout. run.sh pipes it into harness.c.
//
// Stream format (little endian): blocks of {id, count uint64} followed by count records
// {a, b, result uint64}; b is 0 for one-argument functions. The ids are the order of names below
// and must match harness.c.
//
//	go run gen.go [-n 2000000] [-seed 1] | ./harness
package main

import (
	"bufio"
	"encoding/binary"
	"flag"
	"math"
	"math/rand/v2"
	"os"
)

var names = []string{"Sqrt", "Abs", "Floor", "Ceil", "Trunc", "Round", "RoundToEven", "Pow", "Mod",
	"Exp", "Log", "Sin", "Cos", "Tan", "Atan", "Atan2", "Asin", "Acos", "Log2", "Log10"}

const (
	fSqrt = iota
	fAbs
	fFloor
	fCeil
	fTrunc
	fRound
	fRoundToEven
	fPow
	fMod
	fExp
	fLog
	fSin
	fCos
	fTan
	fAtan
	fAtan2
	fAsin
	fAcos
	fLog2
	fLog10
)

var rng *rand.Rand

func fb(u uint64) float64 { return math.Float64frombits(u) }

// The calls are direct, as in generated code, so that Go uses its intrinsics (FRINTA etc.).
func run1(id int, xs []float64) []float64 {
	r := make([]float64, len(xs))
	switch id {
	case fSqrt:
		for i, x := range xs {
			r[i] = math.Sqrt(x)
		}
	case fAbs:
		for i, x := range xs {
			r[i] = math.Abs(x)
		}
	case fFloor:
		for i, x := range xs {
			r[i] = math.Floor(x)
		}
	case fCeil:
		for i, x := range xs {
			r[i] = math.Ceil(x)
		}
	case fTrunc:
		for i, x := range xs {
			r[i] = math.Trunc(x)
		}
	case fRound:
		for i, x := range xs {
			r[i] = math.Round(x)
		}
	case fRoundToEven:
		for i, x := range xs {
			r[i] = math.RoundToEven(x)
		}
	case fExp:
		for i, x := range xs {
			r[i] = math.Exp(x)
		}
	case fLog:
		for i, x := range xs {
			r[i] = math.Log(x)
		}
	case fSin:
		for i, x := range xs {
			r[i] = math.Sin(x)
		}
	case fCos:
		for i, x := range xs {
			r[i] = math.Cos(x)
		}
	case fTan:
		for i, x := range xs {
			r[i] = math.Tan(x)
		}
	case fAtan:
		for i, x := range xs {
			r[i] = math.Atan(x)
		}
	case fAsin:
		for i, x := range xs {
			r[i] = math.Asin(x)
		}
	case fAcos:
		for i, x := range xs {
			r[i] = math.Acos(x)
		}
	case fLog2:
		for i, x := range xs {
			r[i] = math.Log2(x)
		}
	case fLog10:
		for i, x := range xs {
			r[i] = math.Log10(x)
		}
	default:
		panic(names[id])
	}
	return r
}

func run2(id int, xs, ys []float64) []float64 {
	r := make([]float64, len(xs))
	switch id {
	case fPow:
		for i := range xs {
			r[i] = math.Pow(xs[i], ys[i])
		}
	case fMod:
		for i := range xs {
			r[i] = math.Mod(xs[i], ys[i])
		}
	case fAtan2:
		for i := range xs {
			r[i] = math.Atan2(xs[i], ys[i])
		}
	default:
		panic(names[id])
	}
	return r
}

// --- input generators ---

func sign(x float64) float64 {
	if rng.IntN(2) == 0 {
		return -x
	}
	return x
}

// nudge moves x by k units in the last place (through the bit pattern, so it crosses binades).
func nudge(x float64, k int64) float64 {
	return fb(math.Float64bits(x) + uint64(k))
}

// logu is a random double with magnitude in [2^lo, 2^hi), log-uniformly spread, positive.
func logu(lo, hi int) float64 {
	e := lo + rng.IntN(hi-lo)
	return math.Ldexp(1+rng.Float64(), e)
}

func uni(a, b float64) float64 { return a + (b-a)*rng.Float64() }

func randBits() float64 { return fb(rng.Uint64()) }

// near returns a value within a few ulps of x.
func near(x float64) float64 { return nudge(x, rng.Int64N(17)-8) }

var specialList []float64

func specials() []float64 {
	if specialList != nil {
		return specialList
	}
	base := []float64{0, 1, 0.5, 1.5, 2, 2.5, 3, 3.5, 4, 5, 7, 10, 100, 1e10, 1e15, 1e16, 1e22, 1e100, 1e300, 1e308,
		math.MaxFloat64, math.SmallestNonzeroFloat64, 0x1p-1022, 0x1p-1023, 0x1p-1060, 1e-300, 1e-308, 1e-310, 1e-320,
		math.Pi, math.Pi / 2, math.Pi / 4, 3 * math.Pi / 4, 2 * math.Pi, math.E, math.Sqrt2, math.Sqrt2 / 2, math.Ln2,
		0x1p29, 0x1p30, 0x1p52, 0x1p53, 0x1p62, 0x1p63, 0x1p64, 0x1p100, 0x1p1023, 0x1p-28, 0x1p-29, 1e-14, 1e-7, 1e-300,
		0.66, 0.7, 2.414213562373095, 0.25, 0.75, 0.1, 0.9, 0.99, 1.01,
		709.782712893384, 709.78, 709, 710, 745.1332191019411, 745, 746, 1024, 1074, 1075,
		4503599627370495.5, 4503599627370496.5, 9007199254740993, 1.0000000000000002, 0.9999999999999999,
		math.Inf(1)}
	var s []float64
	for _, b := range base {
		s = append(s, b, -b)
		if !math.IsInf(b, 0) && b != 0 {
			for _, k := range []int64{-2, -1, 1, 2} {
				s = append(s, nudge(b, k), -nudge(b, k))
			}
		}
	}
	// NaNs of both signs, quiet and signalling, with payloads.
	for _, u := range []uint64{0x7ff8000000000001, 0x7ff8000000000000, 0xfff8000000000000, 0x7ff0000000000001,
		0xfff0000000000001, 0x7ff4000000000000, 0x7ff8deadbeef0000, 0xfffcafe000000123, 0x7fffffffffffffff} {
		s = append(s, fb(u))
	}
	specialList = s
	return s
}

// small special set for the cartesian products of the two-argument functions
func specials2() []float64 {
	base := []float64{0, 1, 0.5, 1.5, 2, 2.5, 3, 0.25, 10, 1e-300, 1e300, math.MaxFloat64, math.SmallestNonzeroFloat64,
		0x1p-1022, 0x1p52, 0x1p53, 0x1p63, 0x1p64, math.Pi, 1.0000000000000002, 0.9999999999999999, 1e308, 1e-308,
		7, 1023, 1024, 1075, math.Inf(1)}
	var s []float64
	for _, b := range base {
		s = append(s, b, -b)
	}
	s = append(s, fb(0x7ff8000000000001), fb(0xfff8000000000000), fb(0x7ff0000000000001), fb(0x7ff8deadbeef0000))
	return s
}

func integersAndHalves() []float64 {
	var s []float64
	for i := -1100; i <= 1100; i++ {
		s = append(s, float64(i), float64(i)+0.5)
	}
	return s
}

// pick runs one of the generators, weighted.
type gen struct {
	w int
	f func() float64
}

func pick(gs []gen) float64 {
	t := 0
	for _, g := range gs {
		t += g.w
	}
	r := rng.IntN(t)
	for _, g := range gs {
		if r < g.w {
			return g.f()
		}
		r -= g.w
	}
	panic("pick")
}

var commonGens []gen

// generic categories, shared by all functions
func common() []gen {
	if commonGens != nil {
		return commonGens
	}
	sp := specials()
	commonGens = []gen{
		{20, randBits}, // uniformly random bit patterns
		{12, func() float64 { return sign(logu(-1074, 1024)) }},       // any magnitude
		{5, func() float64 { return sign(logu(-1074, -1000)) }},       // tiny and subnormal
		{3, func() float64 { return sign(fb(rng.Uint64N(1 << 52))) }}, // subnormal, uniform bits
		{5, func() float64 { return sign(logu(60, 1024)) }},           // huge, up to 1.8e308
		{4, func() float64 { return sign(uni(1e307, math.MaxFloat64)) }},
		{5, func() float64 { // exact integers and halves
			x := math.Floor(logu(0, 1+rng.IntN(62)))
			if rng.IntN(2) == 0 {
				x += 0.5
			}
			return sign(x)
		}},
		{4, func() float64 { return sp[rng.IntN(len(sp))] }},
		{6, func() float64 { // near multiples of pi/4 and pi/2, up to large multiples
			k := float64(rng.Int64N(1 << uint(1+rng.IntN(62))))
			x := k * (math.Pi / 4)
			if rng.IntN(2) == 0 {
				x = k * (math.Pi / 2)
			}
			return sign(near(x))
		}},
	}
	return commonGens
}

func unaryInputs(id, n int) []float64 {
	xs := append([]float64{}, specials()...)
	xs = append(xs, integersAndHalves()...)
	gs := append([]gen{}, common()...)
	switch id {
	case fSqrt, fAbs, fFloor, fCeil, fTrunc, fRound, fRoundToEven:
		gs = append(gs,
			gen{20, func() float64 { return sign(uni(0, 1e6)) }},
			gen{10, func() float64 { return sign(uni(0, 4)) }},
			gen{10, func() float64 { return sign(near(math.Floor(logu(0, 53)) + 0.5)) }},
			gen{5, func() float64 { return sign(near(logu(51, 54))) }})
	case fExp:
		gs = append(gs,
			gen{25, func() float64 { return uni(-750, 712) }},
			gen{10, func() float64 { return uni(-2, 2) }},
			gen{5, func() float64 { return sign(logu(-60, -20)) }},
			gen{5, func() float64 { return near(709.782712893384) }},
			gen{5, func() float64 { return near(-745.1332191019411) }},
			gen{5, func() float64 { return uni(-746, -707) }},
			gen{5, func() float64 { return float64(rng.IntN(1500)-760) * math.Ln2 }})
	case fLog, fLog2, fLog10:
		gs = append(gs,
			gen{25, func() float64 { return logu(-1074, 1024) }},
			gen{10, func() float64 { return 1 + sign(logu(-60, -1)) }},
			gen{5, func() float64 { return near(1) }},
			gen{5, func() float64 { return math.Ldexp(1, rng.IntN(2098)-1074) }},
			gen{5, func() float64 { return near(math.Pow(10, float64(rng.IntN(600)-300))) }},
			gen{5, func() float64 { return uni(0, 10) }},
			gen{5, func() float64 { return near(math.Ldexp(math.Sqrt2/2, rng.IntN(2000)-1000)) }})
	case fSin, fCos, fTan:
		gs = append(gs,
			gen{20, func() float64 { return uni(-10, 10) }},
			gen{10, func() float64 { return uni(-1e6, 1e6) }},
			gen{5, func() float64 { return sign(logu(-60, -1)) }},
			gen{5, func() float64 { return sign(near(0x1p29)) }},
			gen{5, func() float64 { return sign(uni(0x1p28, 0x1p31)) }},
			gen{10, func() float64 { return sign(near(float64(rng.IntN(1<<20)) * (math.Pi / 4))) }},
			gen{5, func() float64 { return sign(logu(29, 1024)) }})
	case fAtan:
		gs = append(gs,
			gen{20, func() float64 { return uni(-5, 5) }},
			gen{10, func() float64 { return sign(logu(-60, 60)) }},
			gen{5, func() float64 { return sign(near(0.66)) }},
			gen{5, func() float64 { return sign(near(2.414213562373095)) }},
			gen{5, func() float64 { return sign(uni(0.6, 2.5)) }})
	case fAsin, fAcos:
		gs = append(gs,
			gen{30, func() float64 { return uni(-1, 1) }},
			gen{10, func() float64 { return sign(1 - logu(-60, -1)) }},
			gen{5, func() float64 { return sign(near(1)) }},
			gen{5, func() float64 { return sign(near(0.7)) }},
			gen{5, func() float64 { return sign(logu(-60, -1)) }},
			gen{3, func() float64 { return sign(uni(1, 2)) }})
	}
	for len(xs) < n {
		xs = append(xs, pick(gs))
	}
	return xs
}

func binaryInputs(id, n int) (xs, ys []float64) {
	sp := specials2()
	for _, a := range sp {
		for _, b := range sp {
			xs = append(xs, a)
			ys = append(ys, b)
		}
	}
	anyv := func() float64 { return pick(common()) }
	intExp := func() float64 { return float64(rng.IntN(201) - 100) }
	halfExp := func() float64 { return float64(rng.IntN(201)-100) + 0.5 }
	var pairs []func() (float64, float64)
	switch id {
	case fPow:
		pairs = []func() (float64, float64){
			func() (float64, float64) { return randBits(), randBits() },
			func() (float64, float64) { return anyv(), anyv() },
			func() (float64, float64) { return sign(logu(-1074, 1024)), intExp() },
			func() (float64, float64) { return logu(-1074, 1024), halfExp() },
			func() (float64, float64) { return -logu(-30, 30), intExp() },  // negative bases
			func() (float64, float64) { return -logu(-30, 30), halfExp() }, // NaN
			func() (float64, float64) { return uni(0, 10), uni(-50, 50) },  // fractional exponents
			func() (float64, float64) { return sign(uni(0, 3)), sign(uni(0, 3)) },
			func() (float64, float64) { return 1 + sign(logu(-60, -20)), sign(logu(10, 70)) }, // close to 1, large exponents
			func() (float64, float64) { return near(1), sign(logu(40, 66)) },
			func() (float64, float64) { return sign(near(1)), math.Floor(sign(logu(0, 64))) },
			func() (float64, float64) { return 10, -float64(rng.IntN(400)) },
			func() (float64, float64) { return 10, float64(rng.IntN(400)) },
			func() (float64, float64) { return sign(uni(0, 2)), math.Floor(sign(logu(50, 70))) }, // around 1<<63
			func() (float64, float64) { return sign(0), sign(math.Floor(logu(0, 60))) },
			func() (float64, float64) { return sign(math.Inf(1)), sign(math.Floor(logu(0, 60))) },
			func() (float64, float64) { return anyv(), sign(0.5) },
			func() (float64, float64) { return sign(logu(-1074, -1000)), sign(uni(0, 3)) }, // subnormal bases
			func() (float64, float64) { return sign(logu(-10, 10)), sign(logu(-1074, 1024)) },
		}
	case fAtan2:
		pairs = []func() (float64, float64){
			func() (float64, float64) { return randBits(), randBits() },
			func() (float64, float64) { return anyv(), anyv() },
			func() (float64, float64) { return sign(logu(-1074, 1024)), sign(logu(-1074, 1024)) },
			func() (float64, float64) { return uni(-10, 10), uni(-10, 10) },
			func() (float64, float64) { x := sign(logu(-100, 100)); return near(x), sign(x) },
			func() (float64, float64) { return sign(logu(-60, 60)), sign(0) },
			func() (float64, float64) { return sign(0), sign(logu(-60, 60)) },
			func() (float64, float64) { return sign(math.Inf(1)), anyv() },
			func() (float64, float64) { return anyv(), sign(math.Inf(1)) },
		}
	case fMod:
		pairs = []func() (float64, float64){
			func() (float64, float64) { return randBits(), randBits() },
			func() (float64, float64) { return anyv(), anyv() },
			func() (float64, float64) { return sign(logu(-1074, 1024)), sign(logu(-1074, 1024)) },
			func() (float64, float64) { return uni(-100, 100), uni(-10, 10) },
			func() (float64, float64) {
				return float64(rng.Int64N(1<<40) - 1<<39), float64(rng.Int64N(1000) - 500)
			},
			func() (float64, float64) { return sign(logu(900, 1024)), sign(logu(-1074, -900)) }, // long loops
			func() (float64, float64) { return sign(logu(0, 60)), sign(near(math.Pi)) },
			func() (float64, float64) { return sign(logu(-30, 30)), sign(logu(-30, 30)) },
			func() (float64, float64) { y := sign(logu(-30, 30)); return y * float64(rng.IntN(1000)), y },
		}
	}
	for len(xs) < n {
		x, y := pairs[rng.IntN(len(pairs))]()
		xs = append(xs, x)
		ys = append(ys, y)
	}
	return xs, ys
}

func main() {
	n := flag.Int("n", 2000000, "inputs per function (at least)")
	seed := flag.Uint64("seed", 1, "random seed")
	flag.Parse()
	rng = rand.New(rand.NewPCG(*seed, 0x5eed))
	w := bufio.NewWriterSize(os.Stdout, 1<<20)
	var buf [24]byte
	put := func(a, b, r float64) {
		binary.LittleEndian.PutUint64(buf[0:], math.Float64bits(a))
		binary.LittleEndian.PutUint64(buf[8:], math.Float64bits(b))
		binary.LittleEndian.PutUint64(buf[16:], math.Float64bits(r))
		w.Write(buf[:])
	}
	header := func(id, count int) {
		var h [16]byte
		binary.LittleEndian.PutUint64(h[0:], uint64(id))
		binary.LittleEndian.PutUint64(h[8:], uint64(count))
		w.Write(h[:])
	}
	for id := range names {
		switch id {
		case fPow, fMod, fAtan2:
			xs, ys := binaryInputs(id, *n)
			rs := run2(id, xs, ys)
			header(id, len(xs))
			for i := range xs {
				put(xs[i], ys[i], rs[i])
			}
		default:
			xs := unaryInputs(id, *n)
			rs := run1(id, xs)
			header(id, len(xs))
			for i := range xs {
				put(xs[i], 0, rs[i])
			}
		}
	}
	if err := w.Flush(); err != nil {
		os.Exit(1)
	}
}
