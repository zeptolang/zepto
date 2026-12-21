//go:build ignore

// Cases for harness.c. What is right is Go's regexp, used as compilePattern of runtime/web.go does.
//
//	gen random N SEED            N pairs of random patterns and texts
//	gen files PATTERNS SEED      patterns of files (one Zepto string in quotes per line) and of Go's own tests
//	gen hostile                  patterns that are slow with backtracking, on long texts
//	gen bench | gobench          everyday patterns: for harness.c, and measured with Go
package main

import (
	"bufio"
	"fmt"
	"math/rand/v2"
	"os"
	"regexp"
	"regexp/syntax"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"time"
	"unicode"
	"unicode/utf8"
)

var out = bufio.NewWriterSize(os.Stdout, 1<<20)

func compilePattern(p string) *regexp.Regexp {
	re, err := regexp.Compile(`\A(?:` + p + `)\z`)
	if _, alone := regexp.Compile(p); err != nil && alone == nil {
		re, err = regexp.Compile(`\A(?:` + p + `\E)\z`)
	}
	if err != nil {
		panic(err)
	}
	return re
}

func bit(b bool) int {
	if b {
		return 1
	}
	return 0
}

func main() {
	defer out.Flush()
	arg := func(i int) int { n, _ := strconv.Atoi(os.Args[i]); return n }
	switch os.Args[1] {
	case "random":
		random(arg(2), rand.New(rand.NewPCG(uint64(arg(3)), 1)))
	case "files":
		files(os.Args[2], rand.New(rand.NewPCG(uint64(arg(3)), 2)))
	case "hostile":
		hostile()
	case "bench", "gobench":
		bench(os.Args[1] == "gobench")
	}
}

// --- random patterns ---

type gen struct{ *rand.Rand }

func (r gen) of(xs ...string) string { return xs[r.IntN(len(xs))] }

var letters = []rune("aabbccxyzABCKSks019  __--@@..//\n\tàÉéßẞſKσςΣΩωIiıİǅǆж世界😀𐐀𐐨\u0345ι\uFFFD\u0080\u07FF\u0800\uFFFF\U00010000\U0010FFFF\x00\x7f")

func (r gen) letter() rune {
	switch r.IntN(12) {
	case 0:
		return rune(r.IntN(0x250))
	case 1:
		for {
			if c := rune(r.IntN(0x110000)); c < 0xD800 || c > 0xDFFF {
				return c
			}
		}
	}
	return letters[r.IntN(len(letters))]
}

func (r gen) char(c rune, class bool) string { // one way to write c
	switch r.IntN(14) {
	case 0:
		return fmt.Sprintf(`\x{%X}`, c)
	case 1:
		if c < 0x100 {
			return fmt.Sprintf(`\x%02x`, c)
		}
	case 2:
		if c < 0o777 {
			return fmt.Sprintf(`\0%02o`, c%64) + r.of("", "", "a")
		}
	case 3:
		if c < 0x80 && !class {
			return `\Q` + string(c) + r.of("", "+", "a*", "[") + `\E`
		}
	case 4:
		return r.of(`\a`, `\f`, `\t`, `\n`, `\r`, `\v`, `\.`, `\-`, `\_`, `\]`, `\\`, `\123`)
	}
	if c < 0x80 && !unicode.IsLetter(c) && !unicode.IsDigit(c) && c >= 0x20 && c != 0x7f && c != ' ' {
		return `\` + string(c)
	}
	return string(c)
}

var classes = []string{`\d`, `\D`, `\w`, `\W`, `\s`, `\S`, `\pL`, `\PL`, `\p{L}`, `\p{Lu}`, `\P{Lu}`, `\p{^Ll}`, `\p{Ll}`, `\p{Nd}`, `\p{Greek}`, `\P{Greek}`, `\p{Cyrillic}`, `\p{Han}`,
	`\pN`, `\p{Zs}`, `\p{Any}`, `\p{ASCII}`, `\P{ascii}`, `\p{Assigned}`, `\p{Cn}`, `\p{LC}`, `\p{Letter}`, `\p{latin}`, `\p{Uppercase_Letter}`, `\p{Lt}`, `\pM`, `\pS`, `\pP`, `\pC`, `\p{Co}`}

var posix = []string{"alnum", "alpha", "ascii", "blank", "cntrl", "digit", "graph", "lower", "print", "punct", "space", "upper", "word", "xdigit"}

func (r gen) class() string {
	if r.IntN(4) == 0 {
		return classes[r.IntN(len(classes))]
	}
	if r.IntN(3) == 0 {
		return r.of("[a-z0-9]", "[A-Z]", "[^ ]", "[^@ ]", "[a-zA-Z0-9_-]", "[0-9]", "[^a]", "[^\\n]", "[ab]", "[]a]", "[^]a]", "[-a]", "[a-]", "[\\x00-\\x{10FFFF}]", "[^\\x00-\\x{10FFFF}]")
	}
	s := r.of("[", "[", "[^")
	for range 1 + r.IntN(4) {
		switch r.IntN(7) {
		case 0:
			s += classes[r.IntN(len(classes))]
		case 1:
			s += "[:" + r.of("", "", "^") + posix[r.IntN(len(posix))] + ":]"
		case 2, 3:
			a, b := r.letter(), r.letter()
			if r.IntN(2) == 0 {
				b = a + rune(r.IntN(40))
			}
			s += r.char(min(a, b), true) + "-" + r.char(max(a, b), true)
		default:
			s += r.char(r.letter(), true)
		}
	}
	return s + "]"
}

func (r gen) pattern(depth int) string {
	if depth == 0 || r.IntN(5) == 0 {
		switch r.IntN(9) {
		case 0, 1, 2, 3:
			return r.char(r.letter(), false)
		case 4:
			return "."
		case 5:
			return r.of("^", "$", `\A`, `\z`, `\b`, `\b`, `\B`, "(?m)^", "(?m)$", "(?m:$\n^)", "(?m:^)", "(?m:$)", "", "(?i)", "(?s)", "(?U)", "(?-i)", "()", "(?:)", "[a-z]+://", ".*@.*")
		}
		return r.class()
	}
	switch r.IntN(10) {
	case 0, 1, 2, 3:
		s := ""
		for range 2 + r.IntN(3) {
			s += r.pattern(depth - 1)
		}
		return s
	case 4, 5:
		s := r.pattern(depth - 1)
		for range 1 + r.IntN(3) {
			s += "|" + r.pattern(depth-1)
		}
		return r.of("(", "(?:", "(?P<n>", "(?<n>", "(?i:", "(?s:", "(?im:", "(?i-s:", "(?U:") + s + ")"
	case 6:
		return r.of("(", "(?:") + r.pattern(depth-1) + ")" + r.repeat()
	}
	return r.pattern(depth-1) + r.repeat()
}

func (r gen) repeat() string {
	a := r.IntN(4)
	s := r.of("*", "*", "+", "+", "?", "{"+strconv.Itoa(a)+"}", "{"+strconv.Itoa(a)+",}", "{"+strconv.Itoa(a)+","+strconv.Itoa(a+r.IntN(4))+"}")
	if r.IntN(60) == 0 {
		s = "{" + strconv.Itoa(20+r.IntN(80)) + "}"
	}
	return s + r.of("", "", "", "?")
}

// --- texts that fit a pattern, mostly ---

func (r gen) text(re *syntax.Regexp, b *strings.Builder) {
	times := func(lo, hi int) {
		if hi < 0 {
			hi = lo + 4
		}
		for range lo + r.IntN(hi-lo+1) {
			if b.Len() < 3000 {
				r.text(re.Sub[0], b)
			}
		}
	}
	switch re.Op {
	case syntax.OpLiteral:
		for _, c := range re.Rune {
			if re.Flags&syntax.FoldCase != 0 {
				for range r.IntN(4) {
					c = unicode.SimpleFold(c)
				}
			}
			b.WriteRune(c)
		}
	case syntax.OpCharClass:
		if len(re.Rune) > 0 {
			i := 2 * r.IntN(len(re.Rune)/2)
			lo, hi := re.Rune[i], re.Rune[i+1]
			switch r.IntN(4) {
			case 0:
				b.WriteRune(lo)
			case 1:
				b.WriteRune(hi)
			case 2:
				b.WriteRune(lo + r.Int32N(min(hi-lo+1, 100)))
			default:
				b.WriteRune(lo + r.Int32N(hi-lo+1))
			}
		}
	case syntax.OpAnyChar, syntax.OpAnyCharNotNL:
		b.WriteRune(r.letter())
	case syntax.OpStar:
		times(0, 4)
	case syntax.OpPlus:
		times(1, 4)
	case syntax.OpQuest:
		times(0, 1)
	case syntax.OpRepeat:
		times(re.Min, re.Max)
	case syntax.OpCapture, syntax.OpConcat:
		for _, s := range re.Sub {
			r.text(s, b)
		}
	case syntax.OpAlternate:
		r.text(re.Sub[r.IntN(len(re.Sub))], b)
	}
}

func (r gen) spoil(s string) string {
	for range 1 + r.IntN(2) {
		i, j := r.IntN(len(s)+1), r.IntN(len(s)+1)
		if r.IntN(4) > 0 { // mostly whole characters
			for i < len(s) && !utf8.RuneStart(s[i]) {
				i++
			}
			for j < len(s) && !utf8.RuneStart(s[j]) {
				j++
			}
		}
		i, j = min(i, j), max(i, j)
		switch r.IntN(8) {
		case 0:
			s = s[:i] + s[j:]
		case 1:
			s = s[:i] + r.of("\xff", "\xc3", "\xe4\xb8", "\xed\xa0\x80", "\xf4\x90\x80\x80", "\xc0\x80", "\x80", "\xf0\x9f\x98") + s[i:]
		case 2:
			s += r.of("\n", " ", "\x00", "a")
		case 3:
			s = r.of("\n", " ", "a") + s
		case 4:
			s = s[:j] + s[i:]
		case 5:
			if i < len(s) {
				s = s[:i] + string([]byte{byte(r.Uint32())}) + s[i+1:]
			}
		default:
			s = s[:i] + string(r.letter()) + s[i:]
		}
	}
	return s
}

// pairs writes a pattern and n texts; it returns false if Go refuses the pattern.
func (r gen) pairs(p string, n int, more ...string) bool {
	re, err := syntax.Parse(p, syntax.Perl)
	if err != nil {
		return false
	}
	if _, err := regexp.Compile(p); err != nil {
		return false
	}
	want := compilePattern(p)
	fmt.Fprintf(out, "P %x %x\n", p, regexProgram(p))
	for i := range n {
		var b strings.Builder
		r.text(re, &b)
		s := b.String()
		if i%2 == 1 {
			s = r.spoil(s)
		}
		more = append(more, s)
	}
	for _, s := range more {
		fmt.Fprintf(out, "T %x %d\n", s, bit(want.MatchString(s)))
	}
	return true
}

func random(n int, rnd *rand.Rand) {
	r := gen{rnd}
	for done := 0; done < n; {
		if r.pairs(r.pattern(1+r.IntN(4)), 6) {
			done += 6
		}
	}
}

// --- patterns of real programs, and of Go's tests ---

func files(name string, rnd *rand.Rand) {
	r := gen{rnd}
	data, err := os.ReadFile(name)
	if err != nil {
		panic(err)
	}
	everyday := []string{"", "a", "abc", "ABC-12", "a b", "ann@example.com", "a@b@c", " @ ", "12:30", "24:00", "09:15", "2026-05-01", "2026-13", "2026-12", "2026-02-30T10:00", "https://example.com/a?b=c", "http://", "ftp://x",
		"1.2345", "12.0", "é", "世界", "a\n", "\n", "a_b", "-", "_", "\xff", "Zoë", "a\tb", "x ", " x"}
	for _, l := range strings.Split(strings.TrimSpace(string(data)), "\n") {
		p, err := strconv.Unquote(l)
		if err != nil {
			panic(l)
		}
		if !r.pairs(p, 200, everyday...) {
			panic("refused: " + p)
		}
	}
	// An open \Q swallows the ")\z" of compilePattern, so a program built with Go stops when it starts. regex.c
	// takes the pattern as Go does alone: the quote ends with the pattern.
	for _, p := range []string{`\Qa.b`, `x+\Q`, `\Qa)|(b`, `(a|b)\Q*`} {
		if _, err := regexp.Compile(`\A(?:` + p + `)\z`); err == nil {
			panic("an open \\Q is no error any more")
		}
		want := compilePattern(p + `\E`)
		fmt.Fprintf(out, "P %x %x\n", p, regexProgram(p))
		for _, s := range []string{"", "a.b", "axb", "x", "xx", "a)|(b", "a", "b", "a*", "b*", "aa", "(b"} {
			fmt.Fprintf(out, "T %x %d\n", s, bit(want.MatchString(s)))
		}
	}
	// regexp/testdata/re2-search.txt: lists of strings, and lists of patterns for them
	data, err = os.ReadFile(runtime.GOROOT() + "/src/regexp/testdata/re2-search.txt")
	if err != nil {
		panic(err)
	}
	var texts []string
	in := ""
	for _, l := range strings.Split(string(data), "\n") {
		switch {
		case l == "strings":
			texts, in = nil, l
		case l == "regexps":
			in = l
		case strings.HasPrefix(l, `"`):
			s, err := strconv.Unquote(l)
			if err != nil {
				panic(l)
			}
			if in == "strings" {
				texts = append(texts, s)
			} else {
				r.pairs(s, 20, slices.Clone(texts)...)
			}
		}
	}
}

// --- hostile patterns ---

func hostile() {
	type h struct{ p, before, unit, after string }
	for _, c := range []h{
		{`(a+)+`, "", "a", "b"}, {`(a*)*`, "", "a", "b"}, {`(a|aa)+`, "", "a", "b"}, {`(a|a)*`, "", "a", "b"}, {`(.*a){12}`, "", "a", "b"}, {`(x+x+)+y`, "", "x", ""}, {`(a?){30}a{30}`, "", "a", ""},
		{`((a*)*)*b?`, "", "a", "c"}, {`(a|b|ab)*c`, "", "ab", ""}, {`.*.*.*.*=.*`, "", "x", ""}, {`([a-z]+)*\d`, "", "abc", "!"}, {`(\w+\s?)*`, "", "ab ", "!"}, {`(\b|a)*`, "", "a ", ""}, {`(?i:(k|s|ß)+)+`, "", "Kſß", "x"},
		{`([^@ ]+@[^@ ]+)?`, "a@", "b", "@"}, {`(([a-z])+.)+[A-Z]([a-z])+`, "", "a", ""}, {`(\p{L}+\P{L}*)+`, "", "世 ", ""}, {`.*[ab].{20}`, "", "ab", ""}, {`(a{0,30}){0,30}`, "", "a", ""}, {`(?:a*?)*?(?:a*?)*?$`, "", "a", "\n"},
		{`((a{10}){10}){10}b*`, strings.Repeat("a", 1000), "b", ""}, {`(\p{Lu}{50}|[^\p{Lu}]{7})*`, "", "ab ", ""},
	} {
		want := compilePattern(c.p)
		fmt.Fprintf(out, "P %x %x\n", c.p, regexProgram(c.p))
		for _, n := range []int{25000, 100000, 400000} {
			fmt.Fprintf(out, "H %x %x %d %x %d\n", c.before, c.unit, n, c.after, bit(want.MatchString(c.before+strings.Repeat(c.unit, n)+c.after)))
		}
	}
}

// --- everyday speed ---

func bench(withGo bool) {
	for _, c := range [][2]string{{`[a-z0-9_]+`, "some_user_name_01"}, {`[A-Z0-9-]+`, "AB-1234"}, {`([^@ ]+@[^@ ]+)?`, "ann.smith@example.com"}, {`([01][0-9]|2[0-3]):(00|15|30|45)`, "21:45"},
		{`https?://.*`, "https://example.com/path/to/a/page?with=query&and=more"}, {`20[0-9][0-9]-(0[1-9]|1[0-2])`, "2026-12"}, {`\p{L}+( \p{L}+)*`, "Жанна д'Арк"}, {`[a-z]+(-[a-z]+)*`, strings.Repeat("slug-of-a-page-", 12) + "x"}} {
		if !withGo {
			fmt.Fprintf(out, "P %x %x\nB %x\n", c[0], regexProgram(c[0]), c[1])
			continue
		}
		re := compilePattern(c[0])
		best := time.Hour
		for range 5 {
			t := time.Now()
			for range 200000 {
				re.MatchString(c[1])
			}
			best = min(best, time.Since(t))
		}
		fmt.Fprintf(out, "  %7.1f ns  %s\n", float64(best.Nanoseconds())/200000, c[0])
	}
}
