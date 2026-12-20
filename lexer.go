package main

import (
	"encoding/json"
	"fmt"
	"slices"
	"sort"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// Pos is a 1-based source position. File is the number of the file in the program.
type Pos struct {
	Line, Col int
	File      int
}

// Source is one file of a program. Name is what messages call it: its path inside the folder that was given.
type Source struct {
	Name string
	Text string
}

// Diag is one compile error, with an optional hint that says how to fix it.
type Diag struct {
	Pos     Pos
	Msg     string
	Help    string
	Also    string // what is at AlsoPos, such as "also declared at"
	AlsoPos Pos
	NoPos   bool // about the program as a whole
	Cause   bool // other errors are probably its consequences: it is shown first
}

// Diags collects errors. The parser stops at the first one; the checker keeps going.
type Diags struct {
	list []Diag
}

func (d *Diags) add(p Pos, help, format string, args ...any) {
	d.add2(p, "", Pos{}, help, format, args...)
}

// add2 reports an error that has a second place.
func (d *Diags) add2(p Pos, also string, alsoPos Pos, help, format string, args ...any) {
	m := Diag{Pos: p, Msg: fmt.Sprintf(format, args...), Help: help, Also: also, AlsoPos: alsoPos}
	for _, x := range d.list {
		if x.Pos == m.Pos {
			return // one error per place: later ones are usually consequences
		}
	}
	d.list = append(d.list, m)
}

// cause marks the error at a place as one that others follow from.
func (d *Diags) cause(p Pos) {
	for i := range d.list {
		if d.list[i].Pos == p {
			d.list[i].Cause = true
		}
	}
}

func (d *Diags) sort() {
	sort.SliceStable(d.list, func(i, j int) bool {
		a, b := &d.list[i], &d.list[j]
		return a.Cause && !b.Cause || a.Cause == b.Cause && before(a.Pos, b.Pos)
	})
}

func before(a, b Pos) bool {
	return a.File < b.File || a.File == b.File && (a.Line < b.Line || a.Line == b.Line && a.Col < b.Col)
}

// Render prints the errors the way compilers usually do, with the source line and a caret.
func (d *Diags) Render(files []*Source) string {
	const limit = 20
	d.sort()
	// The same message three times or more in a row (a file full of `def`) is shown twice, and then
	// only the lines of the others.
	type shown struct {
		Diag
		again []int // lines where the same message follows at once
	}
	var list []shown
	run := 0
	for i, e := range d.list {
		if p := d.list[max(i-1, 0)]; i > 0 && !e.NoPos && !p.NoPos && e.Msg == p.Msg && e.Help == p.Help && e.Pos.File == p.Pos.File && e.Also == "" {
			run++
		} else {
			run = 1
		}
		if run > 2 {
			list[len(list)-1].again = append(list[len(list)-1].again, e.Pos.Line)
		} else {
			list = append(list, shown{Diag: e})
		}
	}
	lines := map[int][]string{}
	var b strings.Builder
	for i, e := range list {
		if i == limit {
			n := 0
			for _, r := range list[limit:] {
				n += 1 + len(r.again)
			}
			if n == 1 {
				b.WriteString("... and 1 more error\n")
			} else {
				fmt.Fprintf(&b, "... and %d more errors\n", n)
			}
			break
		}
		if e.NoPos {
			fmt.Fprintf(&b, "error: %s\n", e.Msg)
		} else {
			fmt.Fprintf(&b, "%s:%d:%d: error: %s\n", files[e.Pos.File].Name, e.Pos.Line, e.Pos.Col, e.Msg)
			if lines[e.Pos.File] == nil {
				lines[e.Pos.File] = strings.Split(files[e.Pos.File].Text, "\n")
			}
			if ls := lines[e.Pos.File]; e.Pos.Line >= 1 && e.Pos.Line <= len(ls) {
				line := strings.ReplaceAll(strings.TrimRight(ls[e.Pos.Line-1], "\r"), "\t", " ")
				fmt.Fprintf(&b, "    %s\n", line)
				if e.Pos.Col-1 <= len(line) {
					pad := utf8.RuneCountInString(line[:e.Pos.Col-1])
					fmt.Fprintf(&b, "    %s^\n", strings.Repeat(" ", pad))
				}
			}
		}
		if e.Also != "" {
			fmt.Fprintf(&b, "    %s %s:%d:%d\n", e.Also, files[e.AlsoPos.File].Name, e.AlsoPos.Line, e.AlsoPos.Col)
		}
		if e.Help != "" {
			fmt.Fprintf(&b, "    help: %s\n", e.Help)
		}
		if n := len(e.again); n > 0 {
			var at []string
			for _, l := range e.again[:min(n, 12)] {
				at = append(at, strconv.Itoa(l))
			}
			if n > 12 {
				at = append(at, "...")
			}
			fmt.Fprintf(&b, "... and %d more %q (%s %s)\n", n, e.Msg, map[bool]string{true: "line", false: "lines"}[n == 1], strings.Join(at, ", "))
		}
	}
	return b.String()
}

// JSON writes all errors as one JSON list, in the same order. Lines and columns start at 1, and
// columns count bytes. An error about the program as a whole has no file and line 0.
func (d *Diags) JSON(files []*Source) string {
	type diag struct {
		File     string `json:"file"`
		Line     int    `json:"line"`
		Col      int    `json:"col"`
		Severity string `json:"severity"`
		Message  string `json:"message"`
		Help     string `json:"help"`
	}
	d.sort()
	out := []diag{}
	for _, e := range d.list {
		j := diag{Severity: "error", Message: e.Msg, Help: e.Help}
		if !e.NoPos {
			j.File, j.Line, j.Col = files[e.Pos.File].Name, e.Pos.Line, e.Pos.Col
		}
		if e.Also != "" {
			j.Message += fmt.Sprintf(" (%s %s:%d:%d)", e.Also, files[e.AlsoPos.File].Name, e.AlsoPos.Line, e.AlsoPos.Col)
		}
		out = append(out, j)
	}
	var b strings.Builder
	enc := json.NewEncoder(&b)
	enc.SetEscapeHTML(false)
	enc.Encode(out)
	return strings.TrimSpace(b.String())
}

type TokKind int

const (
	tEOF TokKind = iota
	tNL
	tIdent
	tKeyword
	tInt
	tFloat
	tStr
	tFStr
	tOp
	tErr // text that could not be read: Err says why
)

type Token struct {
	Kind   TokKind
	Text   string // identifier, operator, number text, or decoded string value
	Pos    Pos
	End    Pos
	Off    int // the text is src[Off:EndOff]
	EndOff int
	Parts  []FPart // f-strings only
	Err    *Diag   // tErr only
}

// FPart is a piece of an f-string: literal text, or an expression with a format spec.
type FPart struct {
	Lit    string
	Toks   []Token // expression tokens, nil for literal text
	Spec   []FPart // the part after ':', which may itself contain {expressions}
	HasFmt bool
	Pos    Pos
}

var keywords = map[string]bool{}

func init() {
	for _, k := range strings.Fields("fn struct enum let if elif else while for in match return break continue try catch and or not true false none") {
		keywords[k] = true
	}
}

type syntaxError struct{ d Diag }

func failAt(p Pos, help, format string, args ...any) {
	panic(syntaxError{Diag{Pos: p, Msg: fmt.Sprintf(format, args...), Help: help}})
}

type lexer struct {
	src       string
	i         int
	line, col int
	toks      []Token
	file      int
	inner     bool // lexing the inside of an f-string
	start     int  // where the current token starts
	comments  []Comment
}

// Comment is kept for the formatter. It stands before token number Tok.
type Comment struct {
	Text    string
	Tok     int
	OwnLine bool
	Line    int
}

func lex(src string, at Pos, inner bool) []Token {
	toks, _ := lexAll(src, at, inner)
	return toks
}

func lexAll(src string, at Pos, inner bool) ([]Token, []Comment) {
	lx := &lexer{src: src, line: at.Line, col: at.Col, file: at.File, inner: inner}
	for lx.step() {
	}
	lx.start = lx.i
	lx.emit(tEOF, "", lx.pos())
	return lx.toks, lx.comments
}

// declWords start a declaration of the top level. After a syntax error, reading goes on at the next
// line that starts with one of them in its first column.
var declWords = strings.Fields("fn struct enum table route type let test import migrate drop every")

// step reads one token. Text that cannot be read becomes a token of its own, which the parser reports
// as the error of the declaration it is in; reading goes on at the next declaration.
func (lx *lexer) step() (more bool) {
	if lx.inner {
		return lx.next() // the string around it reports the error
	}
	defer func() {
		if r := recover(); r != nil {
			se, ok := r.(syntaxError)
			if !ok {
				panic(r)
			}
			lx.toks = append(lx.toks, Token{Kind: tErr, Pos: se.d.Pos, End: se.d.Pos, Err: &se.d})
			for more = lx.i < len(lx.src); lx.i < len(lx.src); {
				if nl := strings.IndexByte(lx.src[lx.i:], '\n'); nl < 0 {
					lx.advance(len(lx.src) - lx.i)
				} else if lx.advance(nl + 1); slices.ContainsFunc(slices.Concat(declWords, otherDecls), func(w string) bool {
					rest := lx.src[lx.i:]
					return strings.HasPrefix(rest, w) && (len(rest) == len(w) || !isIdent(rest[len(w)]))
				}) {
					break
				}
			}
			lx.start = lx.i
			lx.emit(tNL, "\n", lx.pos())
		}
	}()
	return lx.next()
}

// freshLine reports whether nothing stands before this point on its line.
func (lx *lexer) freshLine() bool {
	for i := len(lx.toks) - 1; i >= 0; i-- {
		if t := &lx.toks[i]; t.Kind != tNL || t.Text == ";" {
			return t.End.Line != lx.line
		}
	}
	return true
}

// comment skips to the end of the line.
func (lx *lexer) comment(own bool) {
	line, from := lx.line, lx.i
	for lx.i < len(lx.src) && lx.src[lx.i] != '\n' {
		lx.advance(1)
	}
	text := strings.TrimSpace(strings.TrimLeft(lx.src[from:lx.i], "#/"))
	lx.comments = append(lx.comments, Comment{text, len(lx.toks), own, line})
}

func (lx *lexer) pos() Pos { return Pos{lx.line, lx.col, lx.file} }

func (lx *lexer) emit(k TokKind, text string, p Pos) {
	lx.toks = append(lx.toks, Token{Kind: k, Text: text, Pos: p, End: lx.pos(), Off: lx.start, EndOff: lx.i})
}

func (lx *lexer) peek(n int) byte {
	if lx.i+n < len(lx.src) {
		return lx.src[lx.i+n]
	}
	return 0
}

func (lx *lexer) advance(n int) {
	for ; n > 0 && lx.i < len(lx.src); n-- {
		if lx.src[lx.i] == '\n' {
			lx.line++
			lx.col = 1
		} else {
			lx.col++
		}
		lx.i++
	}
}

func isDigit(c byte) bool { return c >= '0' && c <= '9' }
func isIdent(c byte) bool {
	return c == '_' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || isDigit(c)
}

var ops = strings.Fields("**= //= <<= >>= ... ** // << >> == != <= >= => -> ?? && || += -= *= /= %= &= |= ^= .. ++ -- :: + - * / % & | ^ ~ < > = ( ) [ ] { } , : . ? ! ;")

func (lx *lexer) next() bool {
	if lx.i >= len(lx.src) {
		return false
	}
	c := lx.src[lx.i]
	p := lx.pos()
	lx.start = lx.i
	startOfLine := len(lx.toks) == 0 || lx.toks[len(lx.toks)-1].Kind == tNL
	switch {
	case c == '\n':
		lx.advance(1)
		lx.emit(tNL, "\n", p)
	case c == ' ' || c == '\t' || c == '\r':
		lx.advance(1)
	case c == '#':
		lx.comment(lx.freshLine())
	case c == ';':
		lx.advance(1)
		lx.emit(tNL, ";", p)
	case isDigit(c):
		lx.number()
	case c == '"' || c == '\'':
		lx.str(p, false, false)
	case (c == 'f' || c == 'r') && (lx.peek(1) == '"' || lx.peek(1) == '\''):
		lx.advance(1)
		lx.str(p, c == 'f', c == 'r')
	case strings.HasPrefix(lx.src[lx.i:], "html\"") || strings.HasPrefix(lx.src[lx.i:], "html'"):
		lx.advance(4)
		lx.str(p, true, false)
		lx.toks[len(lx.toks)-1].Text = "html"
	case isIdent(c):
		j := lx.i
		for j < len(lx.src) && isIdent(lx.src[j]) {
			j++
		}
		w := lx.src[lx.i:j]
		lx.advance(j - lx.i)
		afterDot := len(lx.toks) > 0 && lx.toks[len(lx.toks)-1].Text == "." && lx.toks[len(lx.toks)-1].Kind == tOp
		if keywords[w] && !afterDot {
			lx.emit(tKeyword, w, p)
		} else {
			lx.emit(tIdent, w, p)
		}
	default:
		if c >= utf8.RuneSelf {
			r, _ := utf8.DecodeRuneInString(lx.src[lx.i:])
			if unicode.IsSpace(r) || r == '\uFEFF' {
				lx.advance(utf8.RuneLen(r))
				return true
			}
			failAt(p, "names use ASCII letters, digits and _", "unexpected character %q", r)
		}
		if startOfLine && strings.HasPrefix(lx.src[lx.i:], "//") { // can only be a comment here
			lx.comment(true)
			return true
		}
		if strings.HasPrefix(lx.src[lx.i:], "/*") {
			failAt(p, "comments start with #", "this is not a Zepto comment")
		}
		for _, op := range ops {
			if strings.HasPrefix(lx.src[lx.i:], op) {
				lx.advance(len(op))
				switch op {
				case "&&":
					failAt(p, "write `and`", "unexpected `&&`")
				case "||":
					failAt(p, "write `or`", "unexpected `||`")
				}
				lx.emit(tOp, op, p)
				return true
			}
		}
		help := "this character means nothing here: remove it"
		switch c {
		case '`':
			help = "text is written between \" or ', and a text of several lines between \"\"\" and \"\"\""
		case '$':
			help = "names have no `$`; a value is put into a text with f\"...{name}...\""
		case '@':
			help = "there are no decorators; a route is declared with `route GET \"/path\" () -> T { ... }`"
		case '\\':
			help = "a line goes on by itself inside brackets or after an operator: remove the `\\`"
		}
		if c == '\\' { // %q would double it
			failAt(p, help, `unexpected character '\'`)
		}
		failAt(p, help, "unexpected character %q", c)
	}
	return true
}

func (lx *lexer) number() {
	p, start := lx.pos(), lx.i
	if len(lx.toks) > 0 {
		if t := lx.toks[len(lx.toks)-1]; t.Kind == tOp && t.Text == "." { // tuple field: t.0.1
			for isDigit(lx.peek(0)) {
				lx.advance(1)
			}
			lx.emit(tInt, lx.src[start:lx.i], p)
			return
		}
	}
	kind := tInt
	if lx.src[lx.i] == '0' && strings.IndexByte("xXbBoO", lx.peek(1)) >= 0 && lx.peek(1) != 0 {
		lx.advance(2)
		for isIdent(lx.peek(0)) {
			lx.advance(1)
		}
	} else {
		digits := func() {
			for isDigit(lx.peek(0)) || lx.peek(0) == '_' && isDigit(lx.peek(1)) {
				lx.advance(1)
			}
		}
		digits()
		if lx.peek(0) == '.' && isDigit(lx.peek(1)) {
			kind = tFloat
			lx.advance(1)
			digits()
		}
		if c := lx.peek(0); c == 'e' || c == 'E' {
			n := 1
			if s := lx.peek(1); s == '+' || s == '-' {
				n = 2
			}
			if isDigit(lx.peek(n)) {
				kind = tFloat
				lx.advance(n)
				digits()
			}
		}
		if isIdent(lx.peek(0)) {
			failAt(lx.pos(), "number literals have no type suffix", "unexpected %q after a number", lx.peek(0))
		}
	}
	lx.emit(kind, strings.ReplaceAll(lx.src[start:lx.i], "_", ""), p)
}

// str reads a string literal; lx.i is at the opening quote.
func (lx *lexer) str(p Pos, isF, raw bool) {
	q := lx.src[lx.i]
	triple := lx.peek(1) == q && lx.peek(2) == q
	n := 1
	if triple {
		n = 3
	}
	lx.advance(n)
	parts := lx.strBody(p, isF, raw, func() bool {
		if triple {
			return lx.peek(0) == q && lx.peek(1) == q && lx.peek(2) == q
		}
		return lx.peek(0) == q
	}, triple)
	lx.advance(n)
	if !isF {
		s := ""
		if len(parts) > 0 {
			s = parts[0].Lit
		}
		lx.emit(tStr, s, p)
		return
	}
	lx.emit(tFStr, "", p)
	lx.toks[len(lx.toks)-1].Parts = parts
}

func (lx *lexer) strBody(p Pos, isF, raw bool, end func() bool, multiline bool) []FPart {
	var parts []FPart
	var b strings.Builder
	flush := func() {
		if b.Len() > 0 {
			parts = append(parts, FPart{Lit: b.String()})
			b.Reset()
		}
	}
	for !end() {
		if lx.i >= len(lx.src) || lx.peek(0) == '\n' && !multiline {
			if multiline {
				failAt(p, "add `\"\"\"` where the text ends", "this `\"\"\"` is not closed before the end of the file")
			}
			failAt(p, "close it with the same quote on this line; a text of several lines stands between \"\"\" and \"\"\"", "this string is not closed")
		}
		c := lx.src[lx.i]
		switch {
		case c == '\\' && !raw:
			lx.escape(&b)
		case isF && (c == '{' || c == '}') && lx.peek(1) == c:
			b.WriteByte(c)
			lx.advance(2)
		case isF && c == '{':
			flush()
			parts = append(parts, lx.hole())
		case isF && c == '}':
			failAt(lx.pos(), "write }} for a literal brace", "single } in an f-string")
		default:
			b.WriteByte(c)
			lx.advance(1)
		}
	}
	flush()
	return parts
}

func (lx *lexer) escape(b *strings.Builder) {
	p := lx.pos()
	c := lx.peek(1)
	lx.advance(2)
	hex := func(s string) int {
		n := 0
		for i := 0; i < len(s); i++ {
			d := strings.IndexByte("0123456789abcdef", s[i]|0x20)
			if isDigit(s[i]) {
				d = int(s[i] - '0')
			}
			if d < 0 {
				return -1
			}
			n = n*16 + d
		}
		return n
	}
	fixed := func(k int) int {
		if lx.i+k > len(lx.src) {
			return -1
		}
		n := hex(lx.src[lx.i : lx.i+k])
		lx.advance(k)
		return n
	}
	simple := map[byte]byte{'n': '\n', 't': '\t', 'r': '\r', '0': 0, '\\': '\\', '"': '"', '\'': '\'', 'b': '\b', 'f': '\f', 'a': '\a', 'v': '\v', '{': '{', '}': '}'}
	n := -1
	switch {
	case c == '\n':
		return
	case c == 'x':
		n = fixed(2)
	case c == 'u' && lx.peek(0) == '{':
		if j := strings.IndexByte(lx.src[lx.i:], '}'); j > 1 {
			n = hex(lx.src[lx.i+1 : lx.i+j])
			lx.advance(j + 1)
		}
	case c == 'u':
		n = fixed(4)
	case c == 'U':
		n = fixed(8)
	default:
		if r, ok := simple[c]; ok {
			b.WriteByte(r)
			return
		}
	}
	if n < 0 || n > 0x10FFFF {
		failAt(p, `write \\ for a backslash`, "unknown escape sequence in a string")
	}
	b.WriteRune(rune(n))
}

// hole reads {expression:spec} inside an f-string.
func (lx *lexer) hole() FPart {
	open := lx.pos()
	lx.advance(1)
	start, at := lx.i, lx.pos()
	depth := 0
	for {
		c := lx.peek(0)
		if c == 0 {
			failAt(open, "close it with `}` on this line; a brace itself is written `{{`", "this { is not closed")
		}
		if c == '"' || c == '\'' { // a nested string literal
			lx.advance(1)
			for lx.peek(0) != c {
				if lx.peek(0) == 0 || lx.peek(0) == '\n' {
					failAt(open, "close it with `}` on this line; a brace itself is written `{{`", "this { is not closed")
				}
				if lx.peek(0) == '\\' {
					lx.advance(1)
				}
				lx.advance(1)
			}
			lx.advance(1)
			continue
		}
		if depth == 0 && (c == '}' || c == ':') {
			break
		}
		if c == '(' || c == '[' || c == '{' {
			depth++
		}
		if c == ')' || c == ']' || c == '}' {
			depth--
		}
		lx.advance(1)
	}
	part := FPart{Pos: at, Toks: lex(lx.src[start:lx.i], at, true)}
	if len(part.Toks) == 1 {
		failAt(open, "write {{ for a literal brace", "empty {} in an f-string")
	}
	if lx.peek(0) == ':' {
		lx.advance(1)
		part.HasFmt = true
		part.Spec = lx.strBody(open, true, false, func() bool { return lx.peek(0) == '}' }, false)
	}
	lx.advance(1)
	return part
}
