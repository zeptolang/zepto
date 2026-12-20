// JSON for compiled Zepto programs.
package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"strings"
	"unicode/utf16"
	"unicode/utf8"
)

// jsonNode is parsed JSON. It remembers where it stands, for error messages.
type jsonNode struct {
	kind    byte // n b i f " [ {
	text    string
	list    []*jsonNode
	keys    []string
	parent  *jsonNode
	request bool
	at      string
	form    bool // a text field of an HTML form: its type is the one asked for (web.go)
}

type jsonParser struct {
	s     string
	i     int
	depth int
}

func (p *jsonParser) fail(what string) {
	line := 1 + strings.Count(p.s[:p.i], "\n")
	col := p.i - strings.LastIndexByte(p.s[:p.i], '\n')
	failf("JSON: line %d, column %d: %s", line, col, what)
}

func (p *jsonParser) space() {
	for p.i < len(p.s) && strings.IndexByte(" \t\r\n", p.s[p.i]) >= 0 {
		p.i++
	}
}

func (p *jsonParser) peek() byte {
	p.space()
	if p.i < len(p.s) {
		return p.s[p.i]
	}
	p.fail("the text ends too early")
	return 0
}

func (p *jsonParser) value(parent *jsonNode, at string) *jsonNode {
	n := &jsonNode{parent: parent, at: at}
	c := p.peek()
	if p.depth++; p.depth > jsonDepth {
		p.fail("nested too deeply")
	}
	defer func() { p.depth-- }()
	switch {
	case c == '{' || c == '[':
		n.kind = c
		p.i++
		end := c + 2 // the closing bracket
		if p.peek() == end {
			p.i++
			return n
		}
		for {
			at := "[" + strconv.Itoa(len(n.list)) + "]"
			if c == '{' {
				if p.peek() != '"' {
					p.fail("expected a key in double quotes")
				}
				k := p.str()
				if p.peek() != ':' {
					p.fail("expected `:`")
				}
				p.i++
				n.keys = append(n.keys, k)
				at = "." + k
			}
			n.list = append(n.list, p.value(n, at))
			d := p.peek()
			if d != ',' && d != end {
				p.fail("expected `,` or `" + string(end) + "`")
			}
			p.i++
			if d == end {
				return n
			}
		}
	case c == '"':
		n.kind, n.text = '"', p.str()
	case c == '-' || isDig(c):
		start := p.i
		for p.i < len(p.s) && strings.IndexByte("+-.eE0123456789", p.s[p.i]) >= 0 {
			p.i++
		}
		n.kind, n.text = 'i', p.s[start:p.i]
		if strings.ContainsAny(n.text, ".eE") {
			n.kind = 'f'
		}
		if !json.Valid([]byte(n.text)) {
			p.i = start
			p.fail("bad number " + n.text)
		}
	default:
		for _, w := range []string{"true", "false", "null"} {
			if strings.HasPrefix(p.s[p.i:], w) {
				p.i += len(w)
				n.kind, n.text = 'b', w
				if w == "null" {
					n.kind = 'n'
				}
				return n
			}
		}
		p.fail("unexpected " + quote(firstChar(p.s[p.i:])))
	}
	return n
}

func firstChar(s string) string {
	_, n := utf8.DecodeRuneInString(s)
	return s[:n]
}

func (p *jsonParser) str() string {
	p.i++
	start := p.i
	for p.i < len(p.s) && p.s[p.i] != '"' && p.s[p.i] != '\\' && p.s[p.i] >= ' ' {
		p.i++
	}
	if p.i < len(p.s) && p.s[p.i] == '"' {
		p.i++
		return p.s[start : p.i-1]
	}
	b := []byte(p.s[start:p.i])
	hex := func() rune {
		if p.i+4 <= len(p.s) {
			if v, err := strconv.ParseUint(p.s[p.i:p.i+4], 16, 16); err == nil {
				p.i += 4
				return rune(v)
			}
		}
		p.fail("bad \\u escape")
		return 0
	}
	for {
		if p.i >= len(p.s) {
			p.fail("a string is not closed")
		}
		c := p.s[p.i]
		if c < ' ' {
			p.fail("a control character in a string must be escaped")
		}
		p.i++
		switch {
		case c == '"':
			return string(b)
		case c != '\\':
			b = append(b, c)
			continue
		case p.i >= len(p.s):
			p.fail("a string is not closed")
		}
		c = p.s[p.i]
		p.i++
		if j := strings.IndexByte(`"\/bfnrt`, c); j >= 0 {
			b = append(b, "\"\\/\b\f\n\r\t"[j])
		} else if c == 'u' {
			r := hex()
			if utf16.IsSurrogate(r) {
				if strings.HasPrefix(p.s[p.i:], `\u`) {
					p.i += 2
					r = utf16.DecodeRune(r, hex())
				}
				if utf16.IsSurrogate(r) || r == utf8.RuneError {
					p.fail("half a character in a \\u escape")
				}
			}
			b = utf8.AppendRune(b, r)
		} else {
			p.i--
			p.fail("unknown escape in a string")
		}
	}
}

func parseJSON[T any](s string, conv func(*jsonNode) T) T {
	p := &jsonParser{s: s}
	n := p.value(nil, "")
	if p.space(); p.i < len(p.s) {
		p.fail("unexpected text after the value")
	}
	return conv(n)
}

// fromRequest reports whether the JSON is the body of a web request.
func (n *jsonNode) fromRequest() bool {
	for n.parent != nil {
		n = n.parent
	}
	return n.request
}

func (n *jsonNode) path() string {
	path := ""
	for m := n; m != nil; m = m.parent {
		path = m.at + path
	}
	if path == "" {
		path = "the value"
	}
	return path
}

func (n *jsonNode) bad(want string) {
	path := n.path()
	have := map[byte]string{'n': "null", 'b': "a bool", 'i': "an int", 'f': "a float", '"': "a string", '[': "a list", '{': "an object"}[n.kind]
	if n.form {
		have = quote(n.text)
	}
	failf("JSON: %s should be %s, but it is %s", path, want, have)
}

func (n *jsonNode) want(kind byte, what string) {
	if n.form {
		n.retype(kind)
	}
	if n.kind != kind {
		n.bad(what)
	}
}

// broken reports a value that does not follow a rule such as str(1..200).
func (n *jsonNode) broken(m string) {
	path := ""
	for k := n; k != nil; k = k.parent {
		path = k.at + path
	}
	fail("JSON: " + path + " " + m)
}

func (n *jsonNode) tuple(k int) {
	if n.kind != '[' || len(n.list) != k {
		n.bad(fmt.Sprintf("a list of %d values", k))
	}
}

func (n *jsonNode) field(name string) *jsonNode {
	for i := len(n.keys) - 1; i >= 0; i-- {
		if n.keys[i] == name {
			return n.list[i]
		}
	}
	return nil
}

func (n *jsonNode) missing(name string) {
	path := ""
	for m := n; m != nil; m = m.parent {
		path = m.at + path
	}
	failf("JSON: %s.%s is missing", path, name)
}

// variant reads "Name" or {"Name": ...}.
func (n *jsonNode) variant() (string, *jsonNode) {
	if n.kind == '"' {
		return n.text, nil
	}
	if n.kind == '{' && len(n.list) == 1 {
		return n.keys[0], n.list[0]
	}
	return "", nil
}

func jsonToInt(n *jsonNode) int {
	if n.form {
		n.retype('i')
	}
	if n.kind == 'i' {
		v, err := strconv.Atoi(n.text)
		if err != nil {
			n.bad("an int of at most 64 bits")
		}
		if n.fromRequest() && (v > maxSafe || v < -maxSafe) {
			failf("JSON: %s is too large: whole numbers in requests must be between -2^53 and 2^53", n.path())
		}
		return v
	}
	n.bad("an int") // also 5.0 and 1e3: as in Python, they are floats
	return 0
}

func jsonToBig(n *jsonNode) *Big {
	n.want('i', "an int")
	return bigLit(n.text)
}

func jsonToFloat(n *jsonNode) float64 {
	if n.form {
		n.retype('f')
	}
	if n.kind != 'i' && n.kind != 'f' {
		n.bad("a number")
	}
	f, err := strconv.ParseFloat(n.text, 64)
	if err != nil {
		failf("JSON: %s is too large for a float", n.path())
	}
	return f
}

func jsonToBool(n *jsonNode) bool  { n.want('b', "a bool"); return n.text == "true" }
func jsonToStr(n *jsonNode) string { n.want('"', "a string"); return n.text }

func jsonToList[T any](f func(*jsonNode) T) func(*jsonNode) *List[T] {
	return func(n *jsonNode) *List[T] {
		n.want('[', "a list")
		r := make([]T, len(n.list))
		for i, c := range n.list {
			r[i] = f(c)
		}
		return &List[T]{r}
	}
}

func jsonToSet[T comparable](f func(*jsonNode) T) func(*jsonNode) *Set[T] {
	return func(n *jsonNode) *Set[T] { return setFrom(jsonToList(f)(n)) }
}

func jsonToOpt[T any](f func(*jsonNode) T) func(*jsonNode) Opt[T] {
	return func(n *jsonNode) Opt[T] {
		if n.kind == 'n' || n.form && n.kind == '"' && n.text == "" { // an empty field of a form
			return Opt[T]{}
		}
		return Opt[T]{f(n), true}
	}
}

func jsonKeyStr(k string, _ *jsonNode) string { return k }

func jsonKeyInt(k string, n *jsonNode) int {
	v, err := strconv.Atoi(k)
	if err != nil {
		failf("JSON: the key %s should be an int", quote(k))
	}
	return v
}

func jsonToMap[K comparable, V any](key func(string, *jsonNode) K, f func(*jsonNode) V) func(*jsonNode) *Map[K, V] {
	return func(n *jsonNode) *Map[K, V] {
		n.want('{', "an object")
		m := &Map[K, V]{}
		for i, c := range n.list {
			m.set(key(n.keys[i], c), f(c))
		}
		return m
	}
}

// jsonWriter writes JSON, on one line or indented.
// jsonDepth is how deep JSON may be nested, in requests and in the data file.
const jsonDepth = 10000

type jsonWriter struct {
	b      []byte
	indent int
	level  int
	empty  bool
	stored bool // the JSON goes into the data file, which keeps text only
}

func writeJSON[T any](x T, f func(T, *jsonWriter), indent int) string {
	w := &jsonWriter{indent: indent}
	f(x, w)
	return string(w.b)
}

func (w *jsonWriter) raw(s string) { w.b = append(w.b, s...) }

func (w *jsonWriter) line() {
	if w.indent > 0 {
		w.raw("\n" + strings.Repeat(" ", w.indent*w.level))
	}
}

func (w *jsonWriter) open(c byte) {
	w.b = append(w.b, c)
	if w.level++; w.stored && w.level >= jsonDepth-1 { // it could not be read back
		fail(fmt.Sprintf("a value nested more than %d deep cannot be stored", jsonDepth-10))
	}
	w.empty = true
}

func (w *jsonWriter) item() {
	if !w.empty {
		w.raw(",")
		if w.indent == 0 {
			w.raw(" ")
		}
	}
	w.empty = false
	w.line()
}

func (w *jsonWriter) key(k string) {
	w.item()
	jsonStr(k, w)
	w.raw(": ")
}

func (w *jsonWriter) close(c byte) {
	w.level--
	if !w.empty {
		w.line()
	}
	w.empty = false
	w.b = append(w.b, c)
}

func jsonInt(n int, w *jsonWriter)   { w.b = strconv.AppendInt(w.b, int64(n), 10) }
func jsonBig(n *Big, w *jsonWriter)  { w.raw(n.String()) }
func jsonBool(b bool, w *jsonWriter) { w.b = strconv.AppendBool(w.b, b) }

func jsonFloat(f float64, w *jsonWriter) {
	if math.IsNaN(f) || math.IsInf(f, 0) {
		fail("JSON has no " + showFloat(f))
	}
	w.raw(showFloat(f))
}

func jsonStr(s string, w *jsonWriter) {
	if w.stored && !utf8.ValidString(s) { // JSON would store something else in its place, without a word
		// such a str came with a request: in a header, in the raw body or in an upload
		failStatus(400, "a table keeps only text, and this str is not UTF-8: save bytes with `write_file`")
	}
	var b bytes.Buffer
	e := json.NewEncoder(&b)
	e.SetEscapeHTML(false)
	e.Encode(s)
	w.b = append(w.b, bytes.TrimSuffix(b.Bytes(), []byte("\n"))...)
}

func jsonList[T any](f func(T, *jsonWriter)) func(*List[T], *jsonWriter) {
	return func(l *List[T], w *jsonWriter) {
		w.open('[')
		for _, x := range l.a {
			w.item()
			f(x, w)
		}
		w.close(']')
	}
}

func jsonSet[T comparable](f func(T, *jsonWriter)) func(*Set[T], *jsonWriter) {
	return func(s *Set[T], w *jsonWriter) { jsonList(f)(setList(s), w) }
}

func jsonOpt[T any](f func(T, *jsonWriter)) func(Opt[T], *jsonWriter) {
	return func(o Opt[T], w *jsonWriter) {
		if o.ok {
			f(o.v, w)
		} else {
			w.raw("null")
		}
	}
}

func jsonMap[K comparable, V any](f func(V, *jsonWriter)) func(*Map[K, V], *jsonWriter) {
	return func(m *Map[K, V], w *jsonWriter) {
		w.open('{')
		for it := m.iter(); it.next(); {
			w.key(fmt.Sprint(it.k))
			f(it.v, w)
		}
		w.close('}')
	}
}
