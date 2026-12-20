// What a compiled Zepto program says about its stored data: the tables with their columns and types,
// and what the author wrote about data that is already there (`was`, `drop`, `migrate`). Generated
// code fills `declared` in before main runs. This file does not depend on how rows are kept.
package main

import (
	"bufio"
	"crypto/rand"
	"errors"
	"fmt"
	"io"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
)

// schemaCol is a column of a table, or a field of the struct that a migrate reads stored rows as.
type schemaCol struct {
	name, typ, was, at string // typ as the data file records it; was: the name in stored data, or ""; at: file:line
	def, unique        bool   // def: it has a default, so a stored row without it can be filled
}

type schemaTable struct {
	name, was, at string // at: file:line of the declaration
	cols          []schemaCol
}

// schemaDrop is stored data that the author allows to delete: a table (col is "") or a column.
type schemaDrop struct{ table, col, at string }

// schemaMigrate is code that runs once for every stored row of a table.
type schemaMigrate struct {
	name, table, old, hash, at string      // old: the struct that the stored row is read as, or ""
	sets                       []string    // the columns that the code assigns; "Table.column" if it runs one time
	names                      []string    // the tables that the code names
	changes                    []string    // what it may change, also in functions: "Table.column", "Table.*", "+Table" for new rows
	oldCols                    []schemaCol // the fields of that struct
	run                        func(row any, old *jsonNode)
}

// once tells that a migrate runs one time with all tables, not for every row of one.
func (m *schemaMigrate) once() bool { return m.table == "" }

func (m *schemaMigrate) worksOn(table string) bool {
	return m.table == table || m.once() && slices.Contains(m.names, table)
}

func (m *schemaMigrate) assigns(table, col string) bool {
	if m.once() {
		col = table + "." + col
	}
	return slices.Contains(m.sets, col)
}

// declared.types holds the structs and enums that columns use, by name: "struct{city: str, zip: str =}"
// (the = marks a field with a default) or "enum{Dot, Circle(r: float), Pair(int, int)}".
var declared = struct {
	tables   []*schemaTable
	serves   bool // the program calls serve()
	types    map[string]string
	drops    []schemaDrop
	migrates []*schemaMigrate
}{types: map[string]string{}}

// anyTable is what the data file needs from a table, however its rows are kept.
type anyTable interface {
	tableName() string
	load(n *jsonNode) // put or replace one row
	drop(id int)      // delete the row if it is there; the id is never used again
	lastID() int
	setLast(id int)
	size() int
	writeAll(f func(line string))  // every row as one line of the file, by id
	row(id int) any                // the row a migrate works on, or nil
	collisions() []clash           // rows that share a value in a unique column, at most ten pairs
	broken() (int, string, string) // a row that breaks a rule of a column, how, and what to write
	references() []ref             // the columns that refer to other tables
	pointing(i int, id int) []any  // the rows whose reference number i is the row with this id
	removeRow(r any)               // deletes it and nothing else
	idOf(r any) int
	reset() // forget all rows
}

var tables []anyTable

// clash is two rows with the same value in a unique column.
type clash struct {
	col, value string
	a, b       int
}

func (c clash) rule() string {
	if strings.Contains(c.col, ", ") {
		return "the table says `unique(" + c.col + ")`"
	}
	return "the column is `unique`"
}

// --- types, as the data file records them ---

// stype is a parsed type: `[int]`, `{str: Addr}?`, ...
type stype struct {
	k    byte // i f g b s: int float big bool str; [ list, S set, { map, ( tuple, ? optional, N a struct or enum by name, o anything else
	name string
	args []*stype
}

type sfield struct {
	name string // "" in a variant with unnamed fields
	t    *stype
	def  bool
}

type svariant struct {
	name   string
	fields []sfield
}

// sdef is what a name stands for: a struct, an enum, or JSON of any shape.
type sdef struct {
	kind     byte // s e j
	fields   []sfield
	variants []svariant
}

// typeEnv holds the named types of one side: of the stored data or of the program.
type typeEnv struct {
	text map[string]string
	defs map[string]*sdef
}

func (e *typeEnv) def(name string) *sdef {
	d, ok := e.defs[name]
	if !ok {
		if s, has := e.text[name]; has {
			d = readDef(s)
		}
		if e.defs == nil {
			e.defs = map[string]*sdef{}
		}
		e.defs[name] = d
	}
	return d
}

type typeReader struct {
	s   string
	i   int
	bad bool
}

func (r *typeReader) eat(tok string) bool {
	for r.i < len(r.s) && r.s[r.i] == ' ' {
		r.i++
	}
	if strings.HasPrefix(r.s[r.i:], tok) {
		r.i += len(tok)
		return true
	}
	return false
}

func (r *typeReader) need(tok string) { r.bad = r.bad || !r.eat(tok) }

func (r *typeReader) word() string {
	r.eat("")
	j := r.i
	for j < len(r.s) && (r.s[j] == '_' || r.s[j] == '.' || isDig(r.s[j]) || r.s[j]|32 >= 'a' && r.s[j]|32 <= 'z') {
		j++
	}
	w := r.s[r.i:j]
	r.i = j
	return w
}

func (r *typeReader) typ() *stype {
	var t *stype
	switch {
	case r.eat("["):
		t = &stype{k: '[', args: []*stype{r.typ()}}
		r.need("]")
	case r.eat("{"):
		if a := r.typ(); r.eat(":") {
			t = &stype{k: '{', args: []*stype{a, r.typ()}}
		} else {
			t = &stype{k: 'S', args: []*stype{a}}
		}
		r.need("}")
	case r.eat("("):
		t = &stype{k: '('}
		for {
			if t.args = append(t.args, r.typ()); r.bad || !r.eat(",") {
				break
			}
		}
		r.need(")")
	default:
		w := r.word()
		k, basic := map[string]byte{"int": 'i', "float": 'f', "big": 'g', "bool": 'b', "str": 's'}[w]
		if !basic {
			k = 'N'
		}
		r.bad = r.bad || w == ""
		t = &stype{k: k, name: w}
	}
	for r.eat("?") {
		t = &stype{k: '?', args: []*stype{t}}
	}
	return t
}

func (r *typeReader) fields(end string) (fs []sfield) {
	for !r.eat(end) {
		if r.bad || r.i >= len(r.s) {
			r.bad = true
			return
		}
		var f sfield
		save := r.i
		if w := r.word(); w != "" && r.eat(":") {
			f.name = w
		} else {
			r.i = save
		}
		f.t = r.typ()
		f.def = r.eat("=")
		fs = append(fs, f)
		if !r.eat(",") {
			r.need(end)
			return
		}
	}
	return
}

// readType parses the notation; what it does not know stays a type that is equal only to itself.
func readType(s string) *stype {
	r := &typeReader{s: s}
	if t := r.typ(); !r.bad && r.eat("") && r.i == len(r.s) {
		return t
	}
	return &stype{k: 'o', name: s}
}

func readDef(s string) *sdef {
	r, d := &typeReader{s: s}, &sdef{}
	switch {
	case s == "json":
		d.kind = 'j'
	case r.eat("struct{"):
		d.kind, d.fields = 's', r.fields("}")
	case r.eat("enum{"):
		d.kind = 'e'
		for !r.bad && !r.eat("}") {
			v := svariant{name: r.word()}
			if r.bad = v.name == ""; r.eat("(") {
				v.fields = r.fields(")")
			}
			if d.variants = append(d.variants, v); !r.eat(",") {
				r.need("}")
				break
			}
		}
	default:
		return nil
	}
	if r.bad || r.i != len(r.s) {
		return nil
	}
	return d
}

func (t *stype) String() string {
	switch t.k {
	case '[':
		return "[" + t.args[0].String() + "]"
	case 'S':
		return "{" + t.args[0].String() + "}"
	case '{':
		return "{" + t.args[0].String() + ": " + t.args[1].String() + "}"
	case '?':
		return t.args[0].String() + "?"
	case '(':
		var s []string
		for _, a := range t.args {
			s = append(s, a.String())
		}
		return "(" + strings.Join(s, ", ") + ")"
	}
	return t.name
}

// named reports whether a struct or enum occurs in the type.
func (t *stype) named() bool {
	return t.k == 'N' || slices.ContainsFunc(t.args, (*stype).named)
}

func fieldOf(fs []sfield, name string) *sfield {
	for i := range fs {
		if fs[i].name == name {
			return &fs[i]
		}
	}
	return nil
}

func isJSON(t *stype, e *typeEnv) bool {
	return t.k == 'N' && e.text[t.name] == "json"
}

// carries reports whether every value stored as type a reads as type b without a change of meaning:
// the same type or a wider one (int as float or big, T as T?, an enum with more variants, a struct with
// new fields that have defaults). seen holds the pairs of names that are being compared.
func carries(a, b *stype, ea, eb *typeEnv, seen map[string]bool) bool {
	if b.k == '?' {
		if a.k == '?' {
			a = a.args[0]
		}
		return carries(a, b.args[0], ea, eb, seen)
	}
	if a.k == 'i' && (b.k == 'f' || b.k == 'g') {
		return true
	}
	if a.k != b.k || len(a.args) != len(b.args) {
		return false
	}
	switch a.k {
	case 'o':
		return a.name == b.name
	case 'N':
		da, db := ea.def(a.name), eb.def(b.name)
		if da == nil || db == nil {
			return da == nil && db == nil && a.name == b.name
		}
		if key := a.name + " " + b.name; !seen[key] {
			seen[key] = true
			return carriesDef(da, db, ea, eb, seen)
		}
		return true
	case '{':
		return carries(a.args[0], b.args[0], ea, eb, seen) && carries(b.args[0], a.args[0], eb, ea, map[string]bool{}) && carries(a.args[1], b.args[1], ea, eb, seen)
	}
	for i := range a.args {
		if !carries(a.args[i], b.args[i], ea, eb, seen) {
			return false
		}
	}
	return true
}

func carriesDef(a, b *sdef, ea, eb *typeEnv, seen map[string]bool) bool {
	fields := func(fa, fb []sfield, extra bool) bool {
		for i, f := range fa {
			var g *sfield
			if f.name != "" {
				g = fieldOf(fb, f.name)
			} else if i < len(fb) && fb[i].name == "" {
				g = &fb[i]
			}
			if g == nil || !carries(f.t, g.t, ea, eb, seen) {
				return false
			}
		}
		for _, g := range fb {
			if g.name == "" && len(fa) != len(fb) || g.name != "" && fieldOf(fa, g.name) == nil && !(extra && g.def) {
				return false
			}
		}
		return true
	}
	if a.kind != b.kind {
		return false
	}
	switch a.kind {
	case 's':
		return fields(a.fields, b.fields, true)
	case 'e':
		for _, v := range a.variants {
			i := slices.IndexFunc(b.variants, func(w svariant) bool { return w.name == v.name })
			if i < 0 || !fields(v.fields, b.variants[i].fields, false) {
				return false
			}
		}
	}
	return true
}

// inexact finds a stored whole number that a float cannot hold exactly, where an int becomes a float.
// It returns the way to it inside the value (".n", "[1].n"), a zero byte and the number as it is
// written, or "".
func inexact(n *jsonNode, a, b *stype, ea, eb *typeEnv, depth int) string {
	if b.k == '?' {
		if a.k == '?' {
			a = a.args[0]
		}
		b = b.args[0]
	}
	if n.kind == 'n' || depth > 100 {
		return ""
	}
	each := func(p *jsonNode, ta, tb func(i int) *stype) string {
		for i, c := range p.list {
			if x, y := ta(i), tb(i); x != nil && y != nil {
				if bad := inexact(c, x, y, ea, eb, depth+1); bad != "" {
					if p.kind == '{' {
						return "." + p.keys[i] + bad
					}
					return "[" + strconv.Itoa(i) + "]" + bad
				}
			}
		}
		return ""
	}
	one := func(t *stype, k int) func(int) *stype {
		return func(int) *stype {
			if k < len(t.args) {
				return t.args[k]
			}
			return nil
		}
	}
	switch {
	case a.k == 'i' && b.k == 'f':
		if n.kind == 'i' && !exactFloat(n.text) {
			return "\x00" + n.text
		}
	case a.k != b.k:
	case a.k == '[' || a.k == 'S':
		return each(n, one(a, 0), one(b, 0))
	case a.k == '{':
		return each(n, one(a, 1), one(b, 1))
	case a.k == '(':
		return each(n, func(i int) *stype { return one(a, i)(0) }, func(i int) *stype { return one(b, i)(0) })
	case a.k == 'N':
		da, db := ea.def(a.name), eb.def(b.name)
		if da == nil || db == nil || da.kind != db.kind {
			return ""
		}
		fa, fb, c := da.fields, db.fields, n
		if da.kind == 'e' {
			name, inner := n.variant()
			i := slices.IndexFunc(da.variants, func(v svariant) bool { return v.name == name })
			j := slices.IndexFunc(db.variants, func(v svariant) bool { return v.name == name })
			if i < 0 || j < 0 || inner == nil {
				return ""
			}
			fa, fb, c = da.variants[i].fields, db.variants[j].fields, inner
		}
		typeOf := func(fs []sfield) func(int) *stype {
			return func(i int) *stype {
				if c.kind == '[' && i < len(fs) {
					return fs[i].t
				} else if c.kind == '{' && i < len(c.keys) {
					if f := fieldOf(fs, c.keys[i]); f != nil {
						return f.t
					}
				}
				return nil
			}
		}
		bad := each(c, typeOf(fa), typeOf(fb))
		if da.kind == 'e' && bad != "" {
			name, _ := n.variant()
			bad = "." + name + bad
		}
		return bad
	}
	return ""
}

// exactFloat reports whether a whole number, as it is written, is the same number as a float.
func exactFloat(text string) bool {
	v, err := strconv.ParseInt(text, 10, 64)
	if err != nil {
		return false
	}
	f := float64(v)
	return v <= 1<<53 && v >= -(1<<53) || f < 9.2e18 && f > -9.2e18 && int64(f) == v
}

// fits reports whether a stored value reads as a type. It is used for files of Zepto 0.1, which do
// not record their types.
func fits(n *jsonNode, t *stype, e *typeEnv, depth int) bool {
	all := func(t *stype) bool {
		for _, c := range n.list {
			if !fits(c, t, e, depth+1) {
				return false
			}
		}
		return true
	}
	fields := func(c *jsonNode, fs []sfield) bool {
		if len(fs) > 0 && fs[0].name == "" {
			if c.kind != '[' || len(c.list) != len(fs) {
				return false
			}
			for i, f := range fs {
				if !fits(c.list[i], f.t, e, depth+1) {
					return false
				}
			}
			return true
		}
		if c.kind != '{' {
			return false
		}
		for _, f := range fs {
			if v := c.field(f.name); v == nil && !f.def || v != nil && !fits(v, f.t, e, depth+1) {
				return false
			}
		}
		for _, k := range c.keys {
			if fieldOf(fs, k) == nil {
				return false // a stored value that the program has no place for
			}
		}
		return true
	}
	if depth > 1000 {
		return false
	}
	switch t.k {
	case 'i':
		if n.kind == 'i' {
			_, err := strconv.Atoi(n.text)
			return err == nil
		}
		f, err := strconv.ParseFloat(n.text, 64)
		return n.kind == 'f' && err == nil && f == float64(int64(f)) && f < 1<<53 && f > -(1<<53)
	case 'f':
		return n.kind == 'f' || n.kind == 'i' && exactFloat(n.text)
	case 'g':
		return n.kind == 'i'
	case 'b':
		return n.kind == 'b'
	case 's':
		return n.kind == '"'
	case '[', 'S':
		return n.kind == '[' && all(t.args[0])
	case '{':
		if n.kind != '{' {
			return false
		}
		for _, k := range n.keys {
			if _, err := strconv.Atoi(k); t.args[0].k == 'i' && err != nil {
				return false
			}
		}
		return all(t.args[1])
	case '(':
		if n.kind != '[' || len(n.list) != len(t.args) {
			return false
		}
		for i, a := range t.args {
			if !fits(n.list[i], a, e, depth+1) {
				return false
			}
		}
		return true
	case '?':
		return n.kind == 'n' || fits(n, t.args[0], e, depth)
	case 'N':
		d := e.def(t.name)
		switch {
		case d == nil || d.kind == 'j':
			return true
		case d.kind == 's':
			return fields(n, d.fields)
		}
		name, c := n.variant()
		i := slices.IndexFunc(d.variants, func(v svariant) bool { return v.name == name })
		return i >= 0 && (len(d.variants[i].fields) == 0 || c != nil && fields(c, d.variants[i].fields))
	}
	return true
}

// infer guesses the type of a stored value of a column that the program does not declare, or does
// not declare this way. u stands for "not seen yet".
func infer(n *jsonNode) *stype {
	list := func(k byte, key ...*stype) *stype {
		el := &stype{k: 'u'}
		for _, c := range n.list {
			el = unify(el, infer(c))
		}
		return &stype{k: k, args: append(key, el)}
	}
	switch n.kind {
	case 'n':
		return &stype{k: '?', args: []*stype{{k: 'u'}}}
	case 'b':
		return &stype{k: 'b', name: "bool"}
	case 'i':
		if _, err := strconv.Atoi(n.text); err != nil {
			return &stype{k: 'g', name: "big"}
		}
		return &stype{k: 'i', name: "int"}
	case 'f':
		return &stype{k: 'f', name: "float"}
	case '"':
		return &stype{k: 's', name: "str"}
	case '[':
		return list('[')
	}
	return list('{', &stype{k: 's', name: "str"})
}

func unify(a, b *stype) *stype {
	switch {
	case a.k == 'u':
		return b
	case b.k == 'u':
		return a
	case a.k == '?' || b.k == '?':
		if a.k == '?' {
			a = a.args[0]
		}
		if b.k == '?' {
			b = b.args[0]
		}
		return &stype{k: '?', args: []*stype{unify(a, b)}}
	case a.k == 'i' && (b.k == 'f' || b.k == 'g'):
		return b
	case b.k == 'i' && (a.k == 'f' || a.k == 'g'):
		return a
	case a.k != b.k:
		return &stype{k: 'N', name: "Json"}
	case a.k == '[':
		return &stype{k: '[', args: []*stype{unify(a.args[0], b.args[0])}}
	case a.k == '{':
		return &stype{k: '{', args: []*stype{a.args[0], unify(a.args[1], b.args[1])}}
	}
	return a
}

// known replaces what was never seen (the elements of empty lists, the value behind null) by Json.
func (t *stype) known() *stype {
	if t.k == 'u' {
		return &stype{k: 'N', name: "Json"}
	}
	for i, a := range t.args {
		t.args[i] = a.known()
	}
	return t
}

// emptyValue is the JSON of the empty value of a type: what a column holds until a migrate assigns it.
// An enum gets its first variant whose fields do not loop back to a type around it.
func emptyValue(t *stype, e *typeEnv, within []string) (string, bool) {
	fields := func(fs []sfield, w []string) (string, bool) {
		var s []string
		for _, f := range fs {
			if f.name != "" && f.def {
				continue
			}
			v, ok := emptyValue(f.t, e, w)
			if !ok {
				return "", false
			}
			if f.name == "" {
				s = append(s, v)
			} else {
				s = append(s, quoteJSON(f.name)+": "+v)
			}
		}
		if len(fs) > 0 && fs[0].name == "" {
			return "[" + strings.Join(s, ", ") + "]", true
		}
		return "{" + strings.Join(s, ", ") + "}", true
	}
	switch t.k {
	case 'i', 'f', 'g':
		return "0", true
	case 'b':
		return "false", true
	case 's':
		return `""`, true
	case '[', 'S':
		return "[]", true
	case '{':
		return "{}", true
	case '(':
		var s []string
		for _, a := range t.args {
			v, ok := emptyValue(a, e, within)
			if !ok {
				return "", false
			}
			s = append(s, v)
		}
		return "[" + strings.Join(s, ", ") + "]", true
	case 'N':
		d := e.def(t.name)
		if d == nil || d.kind == 'j' {
			return "null", true
		}
		if slices.Contains(within, t.name) {
			return "", false
		}
		w := append(within[:len(within):len(within)], t.name)
		if d.kind == 's' {
			return fields(d.fields, w)
		}
		for _, v := range d.variants {
			if len(v.fields) == 0 {
				return quoteJSON(v.name), true
			}
			if body, ok := fields(v.fields, w); ok {
				return "{" + quoteJSON(v.name) + ": " + body + "}", true
			}
		}
		return "", false
	}
	return "null", true
}

// --- the file: one line per transaction ---

// journalRec is one change in a line: a row, or an id that was deleted or is only marked as used.
type journalRec struct {
	table string
	id    int
	row   *jsonNode // nil if there is only an id
	off   int64     // where the JSON of the row stands in the file, and how long it is
	n     int
}

// journalLine reads one line: the header `["zepto-data", 2, {...}]` or `[[table, row or id], ...]`.
func journalLine(line string, off int64, where string) (recs []journalRec, hdr *jsonNode, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = errors.New(strings.Replace(strings.TrimPrefix(errorText(r), "JSON: line 1, "), "the text ends", "the line ends", 1))
		}
	}()
	p := &jsonParser{s: line}
	if p.peek() != '[' {
		p.fail("expected `[`")
	}
	p.i++
	if p.peek() == '"' {
		p.i = 0
		hdr = p.value(nil, where)
		if len(hdr.list) != 3 || hdr.list[0].text != "zepto-data" || hdr.list[1].kind != 'i' || hdr.list[2].kind != '{' {
			p.fail("expected [\"zepto-data\", version, {...}]")
		}
	} else if p.peek() == ']' {
		p.i++
	} else {
		for {
			if p.peek() != '[' {
				p.fail("expected `[`")
			}
			p.i++
			name := p.value(nil, where)
			if name.kind != '"' || p.peek() != ',' {
				p.fail("expected the name of a table and a row")
			}
			p.i++
			p.space()
			start := p.i
			v := p.value(nil, where)
			rec := journalRec{table: name.text, off: off + int64(start), n: p.i - start}
			if id := v.field("id"); v.kind == 'i' {
				rec.id = jsonToInt(v)
			} else if v.kind == '{' && id != nil && id.kind == 'i' {
				rec.id, rec.row = jsonToInt(id), v
			} else {
				p.fail("expected a row with an id, or an id")
			}
			if p.peek() != ']' {
				p.fail("expected `]`")
			}
			p.i++
			recs = append(recs, rec)
			if c := p.peek(); c == ']' {
				p.i++
				break
			} else if c != ',' {
				p.fail("expected `,` or `]`")
			}
			p.i++
		}
	}
	if p.space(); p.i < len(p.s) {
		p.fail("unexpected text after the end")
	}
	return
}

// readJournal calls fn for every complete line of the file after byte `from`, in order. A last line
// without its line end was never written completely and is ignored: whole is the length of what counts.
// A line that cannot be read is an error that names it. A file that does not exist is empty.
func readJournal(path string, from int64, fn func(line int, recs []journalRec)) (hdr *jsonNode, whole int64, err error) {
	return readJournalTo(path, from, 1<<62, fn)
}

// readJournalTo reads no further than the byte to.
func readJournalTo(path string, from, to int64, fn func(line int, recs []journalRec)) (hdr *jsonNode, whole int64, err error) {
	f, err := os.Open(path)
	if os.IsNotExist(err) {
		return nil, 0, nil
	}
	if err == nil {
		defer f.Close()
		_, err = f.Seek(from, 0)
	}
	if err != nil {
		return nil, 0, err
	}
	r := bufio.NewReaderSize(io.LimitReader(f, to-from), 1<<20)
	whole = from
	for line := 1; ; line++ {
		b, e := r.ReadBytes('\n')
		if e == io.EOF {
			return hdr, whole, nil
		} else if e != nil {
			return hdr, whole, e
		}
		if s := string(b[:len(b)-1]); strings.TrimSpace(s) != "" {
			recs, h, e := journalLine(s, whole, path+" line "+strconv.Itoa(line)+" ")
			switch {
			case e != nil:
				return hdr, whole, fmt.Errorf("line %d is damaged: %v", line, e)
			case h != nil && (line > 1 || from > 0):
				return hdr, whole, fmt.Errorf("line %d is damaged: a second header", line)
			case h != nil:
				hdr = h
			default:
				fn(line, recs)
			}
		}
		whole += int64(len(b))
	}
}

// perID keeps a number for every row id: in a slice while the ids are dense, as they are unless
// somebody edited the file.
type perID struct {
	dense  []int64
	sparse map[int]int64
}

func (p *perID) get(id int) int64 {
	if id >= 0 && id < len(p.dense) {
		return p.dense[id]
	}
	return p.sparse[id]
}

func (p *perID) set(id int, v int64) {
	switch {
	case id >= 0 && id < len(p.dense):
		p.dense[id] = v
	case id >= 0 && id <= 2*len(p.dense)+1<<16:
		d := make([]int64, max(2*len(p.dense), id+1))
		copy(d, p.dense)
		p.dense = d
		for k, sv := range p.sparse {
			if k >= 0 && k < len(p.dense) {
				p.dense[k] = sv
				delete(p.sparse, k)
			}
		}
		p.dense[id] = v
	default:
		if p.sparse == nil {
			p.sparse = map[int]int64{}
		}
		p.sparse[id] = v
	}
}

// each calls f for the ids with a positive number, in ascending order.
func (p *perID) each(f func(id int, v int64)) {
	ids := slices.Sorted(maps.Keys(p.sparse))
	i := 0
	for ; i < len(ids) && ids[i] < 0; i++ {
		if v := p.sparse[ids[i]]; v > 0 {
			f(ids[i], v)
		}
	}
	for id, v := range p.dense {
		if v > 0 {
			f(id, v)
		}
	}
	for ; i < len(ids); i++ {
		if v := p.sparse[ids[i]]; v > 0 {
			f(ids[i], v)
		}
	}
}

// --- the schema that a file was written with ---

type storedCol struct {
	name, typ string
	unique    bool
	have      int // rows that have a value (all of them, except in files of Zepto 0.1)
	// while a file of Zepto 0.1 is looked through
	guess   *stype
	misfits int
}

type storedTable struct {
	name   string
	cols   []*storedCol
	rows   int   // rows that are alive at the end of the file
	maxID  int   // the highest id that was ever used
	last   perID // per id: where its last row stands in the file, or -1 if it was deleted
	size   perID // per id: the length of that row, for tables whose stored rows a migrate reads
	sizes  bool
	listed bool // the header names it
}

func (t *storedTable) col(name string) *storedCol {
	for _, c := range t.cols {
		if c.name == name {
			return c
		}
	}
	return nil
}

type storedSchema struct {
	version  int // 0: a file of Zepto 0.1, which has no header
	epoch    string
	tables   []*storedTable
	types    typeEnv
	migrated []ranMigrate
	lines    int
	whole    int64
}

func (s *storedSchema) table(name string) *storedTable {
	for _, t := range s.tables {
		if t.name == name {
			return t
		}
	}
	return nil
}

// readHeader turns the header line into a schema.
func readHeader(h *jsonNode) (s *storedSchema, err error) {
	defer func() {
		if r := recover(); r != nil {
			s, err = nil, errors.New("line 1 is damaged: "+errorText(r))
		}
	}()
	s = &storedSchema{version: jsonToInt(h.list[1]), types: typeEnv{text: map[string]string{}}}
	if s.version != 2 {
		return s, nil
	}
	body := h.list[2]
	s.epoch = jsonToStr(body.field("file"))
	ts := body.field("tables")
	for i, t := range ts.list {
		st := &storedTable{name: ts.keys[i], listed: true}
		for _, c := range t.list {
			st.cols = append(st.cols, &storedCol{name: jsonToStr(c.list[0]), typ: jsonToStr(c.list[1]), unique: len(c.list) > 2})
		}
		s.tables = append(s.tables, st)
	}
	types := body.field("types")
	for i, t := range types.list {
		s.types.text[types.keys[i]] = jsonToStr(t)
	}
	for _, m := range body.field("migrated").list {
		if m.kind == '"' { // written before migrates had names
			s.migrated = append(s.migrated, ranMigrate{hash: m.text})
		} else {
			s.migrated = append(s.migrated, ranMigrate{jsonToStr(m.list[0]), jsonToStr(m.list[1])})
		}
	}
	return s, nil
}

// schemaText writes tables and types the way the header holds them. Two schemas are the same if this
// text is the same.
func schemaText(ts []*storedTable, types map[string]string) string {
	var b strings.Builder
	b.WriteString(`"tables": {`)
	for i, t := range ts {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(quoteJSON(t.name) + ": [")
		for j, c := range t.cols {
			if j > 0 {
				b.WriteString(", ")
			}
			b.WriteString("[" + quoteJSON(c.name) + ", " + quoteJSON(c.typ))
			if c.unique {
				b.WriteString(`, "unique"`)
			}
			b.WriteString("]")
		}
		b.WriteString("]")
	}
	b.WriteString(`}, "types": {`)
	for i, n := range slices.Sorted(maps.Keys(types)) {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(quoteJSON(n) + ": " + quoteJSON(types[n]))
	}
	b.WriteString("}")
	return b.String()
}

// declaredSchema is the schema of the program in the form of a stored one: the tables, and the named
// types that their columns reach.
func declaredSchema() (ts []*storedTable, types map[string]string) {
	env := &typeEnv{text: declared.types}
	types = map[string]string{}
	var reach func(t *stype)
	reach = func(t *stype) {
		for _, a := range t.args {
			reach(a)
		}
		if _, seen := types[t.name]; t.k != 'N' || seen || env.def(t.name) == nil {
			return
		}
		types[t.name] = declared.types[t.name]
		d := env.def(t.name)
		for _, f := range d.fields {
			reach(f.t)
		}
		for _, v := range d.variants {
			for _, f := range v.fields {
				reach(f.t)
			}
		}
	}
	for _, t := range declared.tables {
		st := &storedTable{name: t.name}
		for _, c := range t.cols {
			st.cols = append(st.cols, &storedCol{name: c.name, typ: c.typ, unique: c.unique})
			reach(readType(c.typ))
		}
		ts = append(ts, st)
	}
	return
}

// ranMigrate is a migrate that has run on a data folder: it never runs there again, whatever
// happens to its code. The hash only tells whether the code has changed since.
type ranMigrate struct{ name, hash string }

func hasRun(ran []ranMigrate, m *schemaMigrate) *ranMigrate {
	for i := range ran {
		if ran[i].name == m.name {
			return &ran[i]
		}
	}
	return nil
}

func headerLine(epoch string, migrated []ranMigrate) string {
	ts, types := declaredSchema()
	var ms []string
	for _, m := range migrated {
		ms = append(ms, "["+quoteJSON(m.name)+", "+quoteJSON(m.hash)+"]")
	}
	return `["zepto-data", 2, {"file": ` + quoteJSON(epoch) + ", " + schemaText(ts, types) + `, "migrated": [` + strings.Join(ms, ", ") + "]}]"
}

func newEpoch() string {
	b := make([]byte, 8)
	rand.Read(b)
	return fmt.Sprintf("%x", b)
}

var typeCache = map[string]*stype{}

func parseType(s string) *stype {
	t := typeCache[s]
	if t == nil {
		t = readType(s)
		typeCache[s] = t
	}
	return t
}

// declaredFor finds the table of the program that holds the rows stored under a name.
func declaredFor(stored string) *schemaTable {
	for _, d := range declared.tables {
		if d.name == stored {
			return d
		}
	}
	for _, d := range declared.tables {
		if d.was == stored {
			return d
		}
	}
	return nil
}

// declaredCol finds the column that holds the values stored under a name.
func declaredCol(d *schemaTable, stored string) *schemaCol {
	for i := range d.cols {
		if d.cols[i].name == stored {
			return &d.cols[i]
		}
	}
	for i := range d.cols {
		if d.cols[i].was == stored {
			return &d.cols[i]
		}
	}
	return nil
}

// holds finds the column of the program that gets the values stored under a name. In
// `old: int? was number, number: str = ""` it is `old`, until the stored table has a column `old` itself.
func (d *schemaTable) holds(st *storedTable, stored string) *schemaCol {
	for i := range d.cols {
		if c := &d.cols[i]; c.was == stored && st.col(c.name) == nil {
			return c
		}
	}
	return declaredCol(d, stored)
}

// journalHeader reads the first line of the file. A file without a header was written by Zepto 0.1.
func journalHeader(path string) (*storedSchema, error) {
	none := &storedSchema{types: typeEnv{text: map[string]string{}}}
	f, err := os.Open(path)
	if os.IsNotExist(err) {
		return none, nil
	} else if err != nil {
		return nil, err
	}
	defer f.Close()
	b, err := bufio.NewReaderSize(f, 1<<16).ReadBytes('\n')
	if err == io.EOF {
		return none, nil
	} else if err != nil {
		return nil, err
	}
	if _, h, _ := journalLine(string(b), 0, path+" line 1 "); h != nil {
		return readHeader(h)
	}
	return none, nil
}

// scanJournal learns which rows are alive at the end of the file and where they stand. For a file of
// Zepto 0.1 it then looks at these rows to find out what the columns are.
func scanJournal(path string, s *storedSchema, sizes map[string]bool) error {
	byName := map[string]*storedTable{}
	for _, t := range s.tables {
		byName[t.name] = t
	}
	var bad error
	_, whole, err := readJournal(path, 0, func(line int, recs []journalRec) {
		s.lines++
		for _, r := range recs {
			t := byName[r.table]
			if t == nil {
				if s.version == 2 && bad == nil {
					bad = fmt.Errorf("line %d is damaged: the header does not name the table `%s`", line, r.table)
				}
				t = &storedTable{name: r.table}
				byName[r.table] = t
				s.tables = append(s.tables, t)
			}
			prev := t.last.get(r.id)
			if r.row == nil {
				if prev > 0 {
					t.rows--
				}
				t.last.set(r.id, -1)
			} else {
				if prev <= 0 {
					t.rows++
				}
				t.last.set(r.id, r.off)
				if sizes[t.name] {
					t.size.set(r.id, int64(r.n))
				}
			}
			t.maxID = max(t.maxID, r.id)
		}
	})
	s.whole = whole
	if err == nil {
		err = bad
	}
	if err != nil || s.version != 0 {
		for _, t := range s.tables {
			for _, c := range t.cols {
				c.have = t.rows // a file with a header holds whole rows only
			}
		}
		return err
	}
	env := &typeEnv{text: declared.types}
	s.types.text = declared.types
	for _, t := range s.tables {
		t.cols = []*storedCol{{name: "id", typ: "int"}}
	}
	_, _, err = readJournal(path, 0, func(line int, recs []journalRec) {
		for _, r := range recs {
			t := byName[r.table]
			if r.row == nil || t.last.get(r.id) != r.off {
				continue
			}
			d := declaredFor(t.name)
			for i, k := range r.row.keys {
				v := r.row.list[i]
				if r.row.field(k) != v {
					continue // the same key twice: the last one counts
				}
				c := t.col(k)
				if c == nil {
					c = &storedCol{name: k, guess: &stype{k: 'u'}}
					t.cols = append(t.cols, c)
				}
				if c.have++; k == "id" {
					continue
				}
				c.guess = unify(c.guess, infer(v))
				if d != nil {
					if dc := declaredCol(d, k); dc != nil && !fits(v, parseType(dc.typ), env, 0) {
						c.misfits++
					}
				}
			}
		}
	})
	for _, t := range s.tables {
		d := declaredFor(t.name)
		for _, c := range t.cols[1:] {
			c.typ = c.guess.known().String()
			if d != nil {
				if dc := declaredCol(d, c.name); dc != nil && c.misfits == 0 {
					c.typ = dc.typ
				}
			}
		}
	}
	return err
}

// --- what happens to the stored rows ---

type colPlan struct {
	wider func(v *jsonNode) string // for a column that gets a wider type: the number in a value that would change
	to    *schemaCol
	from  string // the stored column whose values it takes, or ""
	empty bool   // it has no default: until a migrate assigns it, a row without a value holds an empty one
	json  string // JSON of that empty value, computed when rows are carried over
}

type tablePlan struct {
	from     *storedTable
	to       *schemaTable // nil: the rows are deleted
	cols     []colPlan
	changed  bool             // stored rows change or go
	migrates []*schemaMigrate // run for every stored row, in the order of the source
	diffs    []string         // how the stored table differs from the declared one, if it has rows
}

// convert makes the row of the program from a stored row. Values that carry over are not touched:
// reading them as the new type widens them.
func (tp *tablePlan) convert(row *jsonNode) *jsonNode {
	out := &jsonNode{kind: '{', at: row.at}
	for i := range tp.cols {
		c := &tp.cols[i]
		var v *jsonNode
		if c.from != "" {
			v = row.field(c.from)
		}
		if v == nil {
			if !c.empty {
				continue
			}
			if c.json == "" {
				s, ok := emptyValue(parseType(c.to.typ), &typeEnv{text: declared.types}, nil)
				if !ok {
					fail("a value of this type cannot be made")
				}
				c.json = s
			}
			v = (&jsonParser{s: c.json}).value(nil, "")
		}
		v.parent, v.at = out, "."+c.to.name
		out.keys, out.list = append(out.keys, c.to.name), append(out.list, v)
	}
	return out
}

type schemaPlan struct {
	tables   map[string]*tablePlan // by the name in the file
	problems []string              // what the author has to answer before the program may start
	notes    []string              // what the author should know about a start that went well
	keep     bool                  // the old file is kept
}

func count(n int, one, many string) string {
	if n == 1 {
		return "1 " + one
	}
	return strconv.Itoa(n) + " " + many
}

func storedRows(n int, table string) string {
	return count(n, "stored row", "stored rows") + " of `" + table + "`"
}

func have(n int) string {
	if n == 1 {
		return "has"
	}
	return "have"
}

// planSchema compares the schema of the file with the tables of the program. Every stored value is
// either carried into the new schema, or the author wrote a line that says it may go; where neither
// holds, a problem says which line to write.
func planSchema(path string, s *storedSchema, pending []*schemaMigrate) *schemaPlan {
	p := &schemaPlan{tables: map[string]*tablePlan{}}
	env := &typeEnv{text: declared.types}
	fit := func(stored string, to *stype) bool {
		return carries(parseType(stored), to, &s.types, env, map[string]bool{})
	}
	dropped := func(table, col string) bool {
		return slices.ContainsFunc(declared.drops, func(d schemaDrop) bool { return d.table == table && d.col == col })
	}
	problem := func(format string, a ...any) { p.problems = append(p.problems, path+": "+fmt.Sprintf(format, a...)) }
	claimed := map[*storedTable]*schemaTable{}
	fresh := []*schemaTable{} // tables of the program without stored rows
	for _, d := range declared.tables {
		a, b := s.table(d.name), s.table(d.was)
		switch {
		case a != nil && b != nil && a.rows > 0 && b.rows > 0:
			problem("there are %s and %s, so `table %s was %s` cannot move one onto the other (%s).\n"+
				"    if the rows of `%s` may be deleted, write `drop %s` in place of `was %s`\n",
				storedRows(a.rows, a.name), storedRows(b.rows, b.name), d.name, d.was, d.at, b.name, b.name, b.name)
			claimed[a], claimed[b] = d, d
		case b != nil && (a == nil || a.rows == 0) && d.was != "":
			claimed[b] = d
		case a != nil:
			claimed[a] = d
		}
		if (a == nil || a.rows == 0) && (b == nil || b.rows == 0 || d.was == "") {
			fresh = append(fresh, d)
		}
	}
	if len(p.problems) > 0 {
		return p
	}
	orphans := 0 // stored tables with rows that the program does not have
	for _, st := range s.tables {
		if claimed[st] == nil && st.rows > 0 && !dropped(st.name, "") {
			orphans++
		}
	}
	for _, st := range s.tables {
		d := claimed[st]
		tp := &tablePlan{from: st, to: d}
		p.tables[st.name] = tp
		if d == nil {
			tp.changed = st.rows > 0
			if st.rows > 0 && !dropped(st.name, "") {
				offer := "table NEW_NAME was " + st.name + " { ... }"
				if len(fresh) == 1 && fresh[0].was == "" && orphans == 1 {
					offer = fmt.Sprintf("table %s was %s { ... }       (%s)", fresh[0].name, st.name, fresh[0].at)
				}
				problem("there %s %s, a table that the program no longer has.\n"+
					"    if it was renamed, write:        %s\n    if the rows may be deleted:      drop %s\n",
					map[bool]string{true: "is", false: "are"}[st.rows == 1], storedRows(st.rows, st.name), offer, st.name)
			}
			continue
		}
		var ms []*schemaMigrate  // the migrates of the table that will run now
		var stale *schemaMigrate // one that has run
		for _, x := range declared.migrates {
			if x.worksOn(d.name) && slices.Contains(pending, x) {
				ms = append(ms, x)
			} else if x.worksOn(d.name) {
				stale = x
			}
		}
		sets := func(col string) bool {
			return slices.ContainsFunc(ms, func(m *schemaMigrate) bool { return m.assigns(d.name, col) })
		}
		reads := func(sc *storedCol) bool { // whether its type fits is checked below
			return slices.ContainsFunc(ms, func(m *schemaMigrate) bool {
				return slices.ContainsFunc(m.oldCols, func(f schemaCol) bool { return f.name == sc.name })
			})
		}
		hint := func() string {
			if stale != nil && len(ms) == 0 {
				return fmt.Sprintf("    the migrate %s (%s) has run on this data and will not run again: write a new one, with another name\n", quoteJSON(stale.name), stale.at)
			}
			return ""
		}
		var mlist []string
		for _, m := range ms {
			mlist = append(mlist, quoteJSON(m.name)+" ("+m.at+")")
		}
		// the columns of the program: where each gets its values from
		same := st.name == d.name && len(st.cols) == len(d.cols)
		diff := func(format string, a ...any) {
			if st.rows > 0 {
				tp.diffs = append(tp.diffs, fmt.Sprintf(format, a...))
			}
		}
		if st.name != d.name {
			diff("%s -> %s", st.name, d.name)
		}
		taken := map[*storedCol]bool{}
		unfilled := map[*schemaCol]bool{}
		for i := range d.cols {
			dc := &d.cols[i]
			cp := colPlan{to: dc}
			sc := st.col(dc.name)
			if sc != nil && d.holds(st, dc.name) != dc {
				sc = nil // a new column under the name of one that is renamed now
			}
			if sc == nil && dc.was != "" {
				sc = st.col(dc.was)
			}
			if sc != nil && fit(sc.typ, parseType(dc.typ)) {
				cp.from, taken[sc] = sc.name, true
				// The same name may stand for another struct or enum now, at any depth: wherever a type
				// has a name, the stored values are looked through for an int that becomes a float.
				if a, b := parseType(sc.typ), parseType(dc.typ); sc.typ != dc.typ || a.named() {
					cp.wider = func(v *jsonNode) string { return inexact(v, a, b, &s.types, env, 0) }
				}
				same = same && sc.name == dc.name && sc.typ == dc.typ
				if sc.name != dc.name {
					diff("%s -> %s", sc.name, dc.name)
				} else if sc.typ != dc.typ {
					diff("%s: %s -> %s", dc.name, sc.typ, dc.typ)
				} else if sc.unique != dc.unique {
					diff("%s: unique", dc.name)
				}
				if sc.unique && !dc.unique && st.rows > 0 {
					p.notes = append(p.notes, fmt.Sprintf("%s: `%s.%s` is no longer `unique` (%s)\n", path, d.name, dc.name, dc.at))
					same = false
				}
				if sc.have < st.rows && !dc.def && dc.name != "id" { // a file of Zepto 0.1: some rows lack it
					cp.empty = true
					if !sets(dc.name) {
						problem("%d of %s have no value for the column `%s` (%s).\n    give it a default:               %s\n"+
							"    or compute it for every row:     migrate \"fill %s\" (row: %s) { row.%s = ... }\n%s",
							st.rows-sc.have, storedRows(st.rows, st.name), dc.name, dc.at, withDefault(dc), dc.name, d.name, dc.name, hint())
					}
				}
			} else {
				same = false
				diff("new %s", dc.name)
				if !dc.def {
					cp.empty = true
					unfilled[dc] = true
				}
			}
			tp.cols = append(tp.cols, cp)
		}
		tp.changed = st.rows > 0 && (!same || len(ms) > 0)
		if st.rows > 0 {
			tp.migrates = ms
		}
		if st.rows == 0 {
			continue // a table without stored rows may change freely
		}
		// the stored columns: every value is carried, or the author let it go
		offered := map[*schemaCol]bool{}
		for _, sc := range st.cols {
			if taken[sc] {
				continue
			}
			dc := d.holds(st, sc.name)
			if dc == nil {
				diff("no %s", sc.name)
			}
			switch {
			case dc == nil && (dropped(d.name, sc.name) || reads(sc)):
			case dc == nil:
				var new []*schemaCol
				for i := range d.cols {
					if c := &d.cols[i]; c.was == "" && st.col(c.name) == nil && fit(sc.typ, parseType(c.typ)) {
						new = append(new, c)
					}
				}
				// a renamed column has the type it had; anything else that still needs the values is a migrate
				offer := fmt.Sprintf("    if the values are needed, write:\n        struct Old%s { %s: %s }\n        migrate \"move %s\" (row: %s, old: Old%s) { ... old.%s ... }\n",
					d.name, sc.name, sc.typ, sc.name, d.name, d.name, sc.name)
				if len(new) == 1 {
					offered[new[0]] = true
					unique := ""
					if sc.unique { // the line to write keeps what the column was
						unique = " unique"
					}
					offer = fmt.Sprintf("    if it was renamed, write:        %s: %s%s was %s       (%s, in table %s)\n", new[0].name, new[0].typ, unique, sc.name, new[0].at, d.name)
				} else if len(new) > 1 {
					offer = fmt.Sprintf("    if it was renamed, write `was %s` after the type of the column that it is now\n", sc.name) + offer
				}
				problem("%s %s a column `%s` that the program no longer has.\n%s"+
					"    if the values may be deleted:    drop %s.%s\n%s", storedRows(sc.have, st.name), have(sc.have), sc.name, offer, d.name, sc.name, hint())
			case reads(sc):
			case dc.name != sc.name && st.col(dc.name) != nil: // `was` points at a column whose place is taken
				problem("%s %s both `%s` and `%s`, so `%s: %s was %s` cannot move one onto the other (%s).\n"+
					"    if the values of `%s` are needed, write:\n        struct Old%s { %s: %s }\n        migrate \"move %s\" (row: %s, old: Old%s) { ... old.%s ... }\n"+
					"    if they may be deleted:          drop %s.%s       (in place of `was %s`)\n%s",
					storedRows(sc.have, st.name), have(sc.have), dc.name, sc.name, dc.name, dc.typ, sc.name, dc.at,
					sc.name, d.name, sc.name, sc.typ, sc.name, d.name, d.name, sc.name, d.name, sc.name, sc.name, hint())
			default:
				offered[dc] = true
				msg := fmt.Sprintf("%s %s `%s` as %s, but the program declares it as %s (%s).\n    to convert the values, write:\n"+
					"        struct Old%s { %s: %s }\n        migrate \"convert %s\" (row: %s, old: Old%s) { row.%s = ... }\n",
					storedRows(sc.have, st.name), have(sc.have), sc.name, spell(sc.typ, &s.types), spell(dc.typ, env), dc.at, d.name, sc.name, sc.typ, sc.name, d.name, d.name, dc.name)
				if len(ms) > 0 {
					msg += fmt.Sprintf("    no migrate that runs now reads `%s` from the stored row (assigning `row.%s` does not say where the stored values go): %s\n", sc.name, dc.name, strings.Join(mlist, ", "))
				}
				problem("%s%s", msg, hint())
			}
		}
		for i := range d.cols {
			dc := &d.cols[i]
			if !unfilled[dc] || offered[dc] || sets(dc.name) {
				continue
			}
			if dc.was != "" {
				if sc := st.col(dc.was); sc != nil && !reads(sc) {
					continue // said above: the stored column it was has another type, or its place is taken
				}
			}
			msg := fmt.Sprintf("%s %s no value for the new column `%s` (%s).\n    give it a default:               %s\n"+
				"    or compute it for every row:     migrate \"fill %s\" (row: %s) { row.%s = ... }\n",
				storedRows(st.rows, st.name), have(st.rows), dc.name, dc.at, withDefault(dc), dc.name, d.name, dc.name)
			if len(ms) > 0 {
				msg += fmt.Sprintf("    no migrate that runs now assigns the whole column (`row.%s = ...`): %s\n", dc.name, strings.Join(mlist, ", "))
			}
			problem("%s%s", msg, hint())
		}
		// The struct that a migrate reads stored rows as: every field is a column that is stored now.
		// A field that is not would silently read as its default, and the code would store that.
		var cols []string
		for _, sc := range st.cols {
			cols = append(cols, sc.name+": "+sc.typ)
		}
		for _, m := range ms {
			for _, f := range m.oldCols {
				sc := st.col(f.name)
				if sc == nil {
					problem("the migrate %s (%s) reads the stored rows of `%s` as `%s`, but `%s.%s` is not a stored column of `%s`.\n"+
						"    stored columns: %s\n    remove `%s` from `%s`: a migrate reads what is stored now\n",
						quoteJSON(m.name), m.at, st.name, m.old, m.old, f.name, st.name, strings.Join(cols, ", "), f.name, m.old)
				} else if !isJSON(parseType(f.typ), env) && !fit(sc.typ, parseType(f.typ)) {
					problem("the migrate %s (%s) reads the stored rows of `%s` as `%s`, but `%s` is stored as %s, not as %s.\n"+
						"    stored columns: %s\n    give `%s.%s` the stored type\n",
						quoteJSON(m.name), m.at, st.name, m.old, f.name, sc.typ, f.typ, strings.Join(cols, ", "), m.old, f.name)
				}
			}
		}
	}
	for _, tp := range p.tables {
		p.keep = p.keep || tp.changed || s.version == 0 && tp.from.rows > 0
	}
	return p
}

// spell writes a type for a message; a struct or an enum with what it stands for, because two of them
// can differ under the same name.
func spell(typ string, e *typeEnv) string {
	if def, ok := e.text[strings.TrimRight(typ, "?")]; ok {
		return typ + " = " + def
	}
	return typ
}

// withDefault is the declaration of a column with a default added, as a suggestion.
func withDefault(c *schemaCol) string {
	v, ok := map[byte]string{'i': "0", 'f': "0.0", 'g': "0", 'b': "false", 's': `""`, '[': "[]", 'S': "{}", '{': "{}"}[parseType(c.typ).k]
	if !ok {
		return c.name + ": " + c.typ + "?       (or a default of your choice)"
	}
	return c.name + ": " + c.typ + " = " + v
}

// --- opening the data ---

// firstLine is the place where a migrate failed: the rest of the trace is the runtime calling it.
func firstLine(trace string) string {
	if i := strings.IndexByte(trace, '\n'); i >= 0 {
		return trace[:i+1]
	}
	return trace
}

// testKill lets the tests kill the program at a named point of a change of tables.
func testKill(point string) {
	if testHooks && os.Getenv("ZEPTO_TEST_KILL") == point {
		syscall.Kill(os.Getpid(), syscall.SIGKILL)
		select {}
	}
}

// refuse ends the program before it has changed anything.
func refuse(text string) {
	flushOut()
	fmt.Fprint(os.Stderr, text+"The program did not start and the data was not changed.\n")
	os.Exit(1)
}

func refuseDamaged(path, dir string, err any) {
	refuse(fmt.Sprintf("%s: %v\n    `zepto repair %s` writes a copy without the lines that cannot be read and says what it left out.\n", path, err, dir))
}

// lockData makes this program the only one that works on the data folder: a second one would not see
// the changes of the first and would write over them. The lock is on the folder itself and ends with the
// program, however it ends. `zepto backup` does not need it.
func lockData(dir string) {
	d, err := os.Open(dir)
	check(err)
	if err := syscall.Flock(int(d.Fd()), syscall.LOCK_EX|syscall.LOCK_NB); err != nil {
		refuse(fmt.Sprintf("%s: another program is running on this data folder.\n    stop it first, or give this one a folder of its own\n", dir))
	}
	dataLock = d // stays open
}

var dataLock *os.File

// migrating says that a migrate runs: `unique` is then checked when it has gone through its table.
var migrating bool

// journalEpoch names the file that is open: it changes whenever the file is written anew.
// journalMigrated are the migrates that have run on it.
var (
	journalEpoch    string
	journalMigrated []ranMigrate
)

// uniqueOrRefuse stops a start on data in which two rows share a value of a unique column.
func uniqueOrRefuse(path string) {
	for _, d := range declared.tables {
		for _, t := range tables {
			if t.tableName() != d.name {
				continue
			}
			if cs := t.collisions(); len(cs) > 0 {
				c, also := cs[0], ""
				for _, o := range cs[1:] {
					also += fmt.Sprintf("    and rows %d and %d: `%s` (%s)\n", o.a, o.b, o.col, o.value)
				}
				refuse(fmt.Sprintf("%s: rows %d and %d of `%s` have the same `%s` (%s), and "+c.rule()+" (%s).\n%s"+
					"    change or delete one of them, for example:    migrate \"one %s\" (row: %s) { if row.id == %d { row.delete() } }\n",
					path, c.a, c.b, d.name, c.col, c.value, d.at, also, c.col, d.name, c.b))
			}
			if id, why, fix := t.broken(); why != "" {
				refuse(fmt.Sprintf("%s: row %d of `%s` breaks a rule of the table (%s): %s.\n"+
					"    change the rule, or the rows, for example:    %s\n", path, id, d.name, d.at, why, fix))
			}
		}
	}
}

// openJournal reads the data file into the tables. If the file was written with other tables than the
// program has now, the stored rows are converted first: all of them or, if the author has to answer
// something, none. Returns the path and the length of the file that counts.
func openJournal(dir string) (path string, end int64) {
	path = filepath.Join(dir, "tables.jsonl")
	lockData(dir)
	defer func() {
		if r := recover(); r != nil {
			if e, ok := r.(zeptoError); ok && strings.HasPrefix(string(e), "JSON: ") { // a row that is not what its table holds
				refuse(fmt.Sprintf("%s: %s\n    the line can be read, but not as a row of its table: correct it or remove it by hand.\n", path, strings.TrimPrefix(string(e), "JSON: "+path+" ")))
			}
			panic(r)
		}
	}()
	os.Remove(path + ".new") // left by a start that was killed while it wrote the file anew
	os.Remove(path + ".keep")
	engine := map[string]anyTable{}
	for _, t := range tables {
		engine[t.tableName()] = t
	}
	s, err := journalHeader(path)
	if err != nil {
		refuseDamaged(path, dir, err)
	}
	if s.version > 2 {
		refuse(fmt.Sprintf("%s: the file was written by a newer Zepto (data format %d); this program reads format 2.\n", path, s.version))
	}
	var pending, edited []*schemaMigrate
	named := true // every migrate that has run is recorded with its name
	for _, m := range declared.migrates {
		if ran := hasRun(s.migrated, m); ran == nil {
			pending = append(pending, m)
		} else if ran.hash != m.hash {
			edited = append(edited, m)
		}
	}
	// A migrate that has run does not run again, also when its code has changed since. That is only
	// said, as long as the tables it works on stay as they are: see below for when they change.
	warn := func() {
		for _, m := range edited {
			fmt.Fprintf(os.Stderr, "%s: the migrate %s (%s) has changed since it ran on this data and will not run again; give it a new name to run it\n", path, quoteJSON(m.name), m.at)
		}
	}
	// A preliminary build recorded the migrates that ran without their names. Which of the migrates in the
	// source these were cannot be told, and running one a second time could destroy data.
	if n := len(s.migrated); n > 0 && s.migrated[0].name == "" {
		if len(pending) > 0 {
			refuse(fmt.Sprintf("%s: this data was written by a preliminary build that did not record the names of the %s that ran on it.\n"+
				"    remove from the source, for good, every migrate that has already run on this data (it cannot come back for this folder),\n"+
				"    start the program once, and add new ones after that\n", path, count(n, "migrate", "migrates")))
		}
		s.migrated, named = nil, false
	}
	journalEpoch = s.epoch
	if ts, types := declaredSchema(); s.version == 2 && named && len(pending) == 0 && schemaText(s.tables, s.types.text) == schemaText(ts, types) {
		lines := 0
		_, whole, err := readJournal(path, 0, func(line int, recs []journalRec) {
			lines++
			for _, r := range recs {
				if t := engine[r.table]; t == nil {
					fail("JSON: " + path + " line " + strconv.Itoa(line) + " is damaged: the header does not name the table `" + r.table + "`")
				} else if r.row == nil {
					t.drop(r.id)
				} else {
					t.load(r.row)
				}
			}
		})
		if err != nil {
			refuseDamaged(path, dir, err)
		}
		uniqueOrRefuse(path)
		warn()
		journal.lines, journalMigrated = lines, s.migrated
		if lines > 2*rowsInTables()+1000 { // mostly history: write the file anew
			whole = rewriteJournal(path, s.migrated, false)
		}
		return path, whole
	}
	sizes := map[string]bool{}
	for _, m := range pending {
		if d := declaredFor(m.table); m.old != "" && d != nil {
			sizes[d.name], sizes[d.was] = true, true
		}
	}
	if err := scanJournal(path, s, sizes); err != nil {
		refuseDamaged(path, dir, err)
	}
	plan := planSchema(path, s, pending)
	// The code of a migrate that has run was changed, and a table it works on changes in this start: the
	// new code may be what this change needs (a conversion merged into an old migrate), and it will not run.
	for _, m := range edited {
		for _, tp := range plan.tables {
			if tp.to != nil && len(tp.diffs) > 0 && (m.worksOn(tp.to.name) || slices.Contains(m.names, tp.to.name)) && m.meantFor(tp, s, pending) {
				plan.problems = append(plan.problems, fmt.Sprintf("%s: the migrate %s (%s) has already run on this data, but its code has changed, and table `%s` is changing now (%s).\n"+
					"    if the new code must run for this change:    give the migrate a new name\n"+
					"    if it was only edited to keep it compiling:  undo the edit, or delete it (it has run on this data)\n",
					path, quoteJSON(m.name), m.at, tp.to.name, strings.Join(tp.diffs, ", ")))
			}
		}
	}
	if len(plan.problems) > 0 {
		refuse(strings.Join(plan.problems, ""))
	}
	warn()
	testKill("planned")
	_, _, err = readJournal(path, 0, func(line int, recs []journalRec) {
		for _, r := range recs {
			if tp := plan.tables[r.table]; r.row != nil && tp.to != nil && tp.from.last.get(r.id) == r.off {
				for _, c := range tp.cols {
					if v := r.row.field(c.from); c.wider != nil && v != nil {
						if bad := c.wider(v); bad != "" {
							where, number, _ := strings.Cut(bad, "\x00")
							refuse(fmt.Sprintf("%s: row %d of `%s` holds %s in `%s`, which a float cannot hold exactly; `%s%s` changes from int to float (%s).\n"+
								"    keep the type, or convert the values in a migrate that reads the stored column\n", path, r.id, r.table, number, c.from, c.to.name, where, c.to.at))
						}
					}
				}
				engine[tp.to.name].load(tp.convert(r.row))
			}
		}
	})
	if err != nil {
		refuseDamaged(path, dir, err)
	}
	for _, tp := range plan.tables {
		if tp.to != nil {
			engine[tp.to.name].setLast(tp.from.maxID)
		}
	}
	runMigrates(path, plan, pending, engine)
	uniqueOrRefuse(path)
	migrated := s.migrated
	for _, m := range pending {
		migrated = append(migrated, ranMigrate{m.name, m.hash})
	}
	end = rewriteJournal(path, migrated, plan.keep)
	fmt.Fprint(os.Stderr, strings.Join(plan.notes, ""))
	return path, end
}

// meantFor reports whether the new code of a migrate that has run may be what the change of a table needs now.
// It is not if it leaves the columns that change alone, or if a new migrate sees to them: then it was only
// edited to keep it compiling.
func (m *schemaMigrate) meantFor(tp *tablePlan, s *storedSchema, pending []*schemaMigrate) bool {
	t := tp.to.name
	if slices.Contains(m.changes, t+".*") {
		return true
	}
	for _, c := range tp.to.cols {
		if slices.Contains(m.changes, t+"."+c.name) && !tp.stays(c) &&
			!slices.ContainsFunc(pending, func(p *schemaMigrate) bool { return slices.Contains(p.changes, t+"."+c.name) }) {
			return true
		}
	}
	for _, d := range declared.tables { // rows for a table that is new in this start
		if slices.Contains(m.changes, "+"+d.name) && s.table(d.name) == nil && (d.was == "" || s.table(d.was) == nil) &&
			!slices.ContainsFunc(pending, func(p *schemaMigrate) bool { return slices.Contains(p.changes, "+"+d.name) }) {
			return true
		}
	}
	return false
}

// stays reports whether a column of the program is stored under the same name with the same type.
func (tp *tablePlan) stays(c schemaCol) bool {
	sc := tp.from.col(c.name)
	if sc != nil && tp.to.holds(tp.from, c.name).name != c.name {
		return false
	}
	plain := strings.NewReplacer("int", "", "float", "", "str", "", "bool", "", "big", "", "[", "", "]", "", "{", "", "}", "", ":", "", "?", "", " ", "").Replace(c.typ)
	return sc != nil && sc.typ == c.typ && plain == "" // a struct or an enum may have changed inside
}

// runMigrates runs every migrate that this data has not seen, for the rows that were stored: first all
// tables were carried over, now the code of the author changes them, in the order of the source.
func runMigrates(path string, plan *schemaPlan, pending []*schemaMigrate, engine map[string]anyTable) {
	migrating = true
	defer func() { migrating = false }()
	var f *os.File
	stored := 0
	for _, tp := range plan.tables {
		stored += tp.from.rows
	}
	for _, m := range pending {
		if m.once() && stored > 0 { // on a new folder there is nothing to change
			fmt.Fprintf(os.Stderr, "%s: the migrate %s (%s) is new for this data and runs now\n", path, quoteJSON(m.name), m.at)
			func() {
				defer func() {
					if r := recover(); r != nil {
						refuse(fmt.Sprintf("%s: the migrate %s (%s) failed: %s\n%s", path, quoteJSON(m.name), m.at, errorText(r), firstLine(zeptoTrace())))
					}
				}()
				m.run(nil, nil)
			}()
			clearTx()
			testKill("migrating")
			for _, t := range tables {
				if cs := t.collisions(); len(cs) > 0 {
					refuse(fmt.Sprintf("%s: the migrate %s (%s) leaves rows %d and %d of `%s` with the same `%s` (%s), and %s.\n", path, quoteJSON(m.name), m.at, cs[0].a, cs[0].b, t.tableName(), cs[0].col, cs[0].value, cs[0].rule()))
				}
			}
		}
		for _, tp := range plan.tables {
			if m.once() || !slices.Contains(tp.migrates, m) {
				continue
			}
			if m.old != "" && f == nil {
				var err error
				f, err = os.Open(path)
				check(err)
				defer f.Close()
			}
			t := engine[m.table]
			fmt.Fprintf(os.Stderr, "%s: the migrate %s (%s) is new for this data and runs now, for the %s\n", path, quoteJSON(m.name), m.at, storedRows(tp.from.rows, tp.from.name))
			tp.from.last.each(func(id int, off int64) {
				row := t.row(id)
				if row == nil {
					return // deleted by a migrate that ran before
				}
				defer func() {
					if r := recover(); r != nil {
						refuse(fmt.Sprintf("%s: the migrate %s (%s) failed for row %d of `%s`: %s\n%s", path, quoteJSON(m.name), m.at, id, m.table, errorText(r), firstLine(zeptoTrace())))
					}
				}()
				var old *jsonNode
				if m.old != "" {
					b := make([]byte, tp.from.size.get(id))
					_, err := f.ReadAt(b, off)
					check(err)
					old = (&jsonParser{s: string(b)}).value(nil, "the stored row")
				}
				m.run(row, old)
				clearTx()
				testKill("migrating")
			})
			// `unique` holds for the rows as the migrate leaves them, not after every assignment
			if cs := t.collisions(); len(cs) > 0 {
				refuse(fmt.Sprintf("%s: the migrate %s (%s) leaves rows %d and %d of `%s` with the same `%s` (%s), and %s.\n", path, quoteJSON(m.name), m.at, cs[0].a, cs[0].b, m.table, cs[0].col, cs[0].value, cs[0].rule()))
			}
		}
	}
}

// rewriteJournal writes the file anew from the tables: a complete new file that takes the place of
// the old one in one step. With keep the old file stays, as tables.jsonl.before-<unix time>.
func rewriteJournal(path string, migrated []ranMigrate, keep bool) int64 {
	tmp, err := os.OpenFile(path+".new", os.O_CREATE|os.O_TRUNC|os.O_WRONLY, 0o600)
	check(err)
	w := bufio.NewWriterSize(tmp, 1<<20)
	n := int64(0)
	line := func(l string) {
		w.WriteString(l)
		w.WriteByte('\n')
		n += int64(len(l)) + 1
	}
	journalEpoch = newEpoch()
	line(headerLine(journalEpoch, migrated))
	for i, t := range tables {
		line("[[" + quoteJSON(t.tableName()) + ", " + strconv.Itoa(t.lastID()) + "]]")
		t.writeAll(line)
		if i == 0 {
			w.Flush()
			testKill("half-written")
		}
	}
	check(w.Flush())
	check(tmp.Sync())
	check(tmp.Close())
	journal.lines, journalMigrated = 1+len(tables)+rowsInTables(), migrated
	testKill("written")
	if _, err := os.Stat(path); keep && err == nil {
		old := keepOld(path)
		fmt.Fprintf(os.Stderr, "%s: the stored rows were changed to fit the program; the file as it was is kept as %s\n", path, filepath.Base(old))
	}
	testKill("kept")
	check(os.Rename(path+".new", path))
	testKill("renamed")
	if d, err := os.Open(filepath.Dir(path)); err == nil { // make the new name last
		d.Sync()
		d.Close()
	}
	return n
}

// keepOld copies the file, so that it stays when a new file takes its place. It is a copy and not a
// second name of the same file: nothing must be able to append to what is kept.
func keepOld(path string) string {
	now, err := os.Stat(path)
	check(err)
	olds, _ := filepath.Glob(path + ".before-*")
	for _, o := range olds {
		if st, err := os.Stat(o); err == nil && st.Size() == now.Size() && sameContent(path, o) {
			return o // a start that was killed got this far
		}
	}
	name := path + ".before-" + strconv.FormatInt(time.Now().Unix(), 10)
	for i := 2; ; i++ {
		if _, err := os.Lstat(name); err != nil {
			break
		}
		name = path + ".before-" + strconv.FormatInt(time.Now().Unix(), 10) + "-" + strconv.Itoa(i)
	}
	in, err := os.Open(path)
	check(err)
	defer in.Close()
	// under its name there is only ever a complete copy, also if the program is killed here
	out, err := os.OpenFile(path+".keep", os.O_CREATE|os.O_TRUNC|os.O_WRONLY, 0o600)
	check(err)
	_, err = io.Copy(out, in)
	check(err)
	check(out.Sync())
	check(out.Close())
	check(os.Rename(path+".keep", name))
	return name
}

func sameContent(a, b string) bool {
	fa, err := os.Open(a)
	if err != nil {
		return false
	}
	defer fa.Close()
	fb, err := os.Open(b)
	if err != nil {
		return false
	}
	defer fb.Close()
	ra, rb := bufio.NewReaderSize(fa, 1<<16), bufio.NewReaderSize(fb, 1<<16)
	for {
		x, ea := ra.ReadByte()
		y, eb := rb.ReadByte()
		if ea != nil || eb != nil {
			return ea == io.EOF && eb == io.EOF
		}
		if x != y {
			return false
		}
	}
}

func rowsInTables() (n int) {
	for _, t := range tables {
		n += t.size()
	}
	return
}

// --- appending to the file, and knowing when a change is on the disk ---

// A route appends its changes while it still runs alone. Its answer is sent after an fsync that covers
// them: one goroutine syncs, and all requests that finished while it was busy share the next fsync.
var journal struct {
	f    *os.File
	path string
	sync.Mutex
	wake     *sync.Cond
	size     int64      // the length of the file: whole lines only
	lines    int        // the lines of the file, to see when it is mostly history
	seq      int64      // lines appended since the program started
	done     int64      // how many of them an fsync covers
	doneSize int64      // the length of the file at that fsync
	gen      int        // counts the files that took the place of this one
	lost     [][2]int64 // lines after [0] up to [1] were lost by an fsync that failed
	broken   bool       // an fsync failed, and no write has reached the disk since
	syncs    int        // how often the file was synced, and how long that took in all
	syncTime time.Duration
}

var (
	journalSeq  atomic.Int64 // journal.seq, for routes that only read
	journalDone atomic.Int64 // journal.done
	journalLost atomic.Int64 // the last line that a failed fsync lost
	errBroken   = errors.New("the disk does not hold data")
	// compactOnTheFly lets the file be written anew while the program runs, once it is mostly history.
	compactOnTheFly = true
)

// startJournal opens the file for appending. size is its length without a half-written last line.
func startJournal(path string, size int64) {
	f, err := os.OpenFile(path, os.O_CREATE|os.O_RDWR, 0o600)
	check(err)
	check(f.Truncate(size)) // a half-written last line never happened
	_, err = f.Seek(size, 0)
	check(err)
	j := &journal
	j.f, j.path, j.size, j.doneSize = f, path, size, size
	if j.wake == nil {
		j.wake = sync.NewCond(&j.Mutex)
		go journalSyncer()
	}
}

// stopJournal ends the work on the file when the service stops; every answer has been sent by then.
func stopJournal() {
	j := &journal
	j.Lock()
	f := j.f
	j.f = nil
	j.gen++
	syncs, spent, lines := j.syncs, j.syncTime, j.seq
	j.Unlock()
	if f != nil {
		f.Sync()
		f.Close()
	}
	if os.Getenv("ZEPTO_TEST_STATS") != "" && syncs > 0 { // for tests/web/load.go
		fmt.Fprintf(os.Stderr, "data file: %d lines in %d fsyncs (%.1f lines per fsync), %v per fsync\n", lines, syncs, float64(lines)/float64(syncs), (spent / time.Duration(syncs)).Round(time.Microsecond))
	}
}

// syncFile makes the file last. The tests can make it fail: while the file named by ZEPTO_TEST_FSYNC exists.
func syncFile(f *os.File) error {
	if p := os.Getenv("ZEPTO_TEST_FSYNC"); testHooks && p != "" {
		if _, err := os.Stat(p); err == nil {
			return errors.New("fsync failed (test)")
		}
	}
	return f.Sync()
}

// cutJournal brings the file back to a length, so that no half-written line stays: the next line
// would be glued to it.
func cutJournal(size int64) bool {
	j := &journal
	if testHooks && os.Getenv("ZEPTO_TEST_CUT") != "" || j.f.Truncate(size) != nil {
		j.broken = true
	} else if _, err := j.f.Seek(size, 0); err != nil {
		j.broken = true
	} else {
		return true
	}
	return false
}

// journalAppend writes one transaction as a line, while the caller runs alone. It returns the number
// to wait for with journalWait, and where the line stands. If the write is refused, nothing of it
// stays in the file, and the caller must undo the transaction.
func journalAppend(line []byte) (seq int64, off int64, err error) {
	j := &journal
	j.Lock()
	defer j.Unlock()
	was := j.broken
	if was && !cutJournal(j.size) {
		return 0, 0, errBroken
	}
	n, err := j.f.Write(append(line, '\n'))
	if err == nil && was { // prove that the disk holds data again before anything is promised
		err = syncFile(j.f)
	}
	if err != nil {
		if cutJournal(j.size); was {
			err = errBroken
		}
		return 0, 0, err
	}
	off = j.size
	j.size += int64(n)
	j.lines++
	j.seq++
	journalSeq.Store(j.seq)
	if was {
		j.broken, j.done, j.doneSize = false, j.seq, j.size
		journalDone.Store(j.done)
	}
	j.wake.Broadcast()
	return j.seq, off, nil
}

// journalWait returns when line seq and all before it are on the disk; false if they were lost.
func journalWait(seq int64) bool {
	if seq <= journalDone.Load() && seq > journalLost.Load() {
		return true // the usual case for requests that only read
	}
	j := &journal
	if j.wake == nil {
		return true
	}
	j.Lock()
	defer j.Unlock()
	for j.done < seq {
		j.wake.Wait()
	}
	for _, l := range j.lost {
		if seq > l[0] && seq <= l[1] {
			return false
		}
	}
	return true
}

func journalSyncer() {
	j := &journal
	for {
		j.Lock()
		for j.seq == j.done || j.f == nil {
			j.wake.Wait()
		}
		f, target, size, gen := j.f, j.seq, j.size, j.gen
		j.Unlock()
		start := time.Now()
		err := syncFile(f)
		j.Lock()
		j.syncs++
		j.syncTime += time.Since(start)
		if gen != j.gen { // another file took the place, and it holds everything
			j.Unlock()
			continue
		}
		if err == nil {
			j.done, j.doneSize = target, size
			journalDone.Store(target)
			j.Unlock()
			j.wake.Broadcast()
			continue
		}
		j.Unlock()
		// The disk did not take the lines. Go back to what it holds: cut the file, read it again, and
		// let the answers that wait fail. Routes that change something answer 503 until a write succeeds.
		lock.Lock()
		j.Lock()
		if gen == j.gen {
			fmt.Fprintf(os.Stderr, "%s: cannot store the data: %v\n", j.path, err)
			cutJournal(j.doneSize)
			j.size = j.doneSize
			j.lost = append(j.lost, [2]int64{j.done, j.seq})
			journalLost.Store(j.seq)
			j.seq++ // what is read from here on is what the disk holds
			j.done, j.broken = j.seq, true
			journalSeq.Store(j.seq)
			journalDone.Store(j.done)
			j.Unlock()
			reloadTables()
			writes++ // every row is a new object now: a route that hashed meanwhile must run again (web.go)
		} else {
			j.Unlock()
		}
		lock.Unlock()
		j.wake.Broadcast()
	}
}

// reloadTables makes the tables hold what the file holds.
func reloadTables() {
	defer func() {
		if r := recover(); r != nil {
			fmt.Fprintf(os.Stderr, "%s: cannot read the data back: %s\n", journal.path, errorText(r))
			os.Exit(1)
		}
	}()
	engine := map[string]anyTable{}
	for _, t := range tables {
		t.reset()
		engine[t.tableName()] = t
	}
	lines := 0
	// If the lost lines could not be cut off, they still stand behind the part that counts.
	_, _, err := readJournalTo(journal.path, 0, journal.size, func(line int, recs []journalRec) {
		lines++
		for _, r := range recs {
			if t := engine[r.table]; t == nil {
			} else if r.row == nil {
				t.drop(r.id)
			} else {
				t.load(r.row)
			}
		}
	})
	if err != nil {
		fail(err.Error())
	}
	journal.lines = lines
}

// journalCompact writes the file anew when it is mostly history. The caller runs alone. The new file
// holds every change, also those that no fsync covered yet, and it is on the disk before it takes the place.
func journalCompact() {
	j := &journal
	if !compactOnTheFly || j.lines <= 2*rowsInTables()+1000 {
		return
	}
	defer func() {
		if r := recover(); r != nil { // no room for a second file: go on with the old one, and try again later
			os.Remove(j.path + ".new")
			j.lines = 0
		}
	}()
	n := rewriteJournal(j.path, journalMigrated, false)
	f, err := os.OpenFile(j.path, os.O_RDWR, 0o600)
	if err == nil {
		_, err = f.Seek(n, 0)
	}
	if err != nil { // everything that was promised is in the new file
		fmt.Fprintf(os.Stderr, "%s: %v\n", j.path, err)
		os.Exit(1)
	}
	j.Lock()
	old := j.f
	j.f, j.size, j.doneSize, j.done = f, n, n, j.seq
	j.gen++
	journalDone.Store(j.done)
	j.Unlock()
	j.wake.Broadcast()
	old.Close()
}
