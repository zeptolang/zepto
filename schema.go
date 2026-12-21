package main

import (
	"crypto/sha256"
	"fmt"
	"slices"
	"strconv"
	"strings"
)

// Changing tables whose rows are already stored: `title: str was name`, `table Task was Todo`,
// `drop Task.notes`, `drop Todo` and `migrate (row: Task, old: OldTask) { ... }`. The words are not
// keywords: they are recognised only in these places. This file holds the syntax, the checks that need
// no stored data, and the description of the tables that the generated program hands to
// runtime/schema.go, which compares it with the data file when the program starts.

// --- syntax ---

// DropDecl is `drop Table` or `drop Table.column`: stored data that may be deleted.
type DropDecl struct {
	Pos      Pos
	Table    string
	TablePos Pos
	Col      string // "": the whole table
	ColPos   Pos
}

// MigrateDecl is code that runs once on a data folder: for every stored row of a table, or, without
// parameters, one time with all tables.
type MigrateDecl struct {
	Pos      Pos
	Name     string // a migrate runs once for its name on a data folder
	NamePos  Pos
	Row, Old *Param // Row is nil if it runs one time; Old is nil if the stored row is not read
	Body     *Block
	src      srcRange
	hash     string // of the text of the migrate and of the struct it reads, see srcRange.text
	fn       *FnDecl
	table    *StructDecl
}

func (p *parser) tableDecl() *StructDecl {
	p.next()
	n := p.ident("a table name")
	d := &StructDecl{Table: true, Pos: n.Pos, Name: n.Text}
	d.Fields = []*Param{{Name: "id", Pos: d.Pos, TE: &NameType{sp{d.Pos}, "int"}}}
	if w := p.peek(); w.Kind == tIdent && w.Text == "was" {
		p.next()
		o := p.ident("the name the table had")
		d.Was, d.WasPos = o.Text, o.Pos
	}
	if p.at("<") {
		failAt(p.peek().Pos, "write the struct for the concrete type", "there are no generic structs")
	}
	p.members(func(t *Token) {
		if t.Text == "was" && p.peek().Kind == tIdent {
			failAt(t.Pos, "write it after the type of its column, on the same line: `name: type was old`", "`was` is on a line of its own")
		}
		p.col = true
		if t.Text == "unique" && p.at("(") {
			d.Uniques = append(d.Uniques, p.uniqueDecl(t))
			return
		}
		d.Fields = append(d.Fields, p.param(t, true))
	}, func(f *FnDecl) { d.Methods = append(d.Methods, f) })
	return d
}

// was reads `was old` after the type of a column; late says that the default was already read.
func (p *parser) was(q *Param, col, late bool) {
	w := p.peek()
	if col && late && w.Kind == tIdent && w.Text == "unique" {
		failAt(w.Pos, "the order is `"+q.Name+": type unique was old = value` (each part may be left out)", "`unique` goes before the default value")
	}
	if w.Kind != tIdent || w.Text != "was" {
		return
	}
	if !col {
		if p.after(1).Kind != tIdent {
			return
		}
		failAt(w.Pos, "only stored data has old names: `was` follows the type of a table column or the name of a table", "`was` cannot be used here")
	}
	if late {
		failAt(w.Pos, "the order is `"+q.Name+": type unique was old = value` (each part may be left out)", "`was` goes before the default value")
	}
	p.next()
	o := p.ident("the name the column had")
	q.Was, q.WasPos = o.Text, o.Pos
	if u := p.peek(); u.Kind == tIdent && u.Text == "unique" {
		failAt(u.Pos, "the order is `"+q.Name+": type unique was old = value` (each part may be left out)", "`unique` goes before `was`")
	}
}

// ref reads what a column says about the table it refers to: `poll_id: Poll.id`, and `cascade` after it. The
// column is an int, so stored data does not change when a program starts to say this.
func (p *parser) ref(q *Param) {
	te := &q.TE
	if g, ok := q.TE.(*GenType); ok && g.Kind == "opt" {
		te = &g.Args[0]
	}
	if n, ok := (*te).(*NameType); ok {
		if table, ok := strings.CutSuffix(n.Name, ".id"); ok {
			q.Ref, q.RefPos = table, n.pos
			*te = &NameType{n.sp, "int"}
		}
	}
	if w := p.peek(); w.Kind == tIdent && w.Text == "cascade" {
		p.next()
		if q.Ref == "" {
			failAt(w.Pos, "write `"+q.Name+": Poll.id cascade`: the row is then deleted together with its Poll", "`cascade` needs a column that refers to a table")
		}
		q.Cascade = true
		if u := p.peek(); u.Kind == tIdent && u.Text == "unique" {
			failAt(u.Pos, "the order is `"+q.Name+": "+q.Ref+".id unique cascade`", "`unique` goes before `cascade`")
		}
	}
}

// atDrop tells `drop Name` from a call or an assignment of something with that name. It looks at the
// very next token, not past a line end: `drop` alone on a line is not a declaration.
func (p *parser) atDrop() bool {
	t := p.peek()
	if t.Kind != tIdent || t.Text != "drop" {
		return false
	}
	n := &p.toks[p.i+1]
	return n.Kind == tIdent || n.Kind == tInt || n.Kind == tFloat || n.Kind == tStr || n.Kind == tKeyword
}

func (p *parser) dropDecl() *DropDecl {
	const form = "write `drop Table` or `drop Table.column`"
	d := &DropDecl{Pos: p.next().Pos}
	n := p.peek()
	if n.Kind != tIdent {
		failAt(n.Pos, form, "expected the name of a table, found %s", describe(n))
	}
	p.next()
	d.Table, d.TablePos = n.Text, n.Pos
	if p.accept(".") {
		c := p.peek()
		if c.Kind != tIdent {
			failAt(c.Pos, form, "expected a column name, found %s", describe(c))
		}
		p.next()
		d.Col, d.ColPos = c.Text, c.Pos
	}
	if t := p.peek(); t.Kind != tNL && t.Kind != tEOF {
		failAt(t.Pos, form, "expected the end of the line after `drop`, found %s", describe(t))
	}
	return d
}

// atMigrate tells `migrate (...) {` from a call of a function with that name: after the closing
// bracket comes a block, also when its brace was put on the next line, or a result that it cannot have.
func (p *parser) atMigrate() bool {
	t := p.peek()
	if t.Kind == tIdent && t.Text == "migrate" && p.toks[p.i+1].Kind == tStr {
		return true
	}
	if t.Kind != tIdent || t.Text != "migrate" || !p.toks[p.i+1].is("(") {
		return false
	}
	depth := 0
	for j := p.i + 1; p.toks[j].Kind != tEOF; j++ {
		if u := &p.toks[j]; u.is("(") {
			depth++
		} else if u.is(")") {
			if depth--; depth == 0 {
				for j++; p.toks[j].Kind == tNL; j++ {
				}
				return p.toks[j].is("{") || p.toks[j].is("->")
			}
		}
	}
	return false
}

func (p *parser) migrateDecl() *MigrateDecl {
	const form = "write `migrate \"what it does\" (row: Table) { ... }`, `migrate \"what it does\" (row: Table, old: Struct) { ... }` or, to work on all rows at once, `migrate \"what it does\" { ... }`"
	lo := p.idx()
	d := &MigrateDecl{Pos: p.next().Pos}
	n := p.peek()
	if n.Kind != tStr {
		failAt(n.Pos, form, "a `migrate` needs a name: it runs once for its name on every data folder")
	}
	p.next()
	if d.Name, d.NamePos = n.Text, n.Pos; strings.TrimSpace(d.Name) == "" {
		failAt(n.Pos, form, "the name of a `migrate` is empty")
	}
	if p.at("{") {
		d.Body = p.block("fn")
		d.src = srcRange{p, lo, p.i}
		return d
	}
	p.lay.spaced[p.idx()] = true
	if !p.at("(") {
		failAt(p.peek().Pos, form, "expected `(` or `{` after the name of the `migrate`, found %s", describe(p.peek()))
	}
	p.next()
	p.push(false)
	one := func(what string) *Param {
		t := p.peek()
		if t.Kind != tIdent || !p.after(1).is(":") {
			failAt(t.Pos, form, "expected %s and its type, found %s", what, describe(t))
		}
		p.next()
		p.next()
		return &Param{Name: t.Text, Pos: t.Pos, TE: p.typeExpr()}
	}
	d.Row = one("a name for the row")
	if p.accept(",") && !p.at(")") {
		d.Old = one("a name for the stored row")
		p.accept(",")
	}
	if !p.at(")") {
		failAt(p.peek().Pos, form, "expected `)` after the parameters of `migrate`, found %s", describe(p.peek()))
	}
	p.next()
	p.pop()
	if p.at("->") {
		failAt(p.peek().Pos, "remove the result type", "a `migrate` has no result")
	}
	d.Body = p.block("fn")
	d.src = srcRange{p, lo, p.i}
	return d
}

// srcRange is a declaration as it was written: tokens lo to hi of a file.
type srcRange struct {
	p      *parser
	lo, hi int
}

// text is the declaration as `zepto fmt` prints it, made independent of everything that does not
// change its meaning: no comments, any white space is one space, strings are written by their value,
// a statement after another starts with `;`, and no comma stands before a closing bracket or a new member. A
// migrate is known by the hash of this text, so it must never depend on how the compiler works inside:
// tests/web/test_schema_syntax.py pins a value.
func (r srcRange) text() string {
	if r.p == nil {
		return ""
	}
	toks := slices.Clone(r.p.toks)
	var src strings.Builder
	for i := r.lo; i < r.hi; i++ {
		if t := &toks[i]; t.Kind != tNL && t.Kind != tEOF {
			s := tokenText(t)
			if r.p.lay.starts[i] && i > r.lo {
				s = ";" + s
			}
			t.Off = src.Len()
			src.WriteString(s)
			t.EndOff = src.Len()
		}
	}
	f := &formatter{src: src.String(), toks: toks, lay: r.p.lay, comments: map[int][]Comment{}}
	words := strings.Fields(f.statement(r.lo, r.hi, 0))
	for i := 1; i < len(words); i++ {
		if strings.HasSuffix(words[i-1], ",") && strings.ContainsAny(words[i][:1], ")]};") {
			words[i-1] = strings.TrimSuffix(words[i-1], ",")
		}
		if strings.HasSuffix(words[i-1], "{") {
			words[i] = strings.TrimPrefix(words[i], ";") // the first statement of a block needs no mark
		}
	}
	return strings.Join(words, " ")
}

// tokenText writes a token without white space; a string by its value, whatever its quotes were.
func tokenText(t *Token) string {
	var part func(ps []FPart) string
	part = func(ps []FPart) string {
		s := ""
		for _, q := range ps {
			if q.Toks == nil {
				s += strconv.QuoteToASCII(q.Lit)
				continue
			}
			s += "{"
			for i := range q.Toks {
				if q.Toks[i].Kind != tNL && q.Toks[i].Kind != tEOF {
					s += tokenText(&q.Toks[i]) + "\x1f"
				}
			}
			if q.HasFmt {
				s += ":" + part(q.Spec)
			}
			s += "}"
		}
		return s
	}
	s := t.Text
	switch t.Kind {
	case tStr:
		s = strconv.QuoteToASCII(t.Text)
	case tFStr:
		s = "f" + t.Text + "(" + part(t.Parts) + ")"
	}
	return strings.ReplaceAll(s, " ", `\x20`)
}

// --- checks ---

// schema checks `was`, `drop` and `migrate` against the tables of the program. What they mean for
// stored data is decided when the program starts.
func (c *checker) schema() {
	tables, wasTable := map[string]*StructDecl{}, map[string]*StructDecl{}
	for _, s := range c.prog.Structs {
		if s.Table {
			tables[s.Name] = s
		}
	}
	column := func(s *StructDecl, name string) bool {
		return slices.ContainsFunc(s.Fields, func(q *Param) bool { return q.Name == name })
	}
	for _, s := range c.prog.Structs {
		if !s.Table {
			continue
		}
		if s.Was != "" {
			if o := wasTable[s.Was]; tables[s.Was] != nil {
				c.err(s.WasPos, "remove `was "+s.Was+"`, or remove the table `"+s.Was+"`", "table `%s` is still declared", s.Was)
			} else if o != nil {
				c.err(s.WasPos, "remove `was "+s.Was+"` from one of the two tables", "`%s` and `%s` cannot both have been `%s`", o.Name, s.Name, s.Was)
			} else {
				wasTable[s.Was] = s
			}
		}
		was := map[string]*Param{}
		for _, f := range s.Fields {
			if f.Was == "" {
				continue
			}
			// `old: int was n, n: str = ""` gives the name to a new column; the rest would be a swap, or a chain
			if o := was[f.Was]; column(s, f.Was) && (f.Was == f.Name || f.Was == "id" || slices.ContainsFunc(s.Fields, func(q *Param) bool { return q.Name == f.Was && q.Was != "" })) {
				c.err(f.WasPos, "remove `was "+f.Was+"`, or remove the column `"+f.Was+"`", "column `%s` is still declared in table `%s`", f.Was, s.Name)
			} else if o != nil {
				c.err(f.WasPos, "remove `was "+f.Was+"` from one of the two columns", "`%s` and `%s` cannot both have been `%s`", o.Name, f.Name, f.Was)
			} else {
				was[f.Was] = f
			}
		}
	}
	seen := map[string]Pos{}
	for _, d := range c.prog.Drops {
		key := d.Table + "." + d.Col
		if q, ok := seen[key]; ok {
			c.d.add2(d.Pos, "the other is at", q, "remove this line", "the same `drop` is written twice")
			continue
		}
		seen[key] = d.Pos
		s := tables[d.Table]
		switch w := wasTable[d.Table]; {
		case d.Col == "" && s != nil:
			c.err(d.TablePos, "remove this line, or remove the table `"+d.Table+"`", "table `%s` is still declared", d.Table)
		case d.Col == "" && w != nil:
			c.err(d.TablePos, "remove one of the two", "`%s` was `%s`, so its rows are kept and cannot be dropped", w.Name, d.Table)
		case d.Col == "":
		case s == nil && w != nil:
			c.err(d.TablePos, "write `drop "+w.Name+"."+d.Col+"`", "the table is now called `%s`", w.Name)
		case s == nil && c.types[d.Table] != nil:
			c.err(d.TablePos, "only tables have stored data: remove this line", "`%s` is not a table", d.Table)
		case s == nil:
			c.err(d.TablePos, "to delete the stored rows of a table that is gone, write `drop "+d.Table+"`", "the program has no table `%s`", d.Table)
		case column(s, d.Col):
			c.err(d.ColPos, "remove this line, or remove the column `"+d.Col+"`", "column `%s` is still declared in table `%s`", d.Col, s.Name)
		default:
			for _, f := range s.Fields {
				if f.Was == d.Col {
					c.err(d.ColPos, "remove one of the two", "`%s` was `%s`, so its values are kept and cannot be dropped", f.Name, d.Col)
				}
			}
		}
	}
	named := map[string]*MigrateDecl{}
	for _, m := range c.prog.Migrates {
		if o := named[m.Name]; o != nil {
			c.d.add2(m.NamePos, "the other is at", o.NamePos, "give this one another name", "two `migrate`s are called %s", strconv.Quote(m.Name))
		} else {
			named[m.Name] = m
		}
		var ps []*Param
		var ts []*Type
		if m.Row != nil {
			m.Row.t = c.typ(m.Row.TE)
			ps, ts = append(ps, m.Row), append(ts, m.Row.t)
		}
		if m.Row == nil {
		} else if m.table = tableOf(m.Row.t); m.table == nil && prune(m.Row.t).K != kErr {
			c.err(m.Row.TE.TP(), "write `migrate \"what it does\" (row: SomeTable) { ... }`", "`migrate` changes the stored rows of a table, and %s is not a table", m.Row.t)
		}
		if m.Old != nil {
			m.Old.t = c.typ(m.Old.TE)
			const help = "declare a struct with the stored columns that the code needs, for example `struct OldRow { minutes: float }`"
			if t := prune(m.Old.t); tableOf(t) != nil {
				c.err(m.Old.TE.TP(), help, "the stored row is read as an ordinary struct, not as a row of the table `%s`", t)
			} else if t.K != kStruct && t.K != kErr {
				c.err(m.Old.TE.TP(), help, "the stored row is read as a struct, not as %s", t)
			} else if msg := jsonable(t, true, nil); msg != "" {
				c.err(m.Old.TE.TP(), "", "%s", msg)
			}
			ps, ts = append(ps, m.Old), append(ts, m.Old.t)
		}
		visit(m.Body, func(n any) bool {
			if r, ok := n.(*ReturnStmt); ok && r.X != nil {
				c.err(r.X.P(), "write `return` alone to leave early", "a `migrate` has no result")
			}
			_, lambda := n.(*Lambda)
			_, fn := n.(*FnStmt)
			return !lambda && !fn
		})
		m.fn = &FnDecl{Pos: m.Pos, Name: "migrate", Params: ps, Body: m.Body}
		m.fn.t = fnOf(tyVoid, ts...)
		c.function(m.fn)
		visit(m.Body, func(n any) bool {
			if a, ok := n.(*AssignStmt); ok && m.Row != nil {
				for _, t := range a.Targets {
					if id, ok := t.(*Ident); ok && id.Sym == m.Row.sym {
						c.err(id.pos, "assign its columns: `"+id.Name+".column = ...`", "`%s` is the stored row and cannot be replaced", id.Name)
					}
				}
			}
			return true
		})
		text := m.src.text()
		if m.Old != nil && prune(m.Old.t).K == kStruct {
			text += "\n" + prune(m.Old.t).Struct.src.text()
		}
		m.hash = fmt.Sprintf("%x", sha256.Sum256([]byte(text)))[:16]
	}
}

// --- generated code ---

// declaredAt is where a declaration stands, for messages of the running program.
func (g *gen) declaredAt(p Pos) string { return g.prog.Files[p.File].Name + ":" + strconv.Itoa(p.Line) }

// schema declares the tables with everything that decides how stored rows are read: columns, types
// all the way down, `was`, `drop` and the migrates. Each declaration is one line of Go.
func (g *gen) schema(p *Program) {
	serves := false // the program calls serve(), which reads the stored rows: before that its tables are empty
	look := func(f *FnDecl) {
		visit(f.Body, func(n any) bool {
			if c, ok := n.(*Call); ok {
				id, _ := c.Fn.(*Ident)
				serves = serves || id != nil && id.Name == "serve" && id.Sym == nil
			}
			return true
		})
	}
	for _, f := range p.Fns {
		look(f)
	}
	visitMethods(p, look)
	if serves && p.tables() {
		g.emit("func init() { declared.serves = true }")
	}
	for _, s := range p.Structs {
		if s.Table {
			g.emit("func init() { declared.tables = append(declared.tables, &schemaTable{name: %q, was: %q, at: %q, cols: []schemaCol{%s}}) }",
				s.Name, s.Was, g.declaredAt(s.Pos), g.schemaCols(s.Fields))
			g.emit("func init() { T_%s.fill = %s }", s.Name, g.schemaRead(s))
		}
	}
	for _, d := range p.Drops {
		g.emit("func init() { declared.drops = append(declared.drops, schemaDrop{table: %q, col: %q, at: %q}) }", d.Table, d.Col, g.declaredAt(d.Pos))
	}
	for i, m := range p.Migrates {
		g.function(fmt.Sprintf("migrate_%d", i), m.fn)
		old, cols, call := "", "", ""
		if m.Old != nil {
			s := prune(m.Old.t).Struct
			old, cols, call = s.Name, g.schemaCols(s.Fields), ", "+g.fromJSON(m.Old.t)+"(old)"
		}
		var sets []string
		visit(m.Body, func(n any) bool {
			if a, ok := n.(*AssignStmt); ok {
				for _, t := range a.Targets {
					f, _ := t.(*Field)
					if f == nil {
						continue
					}
					col := ""
					if id, _ := f.X.(*Ident); m.Row != nil && id != nil && id.Sym == m.Row.sym {
						col = f.Name
					} else if m.Row == nil && f.X.Type() != nil && tableOf(f.X.Type()) != nil {
						col = tableOf(f.X.Type()).Name + "." + f.Name
					}
					if col != "" && !slices.Contains(sets, strconv.Quote(col)) {
						sets = append(sets, strconv.Quote(col))
					}
				}
			}
			return true
		})
		names, changes := g.migrateTouches(m)
		table, row := "", ""
		if m.Row != nil {
			table, row = m.table.Name, "row.(*S_"+m.table.Name+")"
		}
		g.emit("func init() { declared.migrates = append(declared.migrates, &schemaMigrate{name: %q, table: %q, old: %q, hash: %q, at: %q, sets: []string{%s}, names: []string{%s}, changes: []string{%s}, oldCols: []schemaCol{%s}, run: func(row any, old *jsonNode) { migrate_%d(%s) }}) }",
			m.Name, table, old, m.hash, g.declaredAt(m.Pos), strings.Join(sets, ", "), strings.Join(names, ", "), strings.Join(changes, ", "), cols, i, row+call)
	}
}

// migrateTouches returns the tables that a migrate names, also in functions that it calls, and what it may
// change in stored rows: "Task.title" for a column, "Task.*" if rows are deleted or changed as a whole, and
// "+Task" if rows are added.
func (g *gen) migrateTouches(m *MigrateDecl) (names, changes []string) {
	isTable := func(name string) bool {
		return slices.ContainsFunc(g.prog.Structs, func(s *StructDecl) bool { return s.Table && s.Name == name })
	}
	add := func(to *[]string, s string) {
		if s = strconv.Quote(s); !slices.Contains(*to, s) {
			*to = append(*to, s)
		}
	}
	column := func(e Expr) {
		if f := rowField(e); f != nil {
			add(&changes, tableOf(f.X.Type()).Name+"."+f.Name)
		}
	}
	seen := map[*FnDecl]bool{}
	var look func(body any)
	look = func(body any) {
		visit(body, func(n any) bool {
			switch n := n.(type) {
			case *Ident:
				if n.Sym == nil && isTable(n.Name) {
					add(&names, n.Name)
				}
			case *Call:
				if f, ok := n.Fn.(*Field); ok {
					if id, _ := f.X.(*Ident); id != nil && id.Sym == nil && isTable(id.Name) {
						if f.Name == "add" {
							add(&changes, "+"+id.Name)
						}
					} else if f.X.Type() != nil && tableOf(f.X.Type()) != nil && n.method == nil && n.Changes {
						add(&changes, tableOf(f.X.Type()).Name+".*") // row.delete()
					} else if n.Changes {
						column(f.X) // row.tags.append(x)
					}
					for _, a := range n.Args {
						if f.Name == "apply" && a.Type() != nil && tableOf(a.Type()) != nil { // body.apply(row)
							add(&changes, tableOf(a.Type()).Name+".*")
						}
					}
				}
				if fn := callee(n); fn != nil && !seen[fn] {
					seen[fn] = true
					look(fn.Body)
				}
			case *AssignStmt:
				for _, t := range n.Targets {
					column(t)
				}
			}
			return true
		})
	}
	look(m.Body)
	return names, changes
}

func (g *gen) schemaCols(fs []*Param) string {
	var cols []string
	for _, f := range fs {
		c := fmt.Sprintf("name: %q, typ: %q, at: %q", f.Name, g.schemaType(f.t), g.declaredAt(f.Pos))
		if f.Was != "" {
			c += fmt.Sprintf(", was: %q", f.Was)
		}
		if f.Def != nil {
			c += ", def: true"
		}
		if f.Unique {
			c += ", unique: true"
		}
		cols = append(cols, "{"+c+"}")
	}
	return strings.Join(cols, ", ")
}

// schemaType writes a type the way the data file records it. Structs and enums are named, and their
// definitions are declared once: `struct{city: str, zip: str =}` (the `=` marks a field with a default),
// `enum{Dot, Circle(r: float), Pair(int, int)}`.
func (g *gen) schemaType(t *Type) string {
	t = prune(t)
	list := func(ts []*Type) string {
		var s []string
		for _, a := range ts {
			s = append(s, g.schemaType(a))
		}
		return strings.Join(s, ", ")
	}
	define := func(name string, def func() string) string {
		g.once("schemaOf_"+name, func() { g.emit("func init() { declared.types[%q] = %q }", name, def()) })
		return name
	}
	fields := func(fs []*Param) string {
		var s []string
		for _, f := range fs {
			x := g.schemaType(f.t)
			if f.Name != "" {
				x = f.Name + ": " + x
			}
			if f.Def != nil {
				x += " ="
			}
			s = append(s, x)
		}
		return strings.Join(s, ", ")
	}
	switch t.K {
	case kList:
		return "[" + g.schemaType(t.Args[0]) + "]"
	case kSet:
		return "{" + g.schemaType(t.Args[0]) + "}"
	case kMap:
		return "{" + g.schemaType(t.Args[0]) + ": " + g.schemaType(t.Args[1]) + "}"
	case kTuple:
		return "(" + list(t.Args) + ")"
	case kOpt:
		return g.schemaType(t.Args[0]) + "?"
	case kStruct:
		return define(t.Struct.Name, func() string { return "struct{" + fields(t.Struct.Fields) + "}" })
	case kEnum:
		return define(t.Enum.Name, func() string {
			if t.Enum.Builtin {
				return "json"
			}
			var vs []string
			for _, v := range t.Enum.Variants {
				if len(v.Fields) > 0 {
					vs = append(vs, v.Name+"("+fields(v.Fields)+")")
				} else {
					vs = append(vs, v.Name)
				}
			}
			return "enum{" + strings.Join(vs, ", ") + "}"
		})
	}
	return t.String()
}

// schemaRead returns a function like jsonTo_Table that also fills missing columns marked empty with an
// empty value directly, without checking the rules of structs inside those placeholder values.
func (g *gen) schemaRead(s *StructDecl) string {
	name := "schemaRead_" + s.Name
	g.once(name, func() {
		g.emit("func %s(n *jsonNode, empty []bool) *S_%s {", name, s.Name)
		g.emit("n.want('{', \"an object\"); x := &S_%s{}", s.Name)
		for i, f := range s.Fields {
			g.emit("if c := n.field(%q); c != nil { x.F_%s = %s(c)", f.Name, f.Name, g.fromJSON(f.t))
			if f.Def != nil {
				g.emit("} else {")
				def := g.expr(f.Def)
				if cl := g.clone(f.t); cl != "" {
					def = cl + "(" + def + ")"
				}
				g.emit("x.F_%s = %s", f.Name, def)
				g.emit("}")
			} else if f.Name == "id" {
				g.emit("} else { n.missing(%q) }", f.Name)
			} else {
				g.emit("} else if empty[%d] {", i)
				v, fallible := g.emptyExpr(f.t, "nil")
				if fallible {
					g.emit("if v, ok := %s; ok { x.F_%s = v } else { fail(\"a value of this type cannot be made\") }", v, f.Name)
				} else {
					g.emit("x.F_%s = %s", f.Name, v)
				}
				g.emit("} else { n.missing(%q) }", f.Name)
			}
		}
		g.emit("return x }")
	})
	return name
}

// emptyExpr returns Go code for the empty value of type t: what a new column without a default holds
// until a migrate assigns it. fallible is true when the expression returns (T, bool) because making the
// value may hit a cycle through within.
func (g *gen) emptyExpr(t *Type, within string) (string, bool) {
	t = prune(t)
	switch t.K {
	case kInt, kVar:
		return "0", false
	case kFloat:
		return "float64(0)", false
	case kBig:
		return "bigOf(0)", false
	case kBool:
		return "false", false
	case kStr:
		return `""`, false
	case kList, kSet, kMap:
		return g.empty(t), false
	case kOpt:
		return "(" + g.typ(t) + "{})", false
	case kTuple:
		var vals []string
		fall := make([]bool, len(t.Args))
		anyFall := false
		for i, a := range t.Args {
			v, f := g.emptyExpr(a, "w")
			vals = append(vals, v)
			fall[i] = f
			anyFall = anyFall || f
		}
		if !anyFall {
			return "(" + g.typ(t) + "{" + strings.Join(vals, ", ") + "})", false
		}
		var b strings.Builder
		typ := g.typ(t)
		fmt.Fprintf(&b, "func(w *emptyWithin) (%s, bool) { var r %s\n", typ, typ)
		for i, v := range vals {
			if fall[i] {
				fmt.Fprintf(&b, "if v, ok := %s; ok { r.F%d = v } else { return r, false }\n", v, i)
			} else {
				fmt.Fprintf(&b, "r.F%d = %s\n", i, v)
			}
		}
		b.WriteString("return r, true }(" + within + ")")
		return b.String(), true
	case kStruct:
		name := "emptyOf_" + t.Struct.Name
		s := t.Struct
		g.once(name, func() {
			g.emit("func %s(within *emptyWithin) (*S_%s, bool) {", name, s.Name)
			g.emit("if within.has(%q) { return nil, false }", "s:"+s.Name)
			g.emit("here := &emptyWithin{%q, within}; _ = here", "s:"+s.Name)
			g.emit("x := &S_%s{}", s.Name)
			for _, f := range s.Fields {
				if f.Def != nil {
					continue
				}
				v, fallible := g.emptyExpr(f.t, "here")
				if fallible {
					g.emit("if v, ok := %s; ok { x.F_%s = v } else { return nil, false }", v, f.Name)
				} else {
					g.emit("x.F_%s = %s", f.Name, v)
				}
			}
			for _, f := range s.Fields {
				if f.Def == nil {
					continue
				}
				def := g.expr(f.Def)
				if cl := g.clone(f.t); cl != "" {
					def = cl + "(" + def + ")"
				}
				g.emit("x.F_%s = %s", f.Name, def)
			}
			g.emit("return x, true }")
		})
		return name + "(" + within + ")", true
	case kEnum:
		if t.Enum.Builtin {
			return variantGo(t.Enum.Variants[0]), false
		}
		name := "emptyOf_" + t.Enum.Name
		e := t.Enum
		g.once(name, func() {
			g.emit("func %s(within *emptyWithin) (E_%s, bool) {", name, e.Name)
			g.emit("if within.has(%q) { return nil, false }", "e:"+e.Name)
			g.emit("here := &emptyWithin{%q, within}; _ = here", "e:"+e.Name)
			done := false
			for _, v := range e.Variants {
				if len(v.Fields) == 0 {
					g.emit("return %s, true", variantGo(v))
					done = true
					break
				}
				g.emit("if x, ok := func() (E_%s, bool) {", e.Name)
				g.emit("x := &%s{}", variantStruct(v))
				for i, f := range v.Fields {
					val, fallible := g.emptyExpr(f.t, "here")
					if fallible {
						g.emit("if v, ok := %s; ok { x.F%d = v } else { return nil, false }", val, i)
					} else {
						g.emit("x.F%d = %s", i, val)
					}
				}
				g.emit("return x, true }(); ok { return x, true }")
			}
			if !done {
				g.emit("return nil, false")
			}
			g.emit("}")
		})
		return name + "(" + within + ")", true
	}
	return "(*new(" + g.typ(t) + "))", false
}
