package main

import (
	"crypto/sha256"
	"fmt"
	"math/big"
	"reflect"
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

// MigrateDecl is code that runs once for every stored row of a table.
type MigrateDecl struct {
	Pos      Pos
	Row, Old *Param // Old is nil if the stored row is not read
	Body     *Block
	hash     string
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
		p.col = true
		d.Fields = append(d.Fields, p.param(t, true))
	}, func(f *FnDecl) { d.Methods = append(d.Methods, f) })
	return d
}

// was reads `was old` after the type of a column; late says that the default was already read.
func (p *parser) was(q *Param, col, late bool) {
	w := p.peek()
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
		failAt(w.Pos, "write `"+q.Name+": type was old = value`", "`was` goes before the default value")
	}
	p.next()
	o := p.ident("the name the column had")
	q.Was, q.WasPos = o.Text, o.Pos
}

func (p *parser) atDrop() bool {
	t := p.peek()
	return t.Kind == tIdent && t.Text == "drop" && p.toks[p.i+1].Kind == tIdent
}

func (p *parser) dropDecl() *DropDecl {
	d := &DropDecl{Pos: p.next().Pos}
	n := p.next()
	d.Table, d.TablePos = n.Text, n.Pos
	if p.accept(".") {
		c := p.ident("a column name")
		d.Col, d.ColPos = c.Text, c.Pos
	}
	return d
}

// atMigrate tells `migrate (...) {` from a call of a function with that name.
func (p *parser) atMigrate() bool {
	t := p.peek()
	if t.Kind != tIdent || t.Text != "migrate" || !p.toks[p.i+1].is("(") {
		return false
	}
	depth := 0
	for j := p.i + 1; p.toks[j].Kind != tEOF; j++ {
		if u := &p.toks[j]; u.is("(") {
			depth++
		} else if u.is(")") {
			if depth--; depth == 0 {
				return p.toks[j+1].is("{")
			}
		}
	}
	return false
}

func (p *parser) migrateDecl() *MigrateDecl {
	const form = "write `migrate (row: Table) { ... }` or `migrate (row: Table, old: Struct) { ... }`"
	d := &MigrateDecl{Pos: p.next().Pos}
	p.lay.spaced[p.idx()] = true
	p.expect("(", "")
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
	d.Body = p.block("fn")
	d.hash = hashOf(d)
	return d
}

// hashOf identifies a migrate by its syntax tree, so that formatting, comments and the choice between
// two spellings (quotes, elif) do not make it a new one, and every other change does.
func hashOf(d *MigrateDecl) string {
	h := sha256.New()
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				h.Write([]byte{0})
			} else if n, ok := v.Interface().(*big.Int); ok {
				fmt.Fprintf(h, "%s;", n)
			} else {
				walk(v.Elem())
			}
		case reflect.Slice:
			fmt.Fprintf(h, "%d[", v.Len())
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Struct:
			if v.Type() == reflect.TypeOf(Pos{}) {
				return
			}
			fmt.Fprintf(h, "%s{", v.Type().Name())
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		default:
			fmt.Fprintf(h, "%q;", fmt.Sprint(v.Interface()))
		}
	}
	walk(reflect.ValueOf(d))
	return fmt.Sprintf("%x", h.Sum(nil)[:8])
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
				c.err(s.WasPos, "`was` names a table that the program no longer has", "table `%s` is still declared", s.Was)
			} else if o != nil {
				c.err(s.WasPos, "", "`%s` and `%s` cannot both have been `%s`", o.Name, s.Name, s.Was)
			} else {
				wasTable[s.Was] = s
			}
		}
		was := map[string]*Param{}
		for _, f := range s.Fields {
			if f.Was == "" {
				continue
			}
			if o := was[f.Was]; column(s, f.Was) {
				c.err(f.WasPos, "`was` names a column that the table no longer has", "column `%s` is still declared in table `%s`", f.Was, s.Name)
			} else if o != nil {
				c.err(f.WasPos, "", "`%s` and `%s` cannot both have been `%s`", o.Name, f.Name, f.Was)
			} else {
				was[f.Was] = f
			}
		}
	}
	seen := map[string]Pos{}
	for _, d := range c.prog.Drops {
		key := d.Table + "." + d.Col
		if q, ok := seen[key]; ok {
			c.d.add2(d.Pos, "the other is at", q, "", "the same `drop` is already written on line %d", q.Line)
			continue
		}
		seen[key] = d.Pos
		s := tables[d.Table]
		switch w := wasTable[d.Table]; {
		case d.Col == "" && s != nil:
			c.err(d.TablePos, "`drop "+d.Table+"` deletes the stored rows of a table that the program no longer has", "table `%s` is still declared", d.Table)
		case d.Col == "" && w != nil:
			c.err(d.TablePos, "remove one of the two", "`%s` was `%s`, so its rows are kept and cannot be dropped", w.Name, d.Table)
		case d.Col == "":
		case s == nil && w != nil:
			c.err(d.TablePos, "write `drop "+w.Name+"."+d.Col+"`", "the table is now called `%s`", w.Name)
		case s == nil && c.types[d.Table] != nil:
			c.err(d.TablePos, "", "`%s` is not a table", d.Table)
		case s == nil:
			c.err(d.TablePos, "to delete the stored rows of a table that is gone, write `drop "+d.Table+"`", "the program has no table `%s`", d.Table)
		case column(s, d.Col):
			c.err(d.ColPos, "`drop "+key+"` deletes the stored values of a column that the table no longer has", "column `%s` is still declared in table `%s`", d.Col, s.Name)
		default:
			for _, f := range s.Fields {
				if f.Was == d.Col {
					c.err(d.ColPos, "remove one of the two", "`%s` was `%s`, so its values are kept and cannot be dropped", f.Name, d.Col)
				}
			}
		}
	}
	first := map[*StructDecl]*MigrateDecl{}
	for _, m := range c.prog.Migrates {
		m.Row.t = c.typ(m.Row.TE)
		ps, ts := []*Param{m.Row}, []*Type{m.Row.t}
		if m.table = tableOf(m.Row.t); m.table == nil {
			if prune(m.Row.t).K != kErr {
				c.err(m.Row.TE.TP(), "write `migrate (row: SomeTable) { ... }`", "`migrate` changes the stored rows of a table, and %s is not a table", m.Row.t)
			}
		} else if o := first[m.table]; o != nil {
			c.d.add2(m.Pos, "the other is at", o.Pos, "put both into one `migrate`", "table `%s` already has a `migrate` on line %d", m.table.Name, o.Pos.Line)
		} else {
			first[m.table] = m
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
	}
}

// --- generated code ---

// declaredAt is where a declaration stands, for messages of the running program.
func (g *gen) declaredAt(p Pos) string { return g.prog.Files[p.File].Name + ":" + strconv.Itoa(p.Line) }

// schema declares the tables with everything that decides how stored rows are read: columns, types
// all the way down, `was`, `drop` and the migrates. Each declaration is one line of Go.
func (g *gen) schema(p *Program) {
	for _, s := range p.Structs {
		if s.Table {
			g.emit("func init() { declared.tables = append(declared.tables, &schemaTable{name: %q, was: %q, at: %q, cols: []schemaCol{%s}}) }",
				s.Name, s.Was, g.declaredAt(s.Pos), g.schemaCols(s.Fields))
		}
	}
	for _, d := range p.Drops {
		g.emit("func init() { declared.drops = append(declared.drops, schemaDrop{table: %q, col: %q, at: %q}) }", d.Table, d.Col, g.declaredAt(d.Pos))
	}
	for i, m := range p.Migrates {
		g.function(fmt.Sprintf("migrate_%d", i), m.fn)
		row, old, cols, call := "S_"+m.table.Name, "", "", ""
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
					if id, _ := f.X.(*Ident); id != nil && id.Sym == m.Row.sym && !slices.Contains(sets, strconv.Quote(f.Name)) {
						sets = append(sets, strconv.Quote(f.Name))
					}
				}
			}
			return true
		})
		g.emit("func init() { declared.migrates = append(declared.migrates, &schemaMigrate{table: %q, old: %q, hash: %q, at: %q, sets: []string{%s}, oldCols: []schemaCol{%s}, run: func(row any, old *jsonNode) { migrate_%d(row.(*%s)%s) }}) }",
			m.table.Name, old, m.hash, g.declaredAt(m.Pos), strings.Join(sets, ", "), cols, i, row, call)
	}
}

func (g *gen) schemaCols(fs []*Param) string {
	var cols []string
	for _, f := range fs {
		c := fmt.Sprintf("name: %q, typ: %q, line: %d", f.Name, g.schemaType(f.t), f.Pos.Line)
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
