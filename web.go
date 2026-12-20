package main

import (
	"fmt"
	"math"
	"math/big"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// Web services: tables (structs whose rows are stored), routes, rules for incoming values and
// escaped HTML. This file holds the syntax, the checks and the generated code; runtime/table.go
// and runtime/web.go do the work while the program runs.

// --- syntax ---

// RuleType is a type with a rule for values from outside: str(1..200), int(0..9), str("a" | "b").
type RuleType struct {
	sp
	Base     TypeExpr
	Min, Max string // numbers as written, "" if open
	Pattern  string
	Values   []string
	Format   string // date or datetime
}

// PartialType is `partial T`: any subset of the fields of T.
type PartialType struct {
	sp
	Of TypeExpr
}

func (t *RuleType) TP() Pos    { return t.pos }
func (t *PartialType) TP() Pos { return t.pos }

type RouteDecl struct {
	Pos    Pos
	Method string
	Path   string
	Params []*Param
	Status int // 0: 200, or 204 without a result
	Ret    TypeExpr
	Body   *Block
	fn     *FnDecl
	binds  []string // per parameter: path, body, field, call, req, query
}

// rule parses "(...)" after a type.
func (p *parser) rule(te TypeExpr) TypeExpr {
	p.expect("(", "")
	p.push(false)
	r := &RuleType{sp: sp{te.TP()}, Base: te}
	number := func() string {
		sign := ""
		if p.accept("-") {
			sign = "-"
		}
		if n := p.peek(); n.Kind == tInt || n.Kind == tFloat {
			p.next()
			return sign + n.Text
		}
		return ""
	}
	if f := p.peek(); f.Kind == tIdent && (f.Text == "date" || f.Text == "datetime") {
		r.Format = p.next().Text
	} else if p.peek().Kind == tStr {
		for {
			v := p.peek()
			if v.Kind != tStr {
				failAt(v.Pos, "", "expected a string, found %s", describe(v))
			}
			r.Values = append(r.Values, p.next().Text)
			if !p.accept("|") && !p.accept(",") {
				break
			}
		}
	} else {
		r.Min = number()
		if !p.at("..") {
			failAt(p.peek().Pos, "write for example str(1..200), int(0..), str(3..20, \"[a-z]+\"), str(\"a\" | \"b\") or str(date)", "expected `..` in the rule of a type")
		}
		p.lay.tight[p.idx()] = true
		p.next()
		r.Max = number()
		if p.accept(",") {
			if p.peek().Kind != tStr {
				failAt(p.peek().Pos, "", "expected a regular expression in quotes")
			}
			re := p.next()
			r.Pattern = re.Text
			if _, err := regexp.Compile(r.Pattern); err != nil {
				failAt(re.Pos, "patterns use Go's syntax, without look-ahead and back-references", "bad regular expression: %s", strings.TrimPrefix(err.Error(), "error parsing regexp: "))
			}
		}
	}
	p.expect(")", "after the rule")
	p.pop()
	return r
}

// --- declarations the compiler adds ---

// webPrelude is ordinary Zepto code that every web program gets.
const webPrelude = `
struct Request {
    method: str
    path: str
    url: str
    headers: {str: str}
    query: {str: str}
    body: str
    fn header(self, name: str) -> str? { return self.headers.get(name.lower()) }
    fn bearer(self) -> str {
        let h = self.headers.get("authorization", "")
        return if h[:7].lower() == "bearer " { h[7:].strip() } else { "" }
    }
    fn text(self) -> str { return self.body }
}
struct Response { body: str = "", status: int = 200, type: str = "text/plain; charset=utf-8", headers: {str: str} = {} }
fn redirect(url: str, status: int = 302) -> Response { return Response("", status, headers={"Location": url}) }
`

const datePrelude = `
struct Date {
    year: int
    month: int
    day: int
    fn str(self) -> str { return f"{self.year:04d}-{self.month:02d}-{self.day:02d}" }
}
fn parse_date(s: str) -> Date? {
    if len(s) != 10 or s[4] != "-" or s[7] != "-" or not (s[:4] + s[5:7] + s[8:]).isdigit() { return none }
    let y = int(s[:4])
    let m = int(s[5:7])
    let d = int(s[8:])
    if y < 1 or not 1 <= m <= 12 { return none }
    let leap = y % 4 == 0 and y % 100 != 0 or y % 400 == 0
    let days = [31, if leap { 29 } else { 28 }, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][m - 1]
    return if 1 <= d <= days { Date(y, m, d) } else { none }
}
`

func addPrelude(prog *Program, text string) {
	extra, d := parse(text)
	if d != nil {
		panic("prelude: " + d.Msg)
	}
	names := map[string]bool{}
	for _, f := range prog.Fns {
		names[f.Name] = true
	}
	for _, s := range prog.Structs {
		names[s.Name] = true
	}
	for _, f := range extra.Fns {
		f.Pos, f.Prelude = Pos{}, true
		if !names[f.Name] {
			prog.Fns = append(prog.Fns, f)
		}
	}
	for _, s := range extra.Structs {
		s.Pos = Pos{}
		for _, m := range s.Methods {
			m.Prelude = true
		}
		if !names[s.Name] {
			prog.Structs = append(prog.Structs, s)
		}
	}
}

func (p *Program) tables() bool {
	return slices.ContainsFunc(p.Structs, func(s *StructDecl) bool { return s.Table })
}

// --- checks ---

// rulesOnly reports rules where no value from outside arrives.
func (c *checker) typeOfRule(te *RuleType) *Type {
	t := prune(c.typ(te.Base))
	bad := func(m string) { c.err(te.pos, "", "%s", m) }
	switch t.K {
	case kStr:
	case kInt, kFloat, kBig, kList, kSet, kMap:
		if te.Pattern != "" || te.Values != nil || te.Format != "" {
			bad("only str can have a pattern, a format or a list of values")
		}
	case kErr:
	default:
		bad("a rule does not fit the type " + t.String())
	}
	if t.K != kFloat && strings.Contains(te.Min+te.Max, ".") {
		bad("the limits must be whole numbers")
	}
	for _, l := range []string{te.Min, te.Max} { // a limit is written into the generated code as a number of the type
		f, err := strconv.ParseFloat(l, 64)
		_, whole := new(big.Int).SetString(l, 0)
		switch {
		case l == "" || strings.Contains(l, ".") && t.K != kFloat:
		case t.K == kFloat && err != nil:
			bad("the limit " + l + " is too large for a float")
		case t.K == kFloat || whole && t.K == kBig:
		case err != nil && t.K != kBig: // 1e309
			bad("the limit " + l + " is too large")
		case !whole && (t.K == kBig || err != nil || f != math.Trunc(f)):
			bad("the limits must be whole numbers: write " + l + " without an exponent")
		case math.Abs(f) >= 1<<63:
			bad("the limit " + l + " is too large")
		}
	}
	return t
}

func tableOf(t *Type) *StructDecl {
	if t = prune(t); t.K == kStruct && t.Struct.Table {
		return t.Struct
	}
	return nil
}

// rowField returns the column at the root of an expression such as row.tags or row.grid[0], if its
// value can be changed in place.
func rowField(e Expr) *Field {
	for {
		switch x := e.(type) {
		case *Index:
			e = x.X
		case *Field:
			if x.X.Type() != nil && tableOf(x.X.Type()) != nil && x.goVar == nil {
				return x
			}
			e = x.X
		case *Unwrap:
			e = x.X
		default:
			return nil
		}
	}
}

// borrow marks a value that is only looked at where it is. If it is a part of a row, such as row.tags
// or row.parts[0], reading it then needs no copy; every other reading of such a part gives a copy.
func borrow(e Expr) {
	switch x := e.(type) {
	case *Field:
		x.borrowed = true
	case *Index:
		x.borrowed = true
	case *Unwrap:
		x.borrowed = true
	}
}

// unborrow takes back what borrow said: the value is read as a copy.
func unborrow(e Expr) {
	switch x := e.(type) {
	case *Field:
		x.borrowed = false
	case *Index:
		x.borrowed = false
	case *Unwrap:
		x.borrowed = false
	}
}

// carries reports whether a value of the type can hold something that can be changed in place.
func carries(t *Type) bool {
	if t = prune(t); t == nil {
		return false
	}
	switch t.K {
	case kTuple, kOpt:
		return slices.ContainsFunc(t.Args, carries)
	}
	return clonable(t)
}

// holdsParts reports whether what is inside a list, map, set or optional value can be changed in place.
func holdsParts(t *Type) bool {
	switch t = prune(t); t.K {
	case kList, kMap, kSet, kOpt:
		return carries(t.Args[len(t.Args)-1])
	}
	return false
}

var changing = map[string]bool{"append": true, "extend": true, "insert": true, "pop": true, "remove": true, "sort": true, "reverse": true,
	"clear": true, "setdefault": true, "update": true, "add": true, "discard": true}

// tableCall is Note.add(...), Note.get(id), Note.find(...) and so on.
func (c *checker) tableCall(e *Call, f *Field, t *Type) *Type {
	s := t.Struct
	table := "T_" + s.Name
	e.Impure = true
	c.prog.usesTables = true
	switch f.Name {
	case "add":
		e.Changes = true
		if c.bindArgs(e, s.Fields[1:], "`"+s.Name+".add`", nil) {
			e.emit = func(g *gen, a []string) string {
				return table + ".add(&S_" + s.Name + "{" + strings.Join(append([]string{"0"}, a...), ", ") + "})"
			}
		}
		return t
	case "get":
		if c.count(e, s.Name+".get", 1, 1) {
			c.checkTo(&e.Args[0], tyInt, "the id")
			e.argv = e.Args
			e.code(table + ".get($0)")
		}
		return optOf(t)
	case "find", "all", "count":
		e.freshList = f.Name == "all"
		if len(e.Args) > 0 {
			c.args(e)
			c.err(e.Args[0].P(), "write for example `"+s.Name+"."+f.Name+"(id=1)`; for other conditions use `[r for r in "+s.Name+" if ...]`", "`%s.%s` takes columns by name", s.Name, f.Name)
		}
		var names []string
		for _, n := range e.Named {
			i := slices.IndexFunc(s.Fields, func(q *Param) bool { return q.Name == n.Name })
			if i < 0 {
				c.err(n.Pos, "its columns are: "+strings.Join(fieldNames(s), ", "), "table `%s` has no column `%s`", s.Name, n.Name)
				continue
			}
			ct := s.Fields[i].t
			if !indexable(ct) {
				c.err(n.Pos, "use `[r for r in "+s.Name+" if ...]`", "a column of type %s cannot be searched this way", ct)
				continue
			}
			c.checkTo(&n.X, ct, "`"+n.Name+"`")
			names = append(names, strconv.Quote(n.Name))
			e.argv = append(e.argv, n.X)
		}
		e.emit = func(g *gen, a []string) string {
			return table + "." + f.Name + "([]string{" + strings.Join(names, ", ") + "}, " + strings.Join(append([]string{"nil"}, a...), ", ") + ")"
		}
		return map[string]*Type{"find": optOf(t), "all": listOf(t), "count": tyInt}[f.Name]
	}
	c.args(e)
	return c.err(f.NamePos, "a table has: add, get, find, all, count; a row has: delete", "table `%s` has no `%s`", s.Name, f.Name)
}

func fieldNames(s *StructDecl) (r []string) {
	for _, f := range s.Fields {
		r = append(r, f.Name)
	}
	return
}

func indexable(t *Type) bool {
	if t = prune(t); t.K == kOpt {
		t = prune(t.Args[0])
	}
	return hashable(t)
}

func (c *checker) routes() {
	if len(c.prog.Routes) == 0 {
		return
	}
	seen := map[string]Pos{}
	for _, r := range c.prog.Routes {
		c.route(r)
		shape := r.Method + " " + regexp.MustCompile(`\{[^}]*\}`).ReplaceAllString(r.Path, "{}")
		if q, ok := seen[shape]; ok {
			c.d.add2(r.Pos, "also declared at", q, "", "the same route is declared twice")
		}
		seen[shape] = r.Pos
	}
}

func (c *checker) route(r *RouteDecl) {
	if !slices.Contains([]string{"GET", "POST", "PUT", "PATCH", "DELETE"}, r.Method) {
		c.err(r.Pos, "", "the method must be GET, POST, PUT, PATCH or DELETE, not `%s`", r.Method)
	}
	inPath := map[string]bool{}
	for _, seg := range strings.Split(strings.TrimPrefix(r.Path, "/"), "/") {
		if strings.HasPrefix(seg, "{") && strings.HasSuffix(seg, "}") {
			inPath[seg[1:len(seg)-1]] = true
		} else if strings.ContainsAny(seg, "{}?#") {
			c.err(r.Pos, "a part of the path is either plain text or one `{name}`", "bad path `%s`", r.Path)
		}
	}
	if !strings.HasPrefix(r.Path, "/") {
		c.err(r.Pos, "", "a path starts with `/`")
	}
	used := map[string]bool{}
	for _, q := range r.Params {
		q.t = c.typ(q.TE)
		t := q.t
		inner := t
		if t.K == kOpt {
			inner = t.elem()
		}
		simple := inner.K == kInt || inner.K == kStr || inner.K == kBool || inner.K == kFloat || inner.K == kErr
		id, _ := q.Def.(*Ident)
		kind := "query"
		switch {
		case inPath[q.Name]:
			kind, used[q.Name] = "path", true
			if t.K != kInt && t.K != kStr && t.K != kErr {
				c.err(q.Pos, "", "a part of the path must be int or str, not %s", t)
			}
		case id != nil && id.Name == "body" && c.lookup("body") == nil:
			kind = "field"
			q.Def = nil
			c.readable(q, t)
		case id != nil && c.lookup(id.Name) != nil && c.lookup(id.Name).fn != nil:
			kind = "call"
			q.call, q.callFn = c.lookup(id.Name).Go, c.lookup(id.Name).fn
			f := c.lookup(id.Name).fn
			if len(f.Params) != 1 || prune(f.Params[0].t).K != kStruct || prune(f.Params[0].t).Struct.Name != "Request" {
				c.err(id.pos, "write `fn "+id.Name+"(req: Request) -> "+t.String()+"`", "`%s` must take one Request", id.Name)
			} else if !unify(f.t.Ret, t) {
				c.err(q.Pos, "", "`%s` should be %s, but `%s` returns %s", q.Name, t, id.Name, f.t.Ret)
			}
		case t.K == kStruct && t.Struct.Name == "Request":
			kind = "req"
		case q.Name == "body":
			kind = "body"
			c.readable(q, t)
		case simple:
			if q.Def != nil {
				c.checkTo(&q.Def, t, "the default value")
			}
		default:
			c.err(q.Pos, "name it `body` to read it from the JSON body, or write `= body` for one field of the body", "a query parameter cannot be %s", t)
		}
		r.binds = append(r.binds, kind)
	}
	for n := range inPath {
		if !used[n] {
			c.err(r.Pos, "add it to the parameters, for example `"+n+": int`", "the path has `{%s}`, but the route has no parameter `%s`", n, n)
		}
	}
	ret := tyVoid
	if r.Ret != nil {
		ret = c.typ(r.Ret)
	}
	if k := prune(ret); k.K != kVoid && k.K != kHtml && !(k.K == kStruct && k.Struct.Name == "Response") {
		if m := jsonable(ret, false, nil); m != "" {
			c.err(r.Ret.TP(), "", "%s", m)
		}
	}
	r.fn = &FnDecl{Pos: r.Pos, Name: r.Method + " " + r.Path, Params: r.Params, Body: r.Body, route: true}
	var ps []*Type
	for _, q := range r.Params {
		ps = append(ps, q.t)
	}
	r.fn.t = fnOf(ret, ps...)
	c.function(r.fn)
}

func (c *checker) readable(q *Param, t *Type) {
	if t.K == kPartial {
		t = prune(t.Args[0])
	}
	if s := tableOf(t); s != nil {
		c.err(q.Pos, "declare a struct with the fields a client may send", "a table row cannot be read from a request, because the client could set every column")
		return
	}
	if m := jsonable(t, true, nil); m != "" {
		c.err(q.Pos, "", "%s", m)
	}
}

// partialField is body.title for body: partial T: an optional.
func (c *checker) partialField(e *Field, t *Type) *Type {
	s := prune(t.Args[0]).Struct
	for _, f := range s.Fields {
		if f.Name == e.Name {
			e.partial = f.t
			if prune(f.t).K == kOpt {
				return f.t
			}
			return optOf(f.t)
		}
	}
	return c.err(e.NamePos, "its fields are: "+strings.Join(fieldNames(s), ", "), "struct `%s` has no field `%s`", s.Name, e.Name)
}

func (c *checker) partialMethod(e *Call, f *Field, t *Type) *Type {
	s := prune(t.Args[0]).Struct
	e.argv = append([]Expr{f.X}, e.Args...)
	switch f.Name {
	case "has":
		if c.count(e, "has", 1, 1) {
			c.checkTo(&e.argv[1], tyStr, "the field name")
			if l, ok := e.argv[1].(*StrLit); ok && !slices.Contains(fieldNames(s), l.V) {
				c.err(l.pos, "its fields are: "+strings.Join(fieldNames(s), ", "), "struct `%s` has no field `%s`", s.Name, l.V)
			}
			e.code("$0.has[$1]")
		}
		return tyBool
	case "apply":
		if !c.count(e, "apply", 1, 1) {
			return tyVoid
		}
		to := c.check(e.argv[1], nil)
		if to.K != kStruct {
			if to.K != kErr {
				c.err(e.Args[0].P(), "", "`apply` needs a row or a struct, not %s", to)
			}
			return tyVoid
		}
		e.Changes = to.Struct.Table
		type pair struct {
			name string
			conv bool
		}
		var ps []pair
		for _, a := range s.Fields {
			i := slices.IndexFunc(to.Struct.Fields, func(b *Param) bool { return b.Name == a.Name })
			if i < 0 {
				c.err(e.pos, "set the fields one by one with `if body.has(...)`", "`%s` has no field `%s`", to, a.Name)
				return tyVoid
			}
			at, bt := prune(a.t), prune(to.Struct.Fields[i].t)
			wraps := bt.K == kOpt && at.K != kOpt
			if wraps && !unify(bt.Args[0], at) || !wraps && !unify(at, bt) {
				c.err(e.pos, "set this field yourself", "field `%s` is %s in `%s`, but %s in `%s`", a.Name, at, s.Name, bt, to)
				return tyVoid
			}
			ps = append(ps, pair{a.Name, wraps})
		}
		e.emit = func(g *gen, a []string) string {
			p, row := g.tmp(), g.tmp()
			g.emit("%s, %s := %s, %s", p, row, a[0], a[1])
			if to.Struct.Table {
				g.emit("T_%s.before(%s)", to.Struct.Name, row)
			}
			for _, q := range ps {
				v := p + ".v.F_" + q.name
				if q.conv {
					v = "some(" + v + ")"
				}
				g.emit("if %s.has[%q] { %s.F_%s = %s }", p, q.name, row, q.name, v)
			}
			if to.Struct.Table {
				g.emit("T_%s.after(%s)", to.Struct.Name, row)
			}
			return ""
		}
		return tyVoid
	}
	c.args(e)
	return c.err(f.NamePos, "it has: has, apply, and the fields of `"+s.Name+"`", "a partial value has no method `%s`", f.Name)
}

// --- html"..." ---

var (
	urlAttr  = regexp.MustCompile(`(?i)\b(href|src|action|formaction|poster|cite)\s*=\s*["']$`)
	bareAttr = regexp.MustCompile(`=\s*$`)
	inTag    = regexp.MustCompile(`<[a-zA-Z!/][^<>]*$`)
	onAttr   = regexp.MustCompile(`(?i)\s(on\w+|style)\s*=\s*("[^"]*|'[^']*)$`)
)

// html checks where values are put into a page, so that escaping them is enough.
func (c *checker) html(e *FStr) *Type {
	c.fstr(e.Parts)
	text := ""
	for _, q := range e.Parts {
		if q.X == nil {
			text += q.Lit
			continue
		}
		t := prune(q.X.Type())
		pos := q.X.P()
		low := strings.ToLower(text)
		tag := inTag.FindString(text)
		switch {
		case strings.LastIndex(low, "<script") > strings.LastIndex(low, "</script"), strings.LastIndex(low, "<style") > strings.LastIndex(low, "</style"):
			c.err(pos, "put the value into a `data-...` attribute and read it from there", "values cannot be inserted into a script or style")
		case tag != "" && onAttr.MatchString(tag):
			c.err(pos, "put the value into a `data-...` attribute and read it from there", "values cannot be inserted into script and style attributes")
		case tag != "" && bareAttr.MatchString(text):
			c.err(pos, "write `=\"{...}\"`", "an attribute value needs quotes")
		case urlAttr.MatchString(text):
			q.url = true
		}
		if t.K == kHtml && tag != "" {
			c.err(pos, "", "Html cannot be inserted into a tag")
		}
		text += "x"
	}
	return tyHtml
}

// --- generated code ---

func (g *gen) tableDecl(s *StructDecl) {
	row := "S_" + s.Name
	var cols []string
	deep := false
	for _, f := range s.Fields {
		if indexable(f.t) {
			cols = append(cols, fmt.Sprintf("{%q, %v, func(r *%s) any { return r.F_%s }}", f.Name, f.Unique, row, f.Name))
		}
		deep = deep || g.clone(f.t) != ""
	}
	g.emit("var T_%s = &Table[%s]{name: %q, cols: []column[%s]{%s}, id: func(r *%s) *int { return &r.F_id }, copy: func(r *%s) %s {",
		s.Name, row, s.Name, row, strings.Join(cols, ", "), row, row, row)
	g.emit("c := *r")
	for _, f := range s.Fields {
		if cl := g.clone(f.t); cl != "" {
			g.emit("c.F_%s = %s(r.F_%s)", f.Name, cl, f.Name)
		}
	}
	g.emit("return c }, write: %s, read: %s}", g.toJSON(s.t), g.fromJSON(s.t))
	g.emit("func init() { tables = append(tables, T_%s) }", s.Name)
}

// clone returns Go code of a function that copies a value deeply, or "" if it cannot change.
func (g *gen) clone(t *Type) string {
	t = prune(t)
	switch t.K {
	case kList:
		if f := g.clone(t.Args[0]); f != "" {
			return "func(l " + g.typ(t) + ") " + g.typ(t) + " { return goListMap(l.a, " + f + ") }"
		}
		return "(" + g.typ(t) + ").copy"
	case kMap:
		if f := g.clone(t.Args[1]); f != "" {
			return "func(m " + g.typ(t) + ") " + g.typ(t) + " { r := m.copy(); for i := range r.es { if !r.es[i].dead { r.es[i].v = " + f + "(r.es[i].v) } }; return r }"
		}
		return "(" + g.typ(t) + ").copy"
	case kSet:
		return "(" + g.typ(t) + ").copy"
	case kOpt:
		if f := g.clone(t.Args[0]); f != "" {
			return "func(o " + g.typ(t) + ") " + g.typ(t) + " { if o.ok { o.v = " + f + "(o.v) }; return o }"
		}
	case kTuple: // a tuple cannot change, but what is in it can
		body := ""
		for i, a := range t.Args {
			if f := g.clone(a); f != "" {
				body += fmt.Sprintf("t.F%d = %s(t.F%d); ", i, f, i)
			}
		}
		if body != "" {
			return "func(t " + g.typ(t) + ") " + g.typ(t) + " { " + body + "return t }"
		}
	case kStruct:
		name := "clone_" + t.Struct.Name
		if !t.Struct.Table {
			g.once(name, func() {
				g.emit("func %s(x *S_%s) *S_%s { c := *x", name, t.Struct.Name, t.Struct.Name)
				for _, f := range t.Struct.Fields {
					if cl := g.clone(f.t); cl != "" {
						g.emit("c.F_%s = %s(x.F_%s)", f.Name, cl, f.Name)
					}
				}
				g.emit("return &c }")
			})
			return name
		}
	}
	return ""
}

// rules writes checks of a value against the rules in its type. fail is Go code of a function that
// takes the text of the problem.
func (g *gen) rules(te TypeExpr, t *Type, x, fail string) {
	t = prune(t)
	switch te := te.(type) {
	case *NameType: // type Role = str("admin" | "member"): the rule belongs to every value of the type
		if a := g.alias(te); a != nil {
			g.rules(a, t, x, fail)
		}
	case *RuleType:
		g.rules(te.Base, t, x, fail)
		num := func(s, open string) string {
			if s == "" {
				return open
			}
			return s
		}
		switch {
		case te.Values != nil:
			var vs []string
			for _, v := range te.Values {
				vs = append(vs, strconv.Quote(v))
			}
			g.emit("if m := ruleOneOf(%s, %s); m != \"\" { %s(m) }", x, strings.Join(vs, ", "), fail)
		case te.Format != "":
			g.emit("if !isTime(%s, %q) { %s(%q) }", x, te.Format, fail, map[string]string{"date": "must be a date like 2026-05-01", "datetime": "must be a time like 2026-05-01T12:30"}[te.Format])
		case t.K == kStr:
			g.emit("if m := ruleSize(utf8len(%s), %s, %s, \"character\"); m != \"\" { %s(m) }", x, num(te.Min, "0"), num(te.Max, "-1"), fail)
			if te.Pattern != "" {
				re := g.tmp()
				pat := te.Pattern
				g.queue = append(g.queue, func() { g.emit("var re_%s = compilePattern(%q)", re, pat) })
				g.emit("if !re_%s.MatchString(%s) { %s(%q) }", re, x, fail, "must match "+pat)
			}
		case t.K == kInt || t.K == kFloat:
			typ := g.typ(t)
			lo, hi := "nil", "nil"
			if te.Min != "" {
				lo = "addr(" + typ + "(" + te.Min + "))"
			}
			if te.Max != "" {
				hi = "addr(" + typ + "(" + te.Max + "))"
			}
			g.emit("if m := ruleRange[%s](%s, %s, %s); m != \"\" { %s(m) }", typ, x, lo, hi, fail)
		case t.K == kBig:
			lo, hi := "nil", "nil"
			if te.Min != "" {
				lo = "bigLit(" + strconv.Quote(te.Min) + ")"
			}
			if te.Max != "" {
				hi = "bigLit(" + strconv.Quote(te.Max) + ")"
			}
			g.emit("if m := ruleBig(%s, %s, %s); m != \"\" { %s(m) }", x, lo, hi, fail)
		default:
			g.emit("if m := ruleSize(%s.len(), %s, %s, \"element\"); m != \"\" { %s(m) }", x, num(te.Min, "0"), num(te.Max, "-1"), fail)
		}
	case *GenType:
		if !g.hasRule(te) {
			return
		}
		switch t.K {
		case kOpt:
			g.emit("if %s.ok {", x)
			g.rules(te.Args[0], t.Args[0], x+".v", fail)
			g.emit("}")
		case kList:
			i := g.tmp()
			g.emit("for %s := range %s.a {", i, x)
			g.rules(te.Args[0], t.Args[0], x+".a["+i+"]", "func(m string) { "+fail+"(atIndex("+i+", m)) }")
			g.emit("}")
		case kMap:
			k := g.tmp()
			g.emit("for %s := %s.iter(); %s.next(); {", k, x, k)
			g.rules(te.Args[0], t.Args[0], k+".k", fail)
			g.rules(te.Args[1], t.Args[1], k+".v", fail)
			g.emit("}")
		}
	}
}

func (g *gen) hasRule(te TypeExpr) bool {
	switch te := te.(type) {
	case *RuleType:
		return true
	case *GenType:
		return slices.ContainsFunc(te.Args, g.hasRule)
	case *NameType:
		if a := g.alias(te); a != nil {
			return g.hasRule(a)
		}
	}
	return false
}

// alias returns what a name stands for that is declared as `type Name = ...`, or nil.
func (g *gen) alias(te *NameType) TypeExpr {
	for _, d := range g.prog.Types {
		if d.Name == te.Name {
			return d.TE
		}
	}
	return nil
}

func (g *gen) fromPartial(t *Type) string {
	s := prune(t.Args[0]).Struct
	name := "partialOf_" + s.Name
	g.once(name, func() {
		g.emit("func %s(n *jsonNode) %s { n.want('{', \"an object\"); p := &Partial[*S_%s]{v: &S_%s{}, has: map[string]bool{}}", name, g.typ(t), s.Name, s.Name)
		for _, f := range s.Fields {
			g.emit("if c := n.field(%q); c != nil { p.has[%q] = true; p.v.F_%s = %s(c)", f.Name, f.Name, f.Name, g.fromJSON(f.t))
			g.rules(f.TE, f.t, "p.v.F_"+f.Name, "c.broken")
			g.emit("}")
		}
		g.emit("return p }")
	})
	return name
}

func (g *gen) routes(rs []*RouteDecl) {
	var list []string
	global, constant := globalsOf(g.prog)
	for i, r := range rs {
		g.function(fmt.Sprintf("route_%d", i), r.fn)
		g.emit("func bind_%d(q *webRequest) *webAnswer {", i)
		var as []string
		for j, p := range r.Params {
			v := fmt.Sprintf("p%d", j)
			as = append(as, v)
			typ := g.typ(p.t)
			t := prune(p.t)
			fail := fmt.Sprintf("badParam(%q)", p.Name)
			switch r.binds[j] {
			case "path":
				if t.K == kInt {
					g.emit("%s := q.pathInt(%q)", v, p.Name)
				} else {
					g.emit("%s := q.vars[%q]", v, p.Name)
				}
				g.rules(p.TE, p.t, v, fail)
			case "req":
				g.emit("q.checkSize(); %s := q.request()", v)
			case "call":
				g.emit("q.inside = true; %s := %s(q.request()); q.inside = false", v, p.call)
			case "body":
				switch t.K {
				case kStr:
					g.emit("q.checkSize(); %s := q.body", v)
				case kPartial:
					g.emit("%s := %s(q.json())", v, g.fromPartial(t))
				default:
					g.emit("%s := %s(q.json())", v, g.fromJSON(t))
				}
				if t.K != kPartial {
					g.rules(p.TE, p.t, v, fail)
				}
			case "field":
				g.emit("var %s %s; if c := q.object().field(%q); c != nil { %s = %s(c)", v, typ, p.Name, v, g.fromJSON(t))
				g.rules(p.TE, p.t, v, "c.broken")
				g.emit("} else {")
				if t.K != kOpt {
					g.emit("q.object().missing(%q)", p.Name)
				}
				g.emit("}")
			default:
				inner := t
				if t.K == kOpt {
					inner = t.elem()
				}
				read := map[Kind]string{kInt: "queryInt", kStr: "queryStr", kBool: "queryBool", kFloat: "queryFloat"}[inner.K]
				g.emit("var %s %s; if s, ok := q.param(%q); ok {", v, typ, p.Name)
				if t.K == kOpt {
					g.emit("%s = some(%s(%q, s))", v, read, p.Name)
				} else {
					g.emit("%s = %s(%q, s)", v, read, p.Name)
				}
				g.rules(p.TE, p.t, v, fail)
				g.emit("} else {")
				if p.Def != nil {
					g.emit("%s = %s", v, g.expr(p.Def))
				} else if t.K != kOpt {
					g.emit("missingParam(%q)", p.Name)
				}
				g.emit("}")
			}
			g.emit("_ = %s", v)
		}
		g.emit("q.inside = true")
		call := fmt.Sprintf("route_%d(%s)", i, strings.Join(as, ", "))
		ret := prune(r.fn.t.Ret)
		status := r.Status
		if status == 0 {
			status = 200
			if ret.K == kVoid {
				status = 204
			}
		}
		switch {
		case ret.K == kVoid:
			g.emit("%s; return &webAnswer{status: %d}", call, status)
		case ret.K == kHtml:
			g.emit("return &webAnswer{status: %d, kind: \"text/html; charset=utf-8\", body: string(%s)}", status, call)
		case ret.K == kStr:
			g.emit("return &webAnswer{status: %d, kind: \"text/plain; charset=utf-8\", body: %s}", status, call)
		case ret.K == kStruct && ret.Struct.Name == "Response":
			g.emit("r := %s; return &webAnswer{status: r.F_status, kind: r.F_type, body: r.F_body, headers: r.F_headers}", call)
		default:
			g.emit("return &webAnswer{status: %d, kind: \"application/json\", body: writeJSON(%s, %s, 0)}", status, call, g.toJSON(ret))
		}
		g.emit("}")
		list = append(list, fmt.Sprintf("{%q, splitPath(%q), bind_%d, %v}", r.Method, r.Path, i, readOnly(r, global, constant)))
	}
	g.emit("func init() { routes = []route{%s}", strings.Join(list, ", "))
	g.emit("makeRequest = func(m, p, u string, h, v *Map[string, string], b string) any { return &S_Request{m, p, u, h, v, b} } }")
	g.emit("func (q *webRequest) request() *S_Request { return q.asRequest().(*S_Request) }")
}

func (g *gen) htmlCode(e *FStr) string {
	// the pieces are generated like an f-string, then everything but Html is escaped
	var xs []Expr
	for _, q := range e.Parts {
		if q.X != nil {
			xs = append(xs, &FStr{node: node{e.pos, tyStr}, Parts: []*FmtPart{q}})
		}
	}
	for i, q := range xs {
		p := q.(*FStr).Parts[0]
		if t := prune(p.X.Type()); t.K == kHtml || t.K == kList && prune(t.Args[0]).K == kHtml {
			xs[i] = p.X
		}
	}
	a := g.exprs(xs...)
	var out []string
	i := 0
	for _, q := range e.Parts {
		if q.X == nil {
			out = append(out, strconv.Quote(q.Lit))
			continue
		}
		v := a[i]
		i++
		switch t := prune(q.X.Type()); {
		case t.K == kHtml:
			out = append(out, "string("+v+")")
		case t.K == kList && prune(t.Args[0]).K == kHtml:
			out = append(out, "joinHtml("+v+")")
		case q.url:
			out = append(out, "escapeURL("+v+")")
		default:
			out = append(out, "escapeHTML("+v+")")
		}
	}
	if len(out) == 0 {
		return `Html("")`
	}
	return "Html(" + strings.Join(out, " + ") + ")"
}
