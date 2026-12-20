package main

import (
	"cmp"
	"fmt"
	"maps"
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
	events bool // the result is Events: the answer is sent bit by bit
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

// EveryDecl is `every SECONDS { ... }`: work on a schedule while serve runs.
type EveryDecl struct {
	Pos    Pos
	X      Expr // the period in seconds, computed once at the start of serve
	Body   *Block
	fn     *FnDecl
	period *FnDecl
}

// atEvery: at the top level no line could start with `every` before 0.2, so the word is free there.
func (p *parser) atEvery() bool {
	t := p.peek()
	return t.Kind == tIdent && t.Text == "every" && p.after(1).Kind != tNL && p.after(1).Kind != tEOF && !p.after(1).is("=")
}

func (p *parser) everyDecl() *EveryDecl {
	d := &EveryDecl{Pos: p.next().Pos}
	if p.at("{") {
		failAt(p.peek().Pos, "write for example `every 3600 { ... }` for once an hour", "expected the number of seconds after `every`")
	}
	d.X = p.expr()
	if !p.at("{") {
		failAt(p.peek().Pos, "write for example `every 3600 { ... }` for once an hour", "expected `{` after the seconds of `every`, found %s", describe(p.peek()))
	}
	d.Body = p.block("fn")
	return d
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

// fetchPrelude gives fetch its named arguments and their defaults.
const fetchPrelude = `
fn fetch(url: str, method: str = "GET", body: str = "", headers: {str: str} = {}, timeout: float = 10.0) -> Response {
    return __fetch(url, method, body, headers, timeout)
}
fn fake_fetch(prefix: str, response: Response) {
    __fake_fetch(prefix, response.body, response.status, response.type, response.headers)
}
`

// servicePrelude adds what a program needs for fetch. Programs that do not mention it get nothing,
// so their code stays as it was.
func servicePrelude(prog *Program) {
	if prog.uses("fetch", "fake_fetch") {
		addPrelude(prog, webPrelude)
		addPrelude(prog, fetchPrelude)
	}
	if len(prog.Everys) > 0 {
		addPrelude(prog, webPrelude)
	}
	if prog.uses("cookie", "set_cookie") {
		addMethods(prog, cookiePrelude)
	}
	if prog.uses("Upload") {
		addPrelude(prog, webPrelude)
		addPrelude(prog, uploadPrelude)
	}
}

// cookiePrelude adds methods to Request and Response, for programs that mention cookies.
const cookiePrelude = `
struct Request {
    fn cookie(self, name: str) -> str? { return __cookie(self.headers, name) }
}
struct Response {
    fn set_cookie(self, name: str, value: str, max_age: int? = none) { __set_cookie(self.headers, name, value, max_age) }
}
`

// uploadPrelude is the type of a file sent in a multipart form.
const uploadPrelude = `
struct Upload { filename: str, type: str, data: str }
`

// addMethods adds the methods of the structs in text to the structs of the prelude with these names.
func addMethods(prog *Program, text string) {
	extra, d := parse(text)
	if d != nil {
		panic("prelude: " + d.Msg)
	}
	for _, e := range extra.Structs {
		for _, s := range prog.Structs {
			if s.Name != e.Name || s.Pos != (Pos{}) { // the program's own struct of that name keeps its methods
				continue
			}
			for _, m := range e.Methods {
				if !slices.ContainsFunc(s.Methods, func(o *FnDecl) bool { return o.Name == m.Name }) {
					m.Pos, m.Prelude = Pos{}, true
					s.Methods = append(s.Methods, m)
				}
			}
		}
	}
}

// isUpload tells the Upload of the prelude from a struct of the program with that name.
func isUpload(t *Type) bool {
	t = prune(t)
	return t.K == kStruct && t.Struct.Name == "Upload" && t.Struct.Pos == (Pos{})
}

// Built-in functions of services that are not called by name in programs: the prelude wraps them.
func init() {
	builtinNames = append(builtinNames, "send", "sleep", "__fetch", "__fake_fetch", "__cookie", "__set_cookie")
}

// serviceBuiltin checks the built-in functions of this file; ok is false for other names.
func (c *checker) serviceBuiltin(e *Call, name string) (t *Type, ok bool) {
	switch name {
	case "send":
		if !c.count(e, name, 1, 1, "event") {
			return tyVoid, true
		}
		if !slices.ContainsFunc(c.prog.Routes, c.sends) {
			c.err(e.pos, "declare one: `route GET \"/live\" () -> Events { ... }`", "`send` works only in a route with the result `Events`, and the program has none")
		}
		t := prune(c.check(e.Args[0], nil))
		if bad := jsonable(t, false, nil); t.K == kVoid || bad != "" {
			c.err(e.Args[0].P(), "", "%s", cmp.Or(bad, "this expression has no value"))
		}
		event := Expr(&StrLit{node{t: tyStr}, ""})
		if n := e.named("event"); n != nil {
			c.checkTo(&n.X, tyStr, "`event`")
			event = n.X
		}
		e.argv = []Expr{e.Args[0], event}
		e.emit = func(g *gen, a []string) string {
			if t := prune(e.Args[0].Type()); t.K != kStr && t.K != kHtml {
				a[0] = "writeJSON(" + a[0] + ", " + g.toJSON(t) + ", 0)"
			}
			return "send_(string(" + a[0] + "), " + a[1] + ")"
		}
		c.releases(e)
		return tyVoid, true
	case "sleep":
		if c.count(e, name, 1, 1) {
			c.checkTo(&e.Args[0], tyFloat, "the seconds")
			e.argv = e.Args
			e.code("sleep_($0)")
			c.releases(e)
		}
		return tyVoid, true
	case "__fetch":
		resp := c.types["Response"]
		if !c.count(e, name, 5, 5) || resp == nil {
			return tyErr, true
		}
		for i, at := range []*Type{tyStr, tyStr, tyStr, mapOf(tyStr, tyStr), tyFloat} {
			c.checkTo(&e.Args[i], at, "an argument of `fetch`")
		}
		e.argv = e.Args
		e.emit = func(g *gen, a []string) string {
			g.once("fetchAnswer", func() {
				g.emit("func fetchAnswer(a *webAnswer) *S_Response { return &S_Response{F_body: a.body, F_status: a.status, F_type: a.kind, F_headers: a.headers} }")
			})
			return "fetchAnswer(fetch_(" + strings.Join(a, ", ") + "))"
		}
		c.releases(e)
		return resp, true
	case "__cookie", "__set_cookie":
		ts := []*Type{mapOf(tyStr, tyStr), tyStr, tyStr, optOf(tyInt)}
		if name == "__cookie" {
			ts = ts[:2]
		}
		if c.count(e, name, len(ts), len(ts)) {
			for i, at := range ts {
				c.checkTo(&e.Args[i], at, "an argument of `"+name[2:]+"`")
			}
			e.Impure = name == "__set_cookie"
			e.argv = e.Args
			e.emit = func(g *gen, a []string) string { return name[2:] + "_(" + strings.Join(a, ", ") + ")" }
		}
		if name == "__cookie" {
			return optOf(tyStr), true
		}
		return tyVoid, true
	case "__fake_fetch":
		if c.count(e, name, 5, 5) {
			for i, at := range []*Type{tyStr, tyStr, tyInt, tyStr, mapOf(tyStr, tyStr)} {
				c.checkTo(&e.Args[i], at, "an argument of `fake_fetch`")
			}
			e.Impure = true
			e.argv = e.Args
			e.code("fake_fetch_($0, $1, $2, $3, $4)")
		}
		return tyVoid, true
	}
	return nil, false
}

// releases marks a call during which a route may give up the lock (fetch, hashing a password): the
// route is then never one of those that only read and run side by side, so the lock it gives up is
// the one that lets it run alone.
func (c *checker) releases(e *Call) {
	e.Impure, e.Changes = true, true
	if emit := e.emit; emit != nil {
		e.emit = func(g *gen, a []string) string {
			g.once("releasing", func() { g.emit("func init() { releasing = true }") })
			return emit(g, a)
		}
	}
}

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
	for _, l := range prog.Lets { // a program's own `let fetch = ...` keeps the name
		names[l.Pat.Name] = true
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
	for _, d := range c.prog.Everys {
		ret := &ReturnStmt{sp{d.X.P()}, d.X}
		d.period = &FnDecl{Pos: d.Pos, Name: "every", Body: &Block{Pos: d.X.P(), End: d.X.P(), Stmts: []Stmt{ret}}}
		d.period.t = fnOf(tyFloat)
		saved := c.fn
		c.fn = &fnCtx{ret: tyFloat}
		c.push()
		c.checkTo(&ret.X, tyFloat, "the seconds of `every`")
		c.pop()
		c.fn = saved
		d.fn = &FnDecl{Pos: d.Pos, Name: "every", Body: d.Body, route: true}
		d.fn.t = fnOf(tyVoid)
		c.function(d.fn)
	}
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

// sends tells a route with the result Events, which sends its answer with `send`. A program may have a type of
// its own with that name.
func (c *checker) sends(r *RouteDecl) bool {
	n, ok := r.Ret.(*NameType)
	return ok && n.Name == "Events" && c.types["Events"] == nil && c.aliases["Events"] == nil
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
	for i, q := range r.Params {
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
			if c.fill(r, i, id.pos, inPath, used) && !unify(q.callFn.t.Ret, t) {
				c.err(q.Pos, "", "`%s` should be %s, but `%s` returns %s", q.Name, t, id.Name, q.callFn.t.Ret)
			}
		case isRequest(t):
			kind = "req"
		case isUpload(inner):
			kind = "upload"
			if q.Def != nil {
				c.err(q.Pos, "write `"+q.Name+": Upload?` for a file that may be left out", "a file has no default")
			}
		case q.Name == "body":
			kind = "body"
			c.readable(q, t)
		case c.calledInRoute(r, q, inPath, simple):
			for n := range inPath { // the function may be meant to use them
				used[n] = true
			}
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
	if r.events = c.sends(r); r.events {
		if r.Status != 0 {
			c.err(r.Pos, "leave out the status", "a route that sends events always answers with 200")
		}
	} else if r.Ret != nil {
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

// routeArg is what fills one parameter of a function that computes a route parameter: the request, an
// earlier parameter of the route, a part of the path, or the default value.
type routeArg struct {
	p    *Param // of the function
	kind string // req, param, path or default
	x    Expr   // param: the value, converted to the type of p
}

func isRequest(t *Type) bool {
	t = prune(t)
	return t.K == kStruct && t.Struct.Name == "Request"
}

// fits reports whether a value of one type can be given where the other is expected (see conv).
func fits(from, to *Type) bool {
	from, to = prune(from), prune(to)
	switch {
	case from.K == kInt && (to.K == kFloat || to.K == kBig):
		return true
	case to.K == kOpt && from.K != kOpt:
		return fits(from, to.Args[0])
	}
	return unify(from, to)
}

// fill finds a value for each parameter of the function that computes parameter i of the route: a
// Request by its type, everything else by its name, first from the parameters to the left, then from
// the path. Nothing to the right is used: it is read only after the function has returned.
func (c *checker) fill(r *RouteDecl, i int, pos Pos, inPath, used map[string]bool) bool {
	q := r.Params[i]
	ok := true
	for _, p := range q.callFn.Params {
		t := prune(p.t)
		left := slices.IndexFunc(r.Params[:i], func(o *Param) bool { return o.Name == p.Name })
		a := &routeArg{p: p}
		switch {
		case isRequest(t):
			a.kind = "req"
		case left >= 0:
			a.kind = "param"
			from := r.Params[left].t
			a.x = &Raw{node: node{pos: pos, t: from}, Code: fmt.Sprintf("p%d", left)}
			if ok = fits(from, t) && ok; !fits(from, t) {
				c.err(pos, "a parameter is filled by its name: give one of the two another name or type",
					"parameter `%s` of `%s` is %s, but `%s` of the route is %s", p.Name, q.callFn.Name, t, p.Name, from)
			} else {
				c.conv(&a.x, t, "`"+p.Name+"`")
			}
		case inPath[p.Name]:
			a.kind, used[p.Name] = "path", true
			if t.K != kInt && t.K != kStr && t.K != kErr {
				ok = false
				c.err(pos, "", "parameter `%s` of `%s` is a part of the path, so it must be int or str, not %s", p.Name, q.callFn.Name, t)
			}
		case p.Def != nil:
			a.kind = "default"
		default:
			ok = false
			for n := range inPath { // one message is enough if a part of the path is what is missing
				used[n] = true
			}
			c.err(pos, c.unfilled(r, i, p, inPath), "nothing fills parameter `%s` of `%s`", p.Name, q.callFn.Name)
		}
		q.args = append(q.args, a)
	}
	return ok
}

// calledInRoute reports `= own_poll(me, id)`, which is meant as `= own_poll`, and names of functions that
// do not exist. A call that gives an ordinary default value, such as `= first_page()`, is fine.
func (c *checker) calledInRoute(r *RouteDecl, q *Param, inPath map[string]bool, simple bool) bool {
	if id, ok := q.Def.(*Ident); ok && !simple && c.lookup(id.Name) == nil {
		return c.check(q.Def, nil).K == kErr
	}
	call, ok := q.Def.(*Call)
	if !ok {
		return false
	}
	id, ok := call.Fn.(*Ident)
	if !ok || c.lookup(id.Name) == nil || c.lookup(id.Name).fn == nil {
		return false
	}
	if simple && !slices.ContainsFunc(call.Args, func(a Expr) bool { // a name that only the route has
		n, ok := a.(*Ident)
		return ok && c.lookup(n.Name) == nil && (inPath[n.Name] || slices.ContainsFunc(r.Params, func(o *Param) bool { return o.Name == n.Name }))
	}) {
		return false
	}
	c.err(id.pos, "write `"+q.Name+": "+q.t.String()+" = "+id.Name+"`: its parameters are filled by their names", "the function that computes `%s` is named here, not called", q.Name)
	return true
}

// unfilled says what could fill parameter p of the function that computes parameter i of the route.
func (c *checker) unfilled(r *RouteDecl, i int, p *Param, inPath map[string]bool) string {
	name := r.Params[i].Name
	if slices.ContainsFunc(r.Params[i+1:], func(o *Param) bool { return o.Name == p.Name }) {
		return "parameters are filled from left to right: move `" + p.Name + "` to the left of `" + name + "`"
	}
	if p.Name == name {
		return "`" + name + "` is what `" + r.Params[i].callFn.Name + "` computes: give the parameter of the function another name"
	}
	var same []string // what is there with the type of the parameter
	for _, o := range r.Params[:i] {
		if o.t.String() == p.t.String() {
			same = append(same, "`"+o.Name+"`")
		}
	}
	for _, n := range slices.Sorted(maps.Keys(inPath)) {
		if k := prune(p.t).K; (k == kInt || k == kStr) && !slices.Contains(same, "`"+n+"`") {
			same = append(same, "`"+n+"`")
		}
	}
	if len(same) == 1 {
		return "it is filled by its name, and " + same[0] + " has its type: give both the same name"
	}
	how := p.t.String()
	if k := prune(p.t).K; p.Name != "body" && (k == kStruct || k == kList || k == kMap || k == kSet || k == kEnum || k == kTuple) {
		how += " = some_function"
	}
	help := "it is filled by its name: add `" + p.Name + ": " + how + "` to the route, to the left of `" + name + "`"
	if len(same) > 1 {
		help += ", or use a name that is there: " + strings.Join(same, ", ")
	}
	return help
}

// readsBody reports whether a function may look at the body of the request. It then needs the whole
// body: a body that is too large is answered with 413 before the function is called.
func readsBody(f *FnDecl) (yes bool) {
	seen := map[*FnDecl]bool{}
	var fn func(f *FnDecl)
	fn = func(f *FnDecl) {
		if f == nil || seen[f] {
			return
		}
		seen[f] = true
		visit(f.Body, func(n any) bool {
			switch n := n.(type) {
			case *Ident:
				if n.Sym != nil {
					fn(n.Sym.fn)
				}
			case *Call:
				fn(n.method)
			case *Field:
				yes = yes || n.Name == "body" && n.X.Type() != nil && isRequest(n.X.Type())
			}
			return !yes
		})
	}
	fn(f)
	return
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

// --- generated code ---

func (g *gen) tableDecl(s *StructDecl) {
	row := "S_" + s.Name
	var cols []string
	deep := false
	for _, f := range s.Fields {
		if indexable(f.t) {
			show := "nil"
			if k := prune(f.t).K; (k == kEnum || k == kOpt || k == kTuple) && (f.Unique || slices.ContainsFunc(s.Uniques, func(u *UniqueDecl) bool {
				return slices.ContainsFunc(u.Cols, func(c *Ident) bool { return c.Name == f.Name })
			})) {
				show = fmt.Sprintf("func(r *%s) string { return %s(r.F_%s) }", row, g.show(f.t), f.Name)
			}
			cols = append(cols, fmt.Sprintf("{%q, %v, func(r *%s) any { return r.F_%s }, %s}", f.Name, f.Unique, row, f.Name, show))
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
	g.emit("return c }, write: %s, read: %s, together: [][]int{%s}, refs: []ref{%s}}", g.toJSON(s.t), g.fromJSON(s.t), g.together(s), refCols(s))
	if slices.ContainsFunc(s.Fields, func(f *Param) bool { return f.TE != nil && g.hasRule(f.TE) || g.deepRules(f.t) != "" }) {
		g.emit("func init() { T_%s.rules = func(r *%s) (bad string) {", s.Name, row)
		for _, f := range s.Fields {
			if f.TE != nil && g.hasRule(f.TE) {
				g.rules(f.TE, f.t, "r.F_"+f.Name, fmt.Sprintf("func(m string) { if bad == \"\" { bad = %q + m } }", f.Name+" "))
			}
			if d := g.deepRules(f.t); d != "" { // the rules of the fields of structs in it, which loading the row checks too
				g.emit("if bad == \"\" { if m := %s(r.F_%s); m != \"\" { bad = %q + m } }", d, f.Name, f.Name)
			}
		}
		g.emit("return bad } }")
	}
	g.emit("func init() { tables = append(tables, T_%s) }", s.Name)
}

// refCols lists the columns that refer to other tables, as numbers of columns like together.
func refCols(s *StructDecl) string {
	var rs []string
	n := 0
	for _, f := range s.Fields {
		if f.Ref != "" {
			rs = append(rs, fmt.Sprintf("{col: %d, to: %q, opt: %v, cascade: %v}", n, f.Ref, prune(f.t).K == kOpt, f.Cascade))
		}
		if indexable(f.t) {
			n++
		}
	}
	return strings.Join(rs, ", ")
}

// together returns unique(a, b) as numbers of columns, in the order in which tableDecl lists them.
func (g *gen) together(s *StructDecl) string {
	var sets []string
	for _, u := range s.Uniques {
		var ns []string
		for _, c := range u.Cols {
			n := 0
			for _, f := range s.Fields {
				if f.Name == c.Name {
					break
				} else if indexable(f.t) {
					n++
				}
			}
			ns = append(ns, strconv.Itoa(n))
		}
		sets = append(sets, "{"+strings.Join(ns, ", ")+"}")
	}
	return strings.Join(sets, ", ")
}

// uniques checks unique(a, b) and the references in the tables.
func (c *checker) uniques() {
	for _, s := range c.prog.Structs {
		for _, f := range s.Fields {
			if f.Ref != "" && !slices.ContainsFunc(c.prog.Structs, func(o *StructDecl) bool { return o.Table && o.Name == f.Ref }) {
				var names []string
				for _, o := range c.prog.Structs {
					if o.Table {
						names = append(names, o.Name)
					}
				}
				c.err(f.RefPos, "the tables are: "+strings.Join(names, ", "), "there is no table `%s`", f.Ref)
			}
		}
		for _, u := range s.Uniques {
			if !s.Table {
				c.err(u.Pos, "only the rows of a `table` are compared with each other", "`unique(...)` in a struct has no effect")
				continue
			}
			if len(u.Cols) < 2 {
				c.err(u.Pos, "for one column write `name: type unique`", "`unique(...)` needs at least two columns")
			}
			seen := map[string]bool{}
			for _, id := range u.Cols {
				i := slices.IndexFunc(s.Fields, func(f *Param) bool { return f.Name == id.Name })
				switch {
				case i < 0:
					c.err(id.pos, "its columns are: "+strings.Join(fieldNames(s), ", "), "table `%s` has no column `%s`", s.Name, id.Name)
				case seen[id.Name]:
					c.err(id.pos, "name each column once", "`%s` stands twice in `unique(...)`", id.Name)
				case !indexable(s.Fields[i].t):
					c.err(id.pos, "", "a column of type %s cannot be `unique`", s.Fields[i].t)
				}
				seen[id.Name] = true
			}
		}
	}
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

// deepRules returns the name of a function that checks the rules of the struct fields inside a value of type t and
// gives the first one that is broken, as ".floor must be ..." or "[2].floor must be ...", or "" when there are none.
func (g *gen) deepRules(t *Type) string {
	var needs func(t *Type, seen map[any]bool) bool
	needs = func(t *Type, seen map[any]bool) bool {
		t = prune(t)
		switch t.K {
		case kStruct:
			s := t.Struct
			if s.Table || seen[s] {
				return false
			}
			seen[s] = true
			return slices.ContainsFunc(s.Fields, func(f *Param) bool { return f.TE != nil && g.hasRule(f.TE) || needs(f.t, seen) })
		case kEnum:
			if seen[t.Enum] {
				return false
			}
			seen[t.Enum] = true
			for _, v := range t.Enum.Variants {
				for _, f := range v.Fields {
					if needs(f.t, seen) {
						return true
					}
				}
			}
		case kList, kOpt, kTuple:
			return slices.ContainsFunc(t.Args, func(a *Type) bool { return needs(a, seen) })
		case kMap:
			return needs(t.Args[1], seen)
		}
		return false
	}
	t = prune(t)
	if !needs(t, map[any]bool{}) {
		return ""
	}
	typ := g.typ(t)
	if g.deep == nil {
		g.deep = map[string]string{}
	}
	if name, ok := g.deep[typ]; ok {
		return name
	}
	name := fmt.Sprintf("rulesIn%d", len(g.deep))
	g.deep[typ] = name
	g.queue = append(g.queue, func() {
		g.emit("func %s(x %s) (bad string) {", name, typ)
		inner := func(t *Type, x, prefix string) { // prefix: Go code of the text before the message
			if d := g.deepRules(t); d != "" {
				g.emit("if m := %s(%s); m != \"\" { return %s + m }", d, x, prefix)
			}
		}
		switch t.K {
		case kStruct:
			for _, f := range t.Struct.Fields {
				if f.TE != nil && g.hasRule(f.TE) {
					g.rules(f.TE, f.t, "x.F_"+f.Name, fmt.Sprintf("func(m string) { if bad == \"\" { bad = %q + m } }", "."+f.Name+" "))
					g.emit("if bad != \"\" { return }")
				}
				inner(f.t, "x.F_"+f.Name, strconv.Quote("."+f.Name))
			}
		case kEnum:
			g.emit("switch x := x.(type) {")
			for _, v := range t.Enum.Variants {
				g.emit("case *%s:", variantStruct(v))
				g.emit("_ = x")
				for i, f := range v.Fields {
					inner(f.t, fmt.Sprintf("x.F%d", i), strconv.Quote(fmt.Sprintf("(%s).%d", v.Name, i)))
				}
			}
			g.emit("}")
		case kList:
			g.emit("for i := range x.a {")
			inner(t.Args[0], "x.a[i]", "ruleAt(i)")
			g.emit("}")
		case kOpt:
			g.emit("if x.ok {")
			inner(t.Args[0], "x.v", `""`)
			g.emit("}")
		case kTuple:
			for i, a := range t.Args {
				inner(a, fmt.Sprintf("x.F%d", i), strconv.Quote(fmt.Sprintf("[%d]", i)))
			}
		case kMap:
			g.emit("for k := x.iter(); k.next(); {")
			inner(t.Args[1], "k.v", "ruleKey(k.k)")
			g.emit("}")
		}
		g.emit("return }")
	})
	return name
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

// pathPart reads the part of the path that fills a parameter into a new variable v.
func (g *gen) pathPart(v string, p *Param) {
	if prune(p.t).K == kInt {
		g.emit("%s := q.pathInt(%q)", v, p.Name)
	} else {
		g.emit("%s := q.vars[%q]", v, p.Name)
	}
	g.rules(p.TE, p.t, v, fmt.Sprintf("badParam(%q)", p.Name))
}

func (g *gen) routes(rs []*RouteDecl) {
	var list []string
	global, constant := globalsOf(g.prog)
	defaults := fieldDefaults(g.prog)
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
				g.pathPart(v, p)
			case "req":
				g.emit("q.checkSize(); %s := q.request()", v)
			case "upload":
				g.once("uploadOf", func() {
					g.emit("func uploadOf(u *Upload) *S_Upload { return &S_Upload{F_filename: u.filename, F_type: u.kind, F_data: u.data} }")
				})
				if t.K == kOpt {
					g.emit("var %s %s; if u := q.upload(%q, true); u != nil { %s = some(uploadOf(u)) }", v, typ, p.Name, v)
				} else {
					g.emit("%s := uploadOf(q.upload(%q, false))", v, p.Name)
				}
			case "call":
				var xs []string
				for k, a := range p.args {
					x := "q.request()"
					switch a.kind {
					case "param":
						x = g.expr(a.x)
					case "path":
						x = fmt.Sprintf("%s_%d", v, k)
						g.pathPart(x, a.p)
					case "default":
						x = g.expr(a.p.Def)
					}
					xs = append(xs, x)
				}
				if readsBody(p.callFn) {
					g.emit("q.checkSize()")
				}
				g.emit("q.inside = true; %s := %s(%s); q.inside = false", v, p.call, strings.Join(xs, ", "))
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
				} else if t.K != kOpt && slices.Contains(r.binds, "upload") {
					g.emit("missingFormParam(%q)", p.Name)
				} else if t.K != kOpt {
					g.emit("missingParam(%q)", p.Name)
				}
				g.emit("}")
			}
			g.emit("_ = %s", v)
		}
		g.emit("q.checkQuery(); q.inside = true")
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
		case r.events:
			g.once("releasing", func() { g.emit("func init() { releasing = true }") })
			g.once("streams", func() { g.emit("func init() { streams = true }") })
			g.emit("return runEvents(q, func() { %s })", call)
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
		list = append(list, fmt.Sprintf("{method: %q, path: splitPath(%q), run: bind_%d, reads: %v, repeat: %v}", r.Method, r.Path, i, !r.events && readOnly(r, global, constant, defaults), !r.events && mayRepeat(r, global, constant, defaults)))
	}
	for i, d := range g.prog.Everys {
		g.function(fmt.Sprintf("every_%d", i), d.fn)
		g.function(fmt.Sprintf("everyPeriod_%d", i), d.period)
		g.emit("func init() { everys = append(everys, everyJob{%q, everyPeriod_%d, every_%d}) }", g.declaredAt(d.Pos), i, i)
	}
	g.emit("func init() { routes = []route{%s}", strings.Join(list, ", "))
	g.emit("makeRequest = func(m, p, u string, h, v *Map[string, string], b string) any { return &S_Request{m, p, u, h, v, b} } }")
	g.emit("func (q *webRequest) request() *S_Request { return q.asRequest().(*S_Request) }")
}
