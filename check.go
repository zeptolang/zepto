package main

import (
	"fmt"
	"maps"
	"math/big"
	"reflect"
	"slices"
	"strings"
)

// Sym is a variable, parameter or function.
type Sym struct {
	Name string
	Go   string
	t    *Type
	fn   *FnDecl
	pos  Pos
}

type fnCtx struct {
	ret   *Type
	loops int
	brk   []bool // per loop: has a break
	route bool   // inside the body of a route
}

// checker infers types, inserts conversions and resolves names.
type checker struct {
	alts     *altNames // the alternatives of a pattern that are being checked
	d        *Diags
	prog     *Program
	scopes   []map[string]*Sym
	types    map[string]*Type
	aliases  map[string]*TypeDecl
	variants map[string][]*Variant
	fn       *fnCtx
	nonNone  map[string]bool // paths known not to be none here; never modified in place
	n        int
	pkgs     map[string]*goPkg
	later    map[string]*LetStmt // global variables that are not checked yet, by name
	busy     map[*LetStmt]bool   // global variables whose first value is being checked
	cur      *LetStmt            // the innermost of them
	early    bool                // functions are not checked yet
	letOf    map[*Sym]*LetStmt   // the declaration of each global variable
	// A global `let x: int? = 5` counts as present in functions too, unless one of them may make it none.
	// That is only known when all are checked: then its name is put into absent, and the program is
	// checked again.
	absent  map[string]bool
	present map[*Sym]bool // the globals that count as present in functions
	noned   map[*Sym]bool // the globals that are given a value that may be none
}

func check(prog *Program, d *Diags, absent map[string]bool) {
	c := &checker{d: d, prog: prog, types: map[string]*Type{}, aliases: map[string]*TypeDecl{}, variants: map[string][]*Variant{},
		later: map[string]*LetStmt{}, busy: map[*LetStmt]bool{}, letOf: map[*Sym]*LetStmt{}, absent: absent, present: map[*Sym]bool{}, noned: map[*Sym]bool{}}
	c.push()
	c.imports()
	c.early = true
	c.declare()
	for _, l := range prog.Lets {
		c.global(l, false)
	}
	c.early = false
	c.forgetAbsent()
	for s := range c.letOf {
		if s != nil && c.nonNone[s.Go] {
			c.present[s] = true
		}
	}
	for _, f := range prog.Fns {
		c.function(f)
	}
	c.routes()
	c.uniques()
	c.schema()
	c.tests()
	for _, s := range prog.Structs {
		for _, m := range s.Methods {
			c.function(m)
		}
	}
	for _, e := range prog.Enums {
		for _, m := range e.Methods {
			c.function(m)
		}
	}
	for _, s := range prog.Structs {
		if s.Table {
			prog.usesTables = true
			for _, f := range s.Fields {
				if bad := jsonable(f.t, true, nil); bad != "" {
					c.err(f.Pos, "", "the column `%s` cannot be stored: %s", f.Name, bad)
				}
			}
		}
	}
	for s := range c.present {
		if c.noned[s] {
			absent[s.Name] = true
		}
	}
	c.rulesUnchecked()
	c.order()
	c.rows()
	if m := c.scopes[0]["main"]; (m == nil || m.fn == nil) && prog.Dir {
		d.list = append(d.list, Diag{NoPos: true, Msg: "there is no `fn main()` in any file", Help: "execution starts at `fn main() { ... }`"})
	} else if m == nil || m.fn == nil {
		help := c.elsewhere("main")
		if help == "" {
			help = "execution starts at `fn main() { ... }`"
		}
		d.add(Pos{Line: 1, Col: 1}, help, "there is no `fn main()`")
	} else if len(m.fn.Params) > 0 || prune(m.fn.t.Ret).K != kVoid {
		d.add(m.fn.Pos, "use `exit(code)` to set the exit status", "`main` takes no parameters and returns nothing")
	}
}

func (c *checker) err(p Pos, help, format string, args ...any) *Type {
	c.d.add(p, help, format, args...)
	return tyErr
}

// --- scopes ---

func (c *checker) push() { c.scopes = append(c.scopes, map[string]*Sym{}) }
func (c *checker) pop()  { c.scopes = c.scopes[:len(c.scopes)-1] }

func (c *checker) define(name string, p Pos, t *Type) *Sym {
	c.n++
	s := &Sym{Name: name, Go: fmt.Sprintf("v_%s_%d", name, c.n), t: t, pos: p}
	if name != "_" {
		c.scopes[len(c.scopes)-1][name] = s
	}
	return s
}

func (c *checker) lookup(name string) *Sym {
	for i := len(c.scopes) - 1; i > 0; i-- {
		if s := c.scopes[i][name]; s != nil {
			return s
		}
	}
	s := c.scopes[0][name]
	if !c.early {
		return s
	}
	// While the first values of globals and the default values are checked, a global variable may be one
	// that is declared further down or in another file, and not checked yet.
	l := c.globalOf(name)
	if l == nil {
		return s
	}
	// A name that also means something built in keeps that meaning in the first values of globals above
	// its declaration, in its own, and in default values, as before 0.2: `let top = max(a, b)` above `let max = 0`.
	if other := isBuiltin(name) || c.variants[name] != nil || c.types[name] != nil || c.aliases[name] != nil || name == "pi" || name == "inf"; other &&
		(c.cur == nil || c.cur.pos.File == l.pos.File && !before(l.pos, c.cur.pos)) {
		return nil
	}
	if s == nil {
		c.global(l, true)
		s = c.scopes[0][name]
	}
	return s
}

// place names a position in a message: file and line.
func (c *checker) place(p Pos) string { return fmt.Sprintf("%s:%d", c.prog.Files[p.File].Name, p.Line) }

// globalOf returns the declaration of a global variable.
func (c *checker) globalOf(name string) *LetStmt {
	if l := c.later[name]; l != nil {
		return l
	}
	return c.letOf[c.scopes[0][name]]
}

// global checks a global variable, unless that is done. Its first value may use globals that are
// declared further down or in another file: those are checked when they are first looked up (lazy).
func (c *checker) global(l *LetStmt, lazy bool) {
	if l.Pat.t != nil {
		return
	}
	var names func(p *LetPat, f func(*LetPat))
	names = func(p *LetPat, f func(*LetPat)) {
		if p.Subs == nil && p.Name != "_" {
			f(p)
		}
		for _, q := range p.Subs {
			names(q, f)
		}
	}
	record := func() { names(l.Pat, func(p *LetPat) { c.letOf[p.sym] = l }) }
	scopes, fn, nonNone, cur := c.scopes, c.fn, c.nonNone, c.cur
	c.scopes, c.fn, c.cur = []map[string]*Sym{scopes[0]}, &fnCtx{ret: tyVoid}, l
	if lazy {
		c.nonNone = nil
	}
	if c.busy[l] { // its first value needs itself: order reports that
		c.bind(l.Pat, tyErr)
		l.Pat.t = nil
	} else {
		c.busy[l] = true
		c.let(l, true)
		names(l.Pat, func(p *LetPat) {
			if c.later[p.Name] == l {
				delete(c.later, p.Name)
			}
		})
	}
	record()
	c.scopes, c.fn, c.cur = scopes, fn, cur
	if lazy {
		c.nonNone = nonNone
	}
}

// order puts the global variables in the order in which they get their first values: each after the
// globals its value uses, directly or through the functions it calls; otherwise as declared.
// Which function a function value stands for is not known. So if a first value calls one, every global that
// some function value uses and that comes later may be used too early: prog.early lists them, and the
// program checks each use of them when it runs.
func (c *checker) order() {
	type use struct {
		name string
		pos  Pos
	}
	type refs struct {
		lets  map[*LetStmt]use
		fns   []*FnDecl
		strs  []*FnDecl // methods `str` that decide how a value is printed
		value bool      // calls a function value
	}
	// scan lists the globals that code uses while it runs, and the functions it calls. A function that is
	// only named (`{"help": help}`) and the body of a function value run later or never, so they do not
	// count, unless they are handed to a built-in function or method, which calls them at once. In a first
	// value itself (own) every global that is named counts, because its type is needed.
	plain := func(e Expr) Expr {
		for cv, ok := e.(*Conv); ok; cv, ok = e.(*Conv) {
			e = cv.X
		}
		return e
	}
	scan := func(root any, own bool) *refs {
		r := &refs{lets: map[*LetStmt]use{}}
		printed := func(e Expr) {
			if e == nil || e.Type() == nil {
				return
			}
			for _, m := range methodsOf(prune(e.Type())) {
				if m.Name == "str" && m.Self && len(m.Params) == 0 {
					r.strs = append(r.strs, m)
				}
			}
		}
		seen, now := map[any]bool{}, map[any]bool{} // now: functions and function values that are called here
		var walk func(v any, runs bool)
		walk = func(v any, runs bool) {
			visit(v, func(n any) bool {
				if seen[n] {
					return false
				}
				seen[n] = true
				switch n := n.(type) {
				case *Lambda:
					if runs && !now[n] {
						if own {
							walk(n.Body, false)
						}
						return false
					}
				case *FnStmt, *Param:
					return false
				case *Ident:
					if l := c.letOf[n.Sym]; l != nil && r.lets[l].name == "" {
						r.lets[l] = use{n.Name, n.pos}
					}
					if runs && now[n] && n.Sym != nil && n.Sym.fn != nil {
						r.fns = append(r.fns, n.Sym.fn)
					}
					walk(n.alt, runs)
				case *Field:
					walk(n.alt, runs)
				case *FmtPart:
					if runs {
						printed(n.X)
					}
				case *Call:
					if id, ok := n.Fn.(*Ident); ok && runs && id.Sym == nil {
						switch id.Name {
						case "print", "eprint", "str":
							for _, a := range n.Args {
								printed(a)
							}
						case "call", "serve":
							for _, rt := range c.prog.Routes {
								r.fns = append(r.fns, rt.fn)
							}
						}
					}
					r.value = r.value || runs && len(n.argv) > 0 && n.argv[0] == n.Fn
					builtin := false
					switch f := n.Fn.(type) {
					case *Ident:
						now[f], builtin = true, f.Sym == nil && isBuiltin(f.Name)
					case *Field:
						builtin = n.method == nil && f.X.Type() != nil && slices.Contains([]Kind{kList, kMap, kSet, kStr}, prune(f.X.Type()).K)
					}
					if runs && n.method != nil {
						r.fns = append(r.fns, n.method)
					}
					args := slices.Concat(n.Args, n.argv) // argv has the default values that the call uses
					for _, a := range n.Named {
						args = append(args, a.X)
					}
					_, goes := n.Fn.(*Field) // to a Go package, or to a method of a Go value
					for _, a := range args {
						if builtin {
							a = plain(a)
						}
						now[a] = now[a] || builtin
						if x := plain(a); runs && (builtin || goes && n.method == nil) && x != nil && x.Type() != nil && prune(x.Type()).K == kFn {
							id, named := x.(*Ident)
							_, written := x.(*Lambda)
							r.value = r.value || !(builtin && (written || named && id.Sym != nil && id.Sym.fn != nil))
						}
					}
					for _, a := range n.argv {
						walk(a, runs)
					}
				}
				return true
			})
		}
		walk(root, true)
		return r
	}
	lets := c.prog.Lets
	fns := map[*FnDecl]*refs{}
	// reach adds to r what the functions use that are called from there.
	reach := func(r *refs, strs bool) {
		seen := map[*FnDecl]bool{}
		todo := r.fns
		if strs {
			todo = slices.Concat(todo, r.strs)
		}
		for len(todo) > 0 {
			f := todo[0]
			todo = todo[1:]
			if f == nil || seen[f] {
				continue
			}
			seen[f] = true
			if fns[f] == nil {
				fns[f] = scan(f, false)
			}
			for m, u := range fns[f].lets {
				if r.lets[m].name == "" {
					r.lets[m] = u
				}
			}
			r.value = r.value || fns[f].value
			todo = append(todo, fns[f].fns...)
			if strs {
				todo = append(todo, fns[f].strs...)
			}
		}
	}
	deps := map[*LetStmt]map[*LetStmt]use{}
	wish := map[*LetStmt]map[*LetStmt]use{} // deps, and what the methods use that print a value
	value := map[*LetStmt]bool{}
	found := false
	for _, l := range lets {
		r := scan(l.X, true)
		all := &refs{lets: maps.Clone(r.lets), fns: r.fns, strs: r.strs, value: r.value}
		reach(r, false)
		reach(all, true)
		deps[l], wish[l], value[l] = r.lets, all.lets, all.value
		found = found || len(wish[l]) > 0 || value[l]
	}
	if !found {
		return
	}
	// early finds, when the order is known, what may still be used too early.
	early := func(sorted []*LetStmt) {
		c.prog.early = map[*Sym]bool{}
		at := map[*LetStmt]int{}
		for i, l := range sorted {
			at[l] = i
		}
		mark := func(m *LetStmt) {
			for s, l := range c.letOf {
				if l == m && s != nil {
					c.prog.early[s] = true
				}
			}
		}
		first := len(sorted) // the first one that calls a function value
		for i, l := range sorted {
			for m := range wish[l] {
				if at[m] >= i {
					mark(m)
				}
			}
			if value[l] && first > i {
				first = i
			}
		}
		if first == len(sorted) {
			return
		}
		values := &refs{lets: map[*LetStmt]use{}} // what function values use
		called := map[any]bool{}
		each := func(n any) bool {
			switch n := n.(type) {
			case *Call:
				called[n.Fn] = true
			case *Lambda:
				r := scan(n.Body, false)
				maps.Copy(values.lets, r.lets)
				values.fns, values.strs = append(values.fns, r.fns...), append(values.strs, r.strs...)
			case *Ident:
				if !called[n] && n.Sym != nil && n.Sym.fn != nil {
					values.fns = append(values.fns, n.Sym.fn)
				}
			}
			return true
		}
		visit(c.prog, each)
		visitMethods(c.prog, func(m *FnDecl) { visit(m, each) })
		reach(values, true)
		for m := range values.lets {
			if at[m] >= first {
				mark(m)
			}
		}
	}
	var sorted []*LetStmt
	done := map[*LetStmt]bool{}
	ready := func(of map[*LetStmt]map[*LetStmt]use) int {
		return slices.IndexFunc(lets, func(l *LetStmt) bool {
			for m := range of[l] {
				if !done[m] {
					return false
				}
			}
			return !done[l]
		})
	}
	for {
		i := ready(wish)
		if i < 0 {
			i = ready(deps)
		}
		if i < 0 {
			break
		}
		done[lets[i]] = true
		sorted = append(sorted, lets[i])
	}
	if len(sorted) == len(lets) {
		early(sorted)
		if len(c.prog.early) > 0 { // values that are only written down can as well be there from the start
			late := func(l *LetStmt) bool { return len(deps[l]) > 0 || !written(l.X) }
			sorted = slices.Concat(slices.DeleteFunc(slices.Clone(sorted), late), slices.DeleteFunc(sorted, func(l *LetStmt) bool { return !late(l) }))
			early(sorted)
		}
		c.prog.Lets = sorted
		return
	}
	// what is left waits for itself: follow the earliest of them to a circle
	first := func(of map[*LetStmt]use) (l *LetStmt) {
		for m := range of {
			if !done[m] && (l == nil || before(m.pos, l.pos)) {
				l = m
			}
		}
		return
	}
	var path []*LetStmt
	at := slices.IndexFunc(lets, func(l *LetStmt) bool { return !done[l] })
	for l := lets[at]; ; l = first(deps[l]) {
		if i := slices.Index(path, l); i >= 0 {
			path = path[i:]
			break
		}
		path = append(path, l)
	}
	i := 0
	for j, l := range path {
		if before(l.pos, path[i].pos) {
			i = j
		}
	}
	path = append(path[i:], path[:i]...)
	where := c.place
	a := path[0]
	if len(path) == 1 {
		u := deps[a][a]
		c.d.add2(a.Pat.Pos, "it is used at", u.pos, "give it a first value that does not use `"+u.name+"`", "global `%s` needs its own value for its first value", u.name)
		return
	}
	var parts []string
	next := func(i int) use { return deps[path[i]][path[(i+1)%len(path)]] } // how one uses the next
	for i := range path {
		parts = append(parts, fmt.Sprintf("`%s` needs `%s` (%s)", next((i+len(path)-1)%len(path)).name, next(i).name, where(next(i).pos)))
	}
	c.d.add2(a.Pat.Pos, "`"+next(0).name+"` is declared at", path[1].Pat.Pos, "give one of them a first value that does not use the others",
		"these global variables need each other for their first values: %s", strings.Join(parts, ", "))
}

// written reports whether computing e only builds a value that is written there: it can neither fail nor
// do anything.
func written(e Expr) bool {
	all := func(xs []Expr) bool { return !slices.ContainsFunc(xs, func(x Expr) bool { return !written(x) }) }
	switch e := e.(type) {
	case *IntLit, *FloatLit, *StrLit, *BoolLit, *NoneLit, *Lambda:
		return true
	case *Unary:
		x := bare(e.X)
		_, i := x.(*IntLit)
		_, f := x.(*FloatLit)
		return e.Op == "-" && (i || f)
	case *Conv:
		return (e.Kind == "opt" || e.Kind == "float" || e.Kind == "big") && written(e.X)
	case *ListLit:
		return all(e.Xs)
	case *SetLit:
		return all(e.Xs)
	case *TupleLit:
		return all(e.Xs)
	case *MapLit:
		return all(e.Keys) && all(e.Vals)
	}
	return false
}

// rulesUnchecked refuses a rule where it would be accepted and never checked. A rule is checked when a
// value comes from outside into a field of a struct or a parameter of a route.
func (c *checker) rulesUnchecked() {
	var has func(te TypeExpr, depth int) bool
	has = func(te TypeExpr, depth int) bool {
		switch te := te.(type) {
		case *RuleType:
			return true
		case *GenType:
			return slices.ContainsFunc(te.Args, func(a TypeExpr) bool { return has(a, depth) })
		case *NameType:
			for _, d := range c.prog.Types {
				if d.Name == te.Name && depth < 20 {
					return has(d.TE, depth+1)
				}
			}
		}
		return false
	}
	// A tuple with a rule is refused only in a type that is read from outside: the parameters of a route
	// and what parse_json reads, with the structs that are reached from there. Elsewhere a rule says
	// nothing, in a tuple as in `let r: Role = s`.
	seen := map[*StructDecl]bool{}
	var read func(te TypeExpr, depth int)
	strct := func(s *StructDecl) {
		if s == nil || seen[s] || s.Table {
			return
		}
		seen[s] = true
		for _, f := range s.Fields {
			if f.TE != nil {
				read(f.TE, 0)
			}
		}
	}
	read = func(te TypeExpr, depth int) {
		switch te := te.(type) {
		case *RuleType:
			read(te.Base, depth)
		case *PartialType:
			read(te.Of, depth)
		case *GenType:
			if te.Kind == "tuple" && has(te, 0) {
				c.err(te.pos, "use a struct with a field for it", "a rule inside a tuple is never checked")
				return
			}
			for _, a := range te.Args {
				read(a, depth)
			}
		case *NameType:
			for _, d := range c.prog.Types {
				if d.Name == te.Name && depth < 20 {
					read(d.TE, depth+1)
					return
				}
			}
			for _, s := range c.prog.Structs {
				if s.Name == te.Name {
					strct(s)
				}
			}
		}
	}
	var types func(t *Type, depth int) // the structs in the type of what parse_json gives
	types = func(t *Type, depth int) {
		if t = prune(t); t == nil || depth > 20 {
			return
		}
		if t.K == kStruct {
			strct(t.Struct)
		}
		for _, a := range t.Args {
			types(a, depth+1)
		}
	}
	for _, r := range c.prog.Routes {
		for _, p := range r.Params {
			if p.TE != nil {
				read(p.TE, 0)
			}
		}
	}
	each := func(n any) bool {
		switch n := n.(type) {
		case *LetStmt:
			x := n.X
			for cv, ok := x.(*Conv); ok; cv, ok = x.(*Conv) {
				x = cv.X
			}
			if call, ok := x.(*Call); ok && n.TE != nil {
				if id, ok := call.Fn.(*Ident); ok && id.Sym == nil && id.Name == "parse_json" {
					if _, tuple := n.TE.(*GenType); has(n.TE, 0) && (!tuple || n.TE.(*GenType).Kind != "tuple") {
						c.err(n.TE.TP(), "read it into a struct that has a field of this type", "`parse_json` does not check the rule of this type")
					} else {
						read(n.TE, 0)
					}
				}
			}
		case *Call:
			if id, ok := n.Fn.(*Ident); ok && id.Sym == nil && id.Name == "parse_json" && n.t != nil {
				types(n.t, 0)
			}
		}
		return true
	}
	visit(c.prog, each)
	visitMethods(c.prog, func(m *FnDecl) { visit(m, each) })
}

// --- parts of rows ---

// A list, map, set or struct in a row is changed through the row (row.tags.append(x),
// row.parts[0].qty = 1), which stores the change and can undo it. Everything else that is read out
// of a row is a copy. rows looks at the two kinds of calls that need to know what the callee does:
// a method of a struct inside a row works on the part itself, so if it may change it, the call is
// a change of the row; a function gets a copy, so if it plainly changes it, the change would be lost.
func (c *checker) rows() {
	if !c.prog.tables() {
		return
	}
	looks := map[*FnDecl]bool{} // methods that surely only look at self
	var method func(m *FnDecl) bool
	method = func(m *FnDecl) bool {
		if v, ok := looks[m]; ok {
			return v
		}
		looks[m] = false // while it is looked at: a method that calls itself is not trusted
		looks[m] = m.sym != nil && looksOnly(m.Body, m.sym, method, true)
		return looks[m]
	}
	seen, dropped := map[*Call]bool{}, map[*Call]bool{}
	each := func(n any) bool {
		if st, ok := n.(*ExprStmt); ok {
			if call, ok := st.X.(*Call); ok {
				dropped[call] = true // its result is not used
			}
		}
		// a loop over a list of a row that only looks at its elements needs no copies of them
		looks := func(in Expr, pat *LetPat, body any) {
			if rowField(in) != nil && pat.sym != nil && pat.Subs == nil && prune(in.Type()).K == kList {
				pat.looks = looksOnly(body, pat.sym, method, false)
			}
		}
		switch n := n.(type) {
		case *ForStmt:
			looks(n.In, n.Pat, n.Body)
		case *Comp:
			for _, cl := range n.Clauses {
				looks(cl.In, cl.Names, n)
			}
		}
		call, ok := n.(*Call)
		if !ok || call.emit == nil || len(call.argv) == 0 || seen[call] {
			return true
		}
		seen[call] = true
		f, args := call.method, call.argv
		if id, ok := call.Fn.(*Ident); ok && id.Sym != nil {
			f = id.Sym.fn
		} else if f != nil && f.Self {
			if row := rowField(args[0]); row != nil { // row.parts[0].bump()
				borrow(args[0])
				call.inRow(row, !method(f))
			}
			args = args[1:]
		}
		for i, a := range args {
			for cv, ok := a.(*Conv); ok; cv, ok = a.(*Conv) {
				a = cv.X
			}
			// a function that gives something back may give back the changed copy, or what it found in it
			if f != nil && i < len(f.Params) && (dropped[call] || f.Ret == nil) && rowField(a) != nil && clonable(a.Type()) && changesPlainly(f.Body, f.Params[i].sym) {
				c.err(a.P(), "take it out, change it and put it back: `let x = row.part`, `"+f.Name+"(x)`, `row.part = x`",
					"`%s` changes its `%s`, but it gets a copy: a part of a row is changed through the row", f.Name, f.Params[i].Name)
			}
		}
		return true
	}
	visit(c.prog, each)
	visitMethods(c.prog, func(m *FnDecl) { visit(m, each) })
	c.lostChanges()
}

// copyOfRow reports whether a call gives back a copy of something in a row, and names what was called:
// a built-in function that was handed a part (sorted(row.parts)), or a method of a part whose result
// is copied (row.by.get(k), row.parts.copy()). A list, map or set of plain values that a built-in
// method gives back is not copied: row.prefs.setdefault(k, []) is the list in the row.
func copyOfRow(x *Call) (string, bool) {
	if x.t == nil {
		return "", false
	}
	switch f := x.Fn.(type) {
	case *Field:
		if rowField(f.X) == nil || f.X.Type() == nil || tableOf(f.X.Type()) != nil {
			return "", false
		}
		t := prune(x.t)
		if x.method == nil && slices.Contains([]Kind{kList, kMap, kSet}, t.K) && !carries(t.Args[len(t.Args)-1]) {
			return "", false
		}
		return f.Name, carries(t)
	case *Ident:
		if f.Sym != nil || !carries(x.t) {
			return "", false
		}
		for _, a := range x.argv {
			for cv, ok := a.(*Conv); ok; cv, ok = a.(*Conv) {
				a = cv.X
			}
			if a != nil && rowField(a) != nil && a.Type() != nil && holdsParts(a.Type()) {
				return f.Name, true
			}
		}
	}
	return "", false
}

// clonable reports whether values of a type can be changed in place, so that a row hands out copies.
func clonable(t *Type) bool {
	switch t = prune(t); t.K {
	case kList, kMap, kSet:
		return true
	case kOpt:
		return clonable(t.Args[0])
	case kStruct:
		return !t.Struct.Table
	}
	return false
}

// rootSym returns the variable at the start of an expression like x.parts[0].tags.
func rootSym(e Expr) *Sym {
	for {
		switch x := e.(type) {
		case *Conv:
			e = x.X
		case *Field:
			e = x.X
		case *Index:
			e = x.X
		case *Unwrap:
			e = x.X
		case *Ident:
			return x.Sym
		default:
			return nil
		}
	}
}

// changesPlainly reports whether code surely changes what the variable s refers to: it assigns to a
// part of it, or calls a method or built-in function on it that changes it.
func changesPlainly(body any, s *Sym) (yes bool) {
	again := false // s gets another value somewhere: then nothing is sure
	visit(body, func(n any) bool {
		switch n := n.(type) {
		case *AssignStmt:
			for _, t := range n.Targets {
				if id, plain := t.(*Ident); !plain {
					yes = yes || rootSym(t) == s
				} else if id.Sym == s {
					k := prune(id.t).K
					yes, again = yes || n.Op == "+" && k == kList || n.Op == "|" && k == kSet, again || n.Op == "="
				}
			}
		case *Call:
			switch f := n.Fn.(type) {
			case *Field:
				if t := f.X.Type(); n.method == nil && changing[f.Name] && rootSym(f.X) == s && t != nil {
					yes = yes || slices.Contains([]Kind{kList, kMap, kSet}, prune(t).K)
				}
			case *Ident:
				yes = yes || f.Sym == nil && strings.HasPrefix(f.Name, "heap") && len(n.Args) > 0 && rootSym(n.Args[0]) == s
			}
		}
		return true
	})
	return yes && !again
}

// looksOnly reports whether code surely neither changes what the variable s refers to nor lets it
// out of its sight: it only reads, in place, parts that cannot change. When in doubt it says no.
// method answers the same question for a method and its self. returned says that whoever gets what
// the code returns gets a copy of it, as the caller of a method on a part of a row does.
func looksOnly(body any, s *Sym, method func(*FnDecl) bool, returned bool) bool {
	ok, fine := true, map[any]bool{}
	called := map[*Field]bool{} // x.name of x.name(...): whether x is only looked at depends on the method
	mark := func(e Expr) {
		for cv, isConv := e.(*Conv); isConv; cv, isConv = e.(*Conv) {
			e = cv.X
		}
		fine[e] = true
	}
	loop := func(in Expr, pat *LetPat, body any) { // the loop variable is another name for the elements
		if rootSym(in) != s {
			return
		}
		el := elemOf(prune(in.Type()))
		if el == nil || !clonable(el) || pat.sym != nil && looksOnly(body, pat.sym, method, returned) {
			mark(in)
		}
	}
	visit(body, func(n any) bool {
		switch n := n.(type) {
		case *AssignStmt:
			for _, t := range n.Targets {
				ok = ok && rootSym(t) != s
			}
		case *Field:
			if !called[n] {
				mark(n.X)
			}
		case *Index:
			mark(n.X)
		case *Unwrap:
			mark(n.X)
		case *FmtPart:
			if n.X != nil {
				mark(n.X)
			}
		case *ReturnStmt: // who calls a method on a part of a row gets a copy of what it returns
			if n.X != nil && returned {
				mark(n.X)
			}
		case *Compare:
			for _, x := range n.Xs {
				mark(x)
			}
		case *ForStmt:
			loop(n.In, n.Pat, n.Body)
		case *Comp:
			for _, cl := range n.Clauses {
				loop(cl.In, cl.Names, n)
			}
		case *Call:
			plain := !clonable(n.t) && !slices.ContainsFunc(n.argv, func(a Expr) bool { return a.Type() != nil && prune(a.Type()).K == kFn })
			switch f := n.Fn.(type) {
			case *Field:
				called[f] = true
				if rootSym(f.X) != s || plain && (n.method != nil && method(n.method) || n.method == nil && !changing[f.Name]) {
					mark(f.X)
				}
			case *Ident:
				if f.Sym == nil && isBuiltin(f.Name) && plain && !strings.HasPrefix(f.Name, "heap") {
					for _, a := range n.argv {
						mark(a)
					}
				}
			}
		}
		return ok
	})
	visit(body, func(n any) bool { // every mention of s that could be changed must be one of the fine ones
		switch n.(type) {
		case *Ident, *Field, *Index, *Unwrap:
			if e := n.(Expr); ok && !fine[n] && e.Type() != nil && clonable(e.Type()) && rootSym(e) == s {
				ok = false
			}
		}
		return ok
	})
	return ok
}

// --- declarations ---

func (c *checker) declare() {
	dup := map[string]Pos{}
	name := func(n string, p Pos) {
		if q, ok := dup[n]; ok {
			if before(p, q) {
				p, q = q, p
			}
			c.d.add2(p, "also declared at", q, "", "`%s` is declared twice", n)
			c.d.cause(p)
			p = q
		}
		dup[n] = p
	}
	for _, s := range c.prog.Structs {
		name(s.Name, s.Pos)
		s.t = &Type{K: kStruct, Struct: s}
		c.types[s.Name] = s.t
	}
	for _, e := range c.prog.Enums {
		name(e.Name, e.Pos)
		e.t = &Type{K: kEnum, Enum: e}
		c.types[e.Name] = e.t
		for _, v := range e.Variants {
			c.variants[v.Name] = append(c.variants[v.Name], v)
		}
	}
	for _, t := range c.prog.Types {
		name(t.Name, t.Pos)
		c.aliases[t.Name] = t
	}
	params := func(ps []*Param) {
		for _, q := range ps {
			q.t = c.typ(q.TE)
		}
	}
	methods := func(t *Type, ms []*FnDecl) {
		seen := map[string]bool{}
		for _, m := range ms {
			if seen[m.Name] {
				c.err(m.Pos, "", "method `%s` is declared twice", m.Name)
			}
			seen[m.Name] = true
			m.owner = t
			c.signature(m)
		}
	}
	for _, s := range c.prog.Structs {
		params(s.Fields)
		seen := map[string]bool{}
		for _, f := range s.Fields {
			if seen[f.Name] {
				c.err(f.Pos, "", "field `%s` is declared twice", f.Name)
			}
			seen[f.Name] = true
			if f.Def == nil && prune(f.t).K == kOpt {
				f.Def = &NoneLit{node{pos: f.Pos}}
			}
		}
		for _, m := range s.Methods {
			if seen[m.Name] {
				c.err(m.Pos, "", "`%s` is both a field and a method", m.Name)
			}
		}
		methods(s.t, s.Methods)
	}
	for _, e := range c.prog.Enums {
		for _, v := range e.Variants {
			params(v.Fields)
		}
		methods(e.t, e.Methods)
	}
	for _, f := range c.prog.Fns {
		name(f.Name, f.Pos)
		c.signature(f)
		f.sym = c.define(f.Name, f.Pos, f.t)
		f.sym.Go = "f_" + f.Name
		f.sym.fn = f
	}
	for _, l := range c.prog.Lets {
		if l.Pat.Subs == nil {
			name(l.Pat.Name, l.Pat.Pos)
		}
		var names func(p *LetPat)
		names = func(p *LetPat) {
			if p.Subs == nil && p.Name != "_" && c.later[p.Name] == nil {
				c.later[p.Name] = l
			}
			for _, q := range p.Subs {
				names(q)
			}
		}
		names(l.Pat)
	}
	c.fn = &fnCtx{ret: tyVoid}
	defaults := func(ps []*Param) {
		for _, q := range ps {
			if q.Def != nil {
				c.checkTo(&q.Def, q.t, "the default value")
			}
		}
	}
	for _, f := range c.prog.Fns {
		defaults(f.Params)
	}
	for _, s := range c.prog.Structs {
		defaults(s.Fields)
		for _, m := range s.Methods {
			defaults(m.Params)
		}
	}
	for _, e := range c.prog.Enums {
		for _, v := range e.Variants {
			defaults(v.Fields)
		}
		for _, m := range e.Methods {
			defaults(m.Params)
		}
	}
}

func (c *checker) signature(f *FnDecl) {
	ret := tyVoid
	if f.Ret != nil {
		ret = c.typ(f.Ret)
	}
	var ps []*Type
	for _, q := range f.Params {
		q.t = c.typ(q.TE)
		ps = append(ps, q.t)
	}
	f.t = fnOf(ret, ps...)
}

var typeNames = map[string]*Type{"Html": tyHtml, "int": tyInt, "big": tyBig, "float": tyFloat, "bool": tyBool, "str": tyStr}

var typeHints = map[string]string{
	"string": "str", "String": "str", "char": "str", "boolean": "bool", "Bool": "bool", "Int": "int", "Float": "float", "double": "float",
	"i64": "int", "i32": "int", "u8": "int", "u32": "int", "u64": "int", "usize": "int", "int64": "int", "byte": "int", "f64": "float", "float64": "float",
	"BigInt": "big", "bigint": "big", "list": "[T]", "dict": "{K: V}", "map": "{K: V}", "set": "{T}", "tuple": "(A, B)",
}

func (c *checker) typ(te TypeExpr) *Type {
	switch te := te.(type) {
	case *RuleType:
		return c.typeOfRule(te)
	case *PartialType:
		t := prune(c.typ(te.Of))
		if t.K != kStruct || t.Struct.Table {
			return c.err(te.pos, "", "`partial` needs a struct, not %s", t)
		}
		return &Type{K: kPartial, Args: []*Type{t}}
	case *NameType:
		if te.Name == "void" || te.Name == "None" {
			return tyVoid
		}
		if t, ok := strings.CutSuffix(te.Name, ".id"); ok {
			return c.err(te.pos, "write `int` here", "`%s` is a type only for a column of a table, which then refers to a row of `%s`", te.Name, t)
		}
		if strings.Contains(te.Name, ".") {
			return c.goTypeName(te.pos, te.Name)
		}
		if t := c.types[te.Name]; t != nil {
			return t
		}
		if a := c.aliases[te.Name]; a != nil {
			delete(c.aliases, te.Name) // an alias that refers to itself ends up unknown
			t := c.typ(a.TE)
			c.types[te.Name] = t
			return t
		}
		if t := typeNames[te.Name]; t != nil {
			return t
		}
		help := c.elsewhere(te.Name)
		if help != "" {
		} else if te.Name == "Events" {
			help = "it is only the result of a route that sends events: `route GET \"/live\" () -> Events { ... }`"
		} else if h := typeHints[te.Name]; h != "" {
			help = "the Zepto type is `" + h + "`"
		} else if vs := c.variants[te.Name]; vs != nil {
			help = fmt.Sprintf("`%s` is a variant; the type is `%s`", te.Name, vs[0].enum.Name)
		}
		return c.err(te.pos, help, "unknown type `%s`", te.Name)
	case *GenType:
		var ts []*Type
		for _, a := range te.Args {
			ts = append(ts, c.typ(a))
		}
		switch te.Kind {
		case "list":
			return listOf(ts[0])
		case "set":
			c.key(te.pos, ts[0])
			return setOf(ts[0])
		case "map":
			c.key(te.pos, ts[0])
			return mapOf(ts[0], ts[1])
		case "opt":
			if prune(ts[0]).K == kOpt {
				return ts[0]
			}
			return optOf(ts[0])
		}
		if len(ts) < 2 || len(ts) > 8 {
			return c.err(te.pos, "", "a tuple has 2 to 8 elements")
		}
		return tupleOf(ts...)
	case *FnType:
		ret := tyVoid
		if te.Ret != nil {
			ret = c.typ(te.Ret)
		}
		var ps []*Type
		for _, a := range te.Params {
			ps = append(ps, c.typ(a))
		}
		return fnOf(ret, ps...)
	}
	return tyErr
}

func (c *checker) key(p Pos, t *Type) {
	if !hashable(t) {
		help := "use a tuple of ints, floats, bools and strs"
		if prune(t).K == kBig {
			help = "use `str(x)` as the key"
		}
		c.err(p, help, "`%s` cannot be a map key or set element", t)
	}
}

func (c *checker) function(f *FnDecl) {
	savedFn, savedNar := c.fn, c.nonNone
	c.fn = &fnCtx{ret: f.t.Ret, route: f.route || savedFn != nil && savedFn.route}
	c.push()
	if f.Self && f.owner == nil { // fn show(self) outside a struct or enum: often a misplaced brace
		c.err(f.Pos, "move the function into the body of its struct or enum, or give the parameter another name and a type",
			"`self` is the first parameter of a method, but `%s` is not inside a struct or enum", f.Name)
		c.define("self", f.Pos, tyErr)
	} else if f.Self {
		f.sym = c.define("self", f.Pos, f.owner)
	}
	for _, q := range f.Params {
		q.sym = c.define(q.Name, q.Pos, q.t)
	}
	c.body(f.Body, f.t.Ret, "`"+f.Name+"`")
	c.pop()
	c.fn, c.nonNone = savedFn, savedNar
}

// body checks a function body; a final expression is the result.
func (c *checker) body(b *Block, ret *Type, what string) {
	div := false
	for i, s := range b.Stmts {
		if i == len(b.Stmts)-1 && !div && prune(ret).K != kVoid {
			if ok, val := c.tail(s); ok && val {
				s = &ReturnStmt{sp{s.SP()}, s.(*ExprStmt).X}
				b.Stmts[i] = s
			}
		}
		div = c.stmt(s) || div
	}
	if !div && prune(ret).K != kVoid && prune(ret).K != kErr {
		c.err(b.End, "end it with `return value`", "%s must return %s, but its end can be reached without a `return`", what, ret)
	}
}

// tail says whether a statement can end a block that has a value: ok if every path ends
// with a value or leaves the block, val if some path gives a value.
func (c *checker) tail(s Stmt) (ok, val bool) {
	block := func(b *Block) (bool, bool) {
		if b == nil || len(b.Stmts) == 0 {
			return false, false
		}
		return c.tail(b.Stmts[len(b.Stmts)-1])
	}
	gone := func(e Expr) bool { // fail(...) or exit(...), unless the program has a function of that name
		x, ok := e.(*Call)
		if !ok {
			return false
		}
		id, ok := x.Fn.(*Ident)
		return ok && (id.Name == "fail" || id.Name == "exit") && c.lookup(id.Name) == nil
	}
	switch s := s.(type) {
	case *ReturnStmt, *BreakStmt, *ContinueStmt:
		return true, false
	case *ExprStmt:
		switch x := s.X.(type) {
		case *If:
			ok1, v1 := block(x.Then)
			ok2, v2 := block(x.Else)
			return ok1 && ok2, v1 || v2
		case *Match:
			ok, val := len(x.Arms) > 0, false
			for _, a := range x.Arms {
				o, v := block(a.Body)
				ok, val = ok && o, val || v
			}
			return ok, val
		}
		return true, !gone(s.X)
	case *LetStmt:
		return gone(s.X), false
	case *AssignStmt:
		return gone(s.X), false
	case *WhileStmt:
		b, ok := s.Cond.(*BoolLit)
		return ok && b.V && !breaks(s.Body), false
	case *TryStmt:
		ok1, v1 := block(s.Body)
		ok2, v2 := block(s.Catch)
		return ok1 && ok2 && !v1 && !v2, false
	case *BlockStmt:
		ok, v := block(s.B)
		return ok && !v, false
	}
	return false, false
}

// breaks reports whether a loop body has a break that ends this loop.
func breaks(b *Block) (yes bool) {
	visit(b, func(n any) bool {
		switch n.(type) {
		case *BreakStmt:
			yes = true
		case *WhileStmt, *ForStmt, *Lambda, *FnStmt:
			return false
		}
		return !yes
	})
	return
}

// silent reports whether every value at the end of a function value (see tail) is a call that surely gives
// nothing: `() => { if x { print(1) } else { xs.append(2) } }` has no result.
func (c *checker) silent(s Stmt) bool {
	block := func(b *Block) bool { return b != nil && len(b.Stmts) > 0 && c.silent(b.Stmts[len(b.Stmts)-1]) }
	if _, val := c.tail(s); !val {
		return true
	}
	es := s.(*ExprStmt)
	switch x := es.X.(type) {
	case *If:
		return block(x.Then) && block(x.Else)
	case *Match:
		return !slices.ContainsFunc(x.Arms, func(a *Arm) bool { return !block(a.Body) })
	case *Call:
		switch f := x.Fn.(type) {
		case *Ident:
			if s := c.lookup(f.Name); s != nil {
				return s.fn != nil && prune(s.fn.t.Ret).K == kVoid
			}
			return slices.Contains(strings.Fields("print eprint write_file append_file make_dir remove_file make_executable heappush heapify"), f.Name)
		case *Field:
			if c.typeName(f.X) != nil || c.pkgOf(f.X) != nil {
				return false
			}
			found := slices.Contains(strings.Fields("append extend insert remove sort reverse clear update add discard"), f.Name)
			for _, t := range c.types { // the type of f.X is not known yet: every method of that name must give nothing
				for _, m := range methodsOf(t) {
					if m.Name == f.Name && prune(m.t.Ret).K != kVoid {
						return false
					}
					found = found || m.Name == f.Name
				}
			}
			return found
		}
	}
	return false
}

// --- none tracking ---

// path names a variable or a field reached from one: "x", "x.next".
func (c *checker) path(e Expr) string {
	switch e := e.(type) {
	case *Ident:
		if s := c.lookup(e.Name); s != nil {
			return s.Go
		}
	case *Field:
		if p := c.path(e.X); p != "" {
			return p + "." + e.Name
		}
	}
	return ""
}

func (c *checker) know(paths []string) {
	if len(paths) == 0 {
		return
	}
	m := maps.Clone(c.nonNone)
	if m == nil {
		m = map[string]bool{}
	}
	for _, p := range paths {
		m[p] = true
	}
	c.nonNone = m
}

func (c *checker) forget(target Expr) {
	var gone func(p string) bool
	switch t := target.(type) {
	case *Ident:
		p := c.path(t)
		gone = func(q string) bool { return p != "" && (q == p || strings.HasPrefix(q, p+".")) }
	case *Field:
		gone = func(q string) bool { return strings.Contains(q+".", "."+t.Name+".") }
	default:
		return
	}
	for p := range c.nonNone {
		if gone(p) {
			m := maps.Clone(c.nonNone)
			maps.DeleteFunc(m, func(k string, _ bool) bool { return gone(k) })
			c.nonNone = m
			return
		}
	}
}

// forgetAbsent drops what is known at the start about the globals that may be none later.
func (c *checker) forgetAbsent() {
	for s := range c.letOf {
		if s != nil && c.absent[s.Name] && c.nonNone[s.Go] {
			c.forget(&Ident{Name: s.Name})
		}
	}
}

// forgetAssigned drops what is known about anything assigned inside node (a loop body).
func (c *checker) forgetAssigned(node any) {
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			if a, ok := v.Interface().(*AssignStmt); ok {
				for _, t := range a.Targets {
					c.forget(t)
				}
			}
			switch v.Interface().(type) {
			case *Sym, *Type, *Variant, *big.Int:
				return
			}
			walk(v.Elem())
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		}
	}
	walk(reflect.ValueOf(node))
}

func isNone(e Expr) bool { _, ok := e.(*NoneLit); return ok }

// facts returns the paths that are not none when a condition is true, and when it is false.
func (c *checker) facts(e Expr) (yes, no []string) {
	switch e := e.(type) {
	case *Unary:
		if e.Op == "not" {
			no, yes = c.facts(e.X)
		}
	case *Call: // if body.has("title") { body.title ... }
		f, ok := e.Fn.(*Field)
		if !ok || f.Name != "has" || len(e.Args) != 1 || f.X.Type() == nil || prune(f.X.Type()).K != kPartial {
			return
		}
		l, ok := e.Args[0].(*StrLit)
		if p := c.path(f.X); ok && p != "" {
			for _, q := range prune(prune(f.X.Type()).Args[0]).Struct.Fields {
				if q.Name == l.V && prune(q.t).K != kOpt {
					return []string{p + "." + l.V}, nil
				}
			}
		}
	case *Logic:
		ly, ln := c.facts(e.L)
		ry, rn := c.facts(e.R)
		if e.Op == "and" {
			return append(ly, ry...), nil
		}
		return nil, append(ln, rn...)
	case *Compare:
		if len(e.Ops) != 1 {
			return
		}
		x := e.Xs[0]
		if isNone(x) {
			x = e.Xs[1]
		} else if !isNone(e.Xs[1]) {
			return
		}
		if p := c.path(x); p != "" {
			if e.Ops[0] == "!=" {
				return []string{p}, nil
			}
			if e.Ops[0] == "==" {
				return nil, []string{p}
			}
		}
	}
	return
}

// --- statements: each returns true if control never gets past it ---

func (c *checker) stmts(b *Block) bool {
	div := false
	for _, s := range b.Stmts {
		if c.stmt(s) {
			div = true
		}
	}
	return div
}

func (c *checker) block(b *Block) bool {
	c.push()
	defer c.pop()
	return c.stmts(b)
}

// valueBlock checks a block whose last expression is its value.
func (c *checker) valueBlock(b *Block, want *Type) (t *Type, div bool) {
	c.push()
	defer c.pop()
	if len(b.Stmts) == 0 { // "{}" after => is an empty map
		b.Stmts = []Stmt{&ExprStmt{sp{b.Pos}, &MapLit{node: node{pos: b.Pos}}}}
	}
	last := len(b.Stmts) - 1
	for _, s := range b.Stmts[:last] {
		div = c.stmt(s) || div
	}
	if es, ok := b.Stmts[last].(*ExprStmt); ok {
		t := c.check(es.X, want)
		if t.K == kNever {
			return tyNever, true
		}
		if t.K == kVoid {
			return c.err(es.X.P(), "", "this block must end with a value"), div
		}
		b.val = true
		return t, div
	}
	if c.stmt(b.Stmts[last]) || div {
		return tyNever, true
	}
	return c.err(b.Stmts[last].SP(), "", "this block must end with a value"), false
}

func (c *checker) convBlock(b *Block, t *Type) {
	if b.val {
		c.conv(&b.Stmts[len(b.Stmts)-1].(*ExprStmt).X, t, "this value")
	}
}

// tests checks the test blocks, which every build does, so that they keep up with the program.
func (c *checker) tests() {
	seen := map[string]Pos{}
	for _, t := range c.prog.Tests {
		if q, ok := seen[t.Name]; ok {
			c.d.add2(t.Pos, "also declared at", q, "", "two tests are called %q", t.Name)
		}
		seen[t.Name] = t.Pos
		t.fn = &FnDecl{Pos: t.Pos, Name: "test", Body: t.Body}
		t.fn.t = fnOf(tyVoid)
		c.function(t.fn)
	}
}

// assert checks `assert x` and `assert x, "message"`.
func (c *checker) assert(s *AssertStmt) bool {
	if s.Call != nil && (s.X == nil || c.lookup("assert") != nil) { // the program's own `assert`
		s.own, s.X, s.Msg = true, nil, nil
		return c.stmt(s.Call)
	}
	s.Call = nil
	if tu, ok := s.X.(*TupleLit); ok && s.Msg == nil { // assert(x, "message") is a tuple, which Python takes for true
		c.check(tu, nil)
		c.err(s.pos, "write it without the parentheses: `assert condition, \"message\"`", "`assert` is not a function: this would check a tuple, not the condition")
		return false
	}
	c.cond(&s.X)
	if s.Msg != nil {
		c.checkTo(&s.Msg, tyStr, "the message of `assert`")
	}
	yes, _ := c.facts(s.X)
	c.know(yes)
	return false
}

func (c *checker) stmt(s Stmt) bool {
	switch s := s.(type) {
	case *AssertStmt:
		return c.assert(s)
	case *LetStmt:
		c.let(s, false)
		return endsIn(s.X)
	case *AssignStmt:
		c.assign(s)
		return endsIn(s.X)
	case *ExprStmt:
		switch x := s.X.(type) {
		case *If:
			_, div := c.ifx(x, nil, false)
			return div
		case *Match:
			_, div := c.match(x, nil, false)
			return div
		case *Compare:
			if len(x.Ops) == 1 && x.Ops[0] == "==" {
				c.err(x.pos, "use `=` to assign", "this comparison does nothing")
			}
		case *Ident:
			if c.lookup(x.Name) == nil && foreign[x.Name] != "" {
				c.err(x.pos, foreign[x.Name], "unexpected `%s`", x.Name)
				return false
			}
		}
		return c.check(s.X, nil).K == kNever
	case *WhileStmt:
		c.forgetAssigned(s)
		c.cond(&s.Cond)
		yes, no := c.facts(s.Cond)
		before := c.nonNone
		c.know(yes)
		brk := c.loop(s.Body)
		c.nonNone = before
		if b, ok := s.Cond.(*BoolLit); ok && b.V && !brk {
			return true
		}
		if !brk {
			c.know(no)
		}
	case *ForStmt:
		c.forgetAssigned(s.Body)
		t := c.loopElem(&s.In)
		before := c.nonNone
		c.push()
		c.bind(s.Pat, t)
		c.loop(s.Body)
		c.pop()
		c.nonNone = before
	case *ReturnStmt:
		ret := prune(c.fn.ret)
		if s.X == nil {
			if ret.K != kVoid && !(ret.K == kVar && unify(ret, tyVoid)) {
				c.err(s.pos, "", "`return` needs a value of type %s", ret)
			}
			return true
		}
		if ret.K == kVoid {
			if t := c.check(s.X, nil); t.K != kVoid && t.K != kNever {
				c.err(s.X.P(), "declare the result type: `fn name(...) -> "+t.String()+"`", "this function returns nothing")
			}
			return true
		}
		if t := c.check(s.X, ret); t.K == kVoid && ret.K == kVar { // a function value that ends in a call
			unify(ret, tyVoid)
			return true
		}
		c.conv(&s.X, ret, "the returned value")
		return true
	case *BreakStmt, *ContinueStmt:
		if c.fn.loops == 0 {
			c.err(s.SP(), "", "`break` and `continue` only work inside a loop")
			return true
		}
		if _, ok := s.(*BreakStmt); ok {
			c.fn.brk[len(c.fn.brk)-1] = true
		}
		return true
	case *TryStmt:
		before := c.nonNone
		div1 := c.block(s.Body)
		after := c.nonNone
		c.nonNone = before
		c.forgetAssigned(s.Body)
		c.push()
		if s.Name != "" {
			s.sym = c.define(s.Name, s.pos, tyStr)
		}
		div2 := c.block(s.Catch)
		c.pop()
		c.merge(after, div1, c.nonNone, div2)
		return div1 && div2
	case *BlockStmt:
		return c.block(s.B)
	case *FnStmt:
		f := s.F
		c.signature(f)
		for _, q := range f.Params {
			if q.Def != nil {
				c.checkTo(&q.Def, q.t, "the default value")
			}
		}
		f.sym = c.define(f.Name, f.Pos, f.t)
		f.sym.fn = f
		c.function(f)
	}
	return false
}

// merge keeps what is known on both of two paths that meet; a path that ended does not count.
func (c *checker) merge(a map[string]bool, aEnds bool, b map[string]bool, bEnds bool) {
	switch {
	case aEnds:
		c.nonNone = b
	case bEnds:
		c.nonNone = a
	default:
		m := map[string]bool{}
		for k := range a {
			if b[k] {
				m[k] = true
			}
		}
		c.nonNone = m
	}
}

func (c *checker) loop(b *Block) (hasBreak bool) {
	c.fn.loops++
	c.fn.brk = append(c.fn.brk, false)
	c.block(b)
	c.fn.loops--
	hasBreak = c.fn.brk[len(c.fn.brk)-1]
	c.fn.brk = c.fn.brk[:len(c.fn.brk)-1]
	return
}

func (c *checker) cond(e *Expr) {
	t := c.check(*e, tyBool)
	if t.K == kNever {
		c.conv(e, tyBool, "")
		return
	}
	if t.K == kBool || t.K == kErr || t.K == kVar && unify(t, tyBool) {
		return
	}
	help := ""
	switch t.K {
	case kList, kMap, kSet, kStr:
		help = "write `len(x) > 0`"
	case kInt, kFloat, kBig:
		help = "write `x != 0`"
	case kOpt:
		help = "write `x != none`"
	}
	c.err((*e).P(), help, "a condition must be bool, not %s", t)
}

func (c *checker) let(s *LetStmt, global bool) {
	var t *Type
	if s.TE != nil {
		t = c.typ(s.TE)
		c.checkTo(&s.X, t, "the value")
	} else {
		t = c.check(s.X, nil)
		if t.K == kVoid {
			t = c.err(s.X.P(), "", "this expression has no value")
		}
		if t.K == kNever {
			t = newVar()
		}
	}
	c.bind(s.Pat, t)
	if s.Pat.sym != nil && prune(t).K == kOpt {
		if cv, ok := s.X.(*Conv); ok && cv.Kind == "opt" {
			c.know([]string{s.Pat.sym.Go})
		}
	}
}

// bind declares the names of a pattern for a value of type t.
func (c *checker) bind(p *LetPat, t *Type) {
	t = prune(t)
	p.t = t
	if p.Subs == nil {
		p.sym = c.define(p.Name, p.Pos, t)
		return
	}
	var ts []*Type
	switch t.K {
	case kTuple:
		ts = t.Args
		if len(ts) != len(p.Subs) {
			c.err(p.Pos, "", "%d names for a tuple of %d values", len(p.Subs), len(ts))
			ts = nil
		}
	case kList: // checked at run time
		for range p.Subs {
			ts = append(ts, t.Args[0])
		}
	case kVar:
		for range p.Subs {
			ts = append(ts, newVar())
		}
		unify(t, tupleOf(ts...))
	case kErr:
	default:
		c.err(p.Pos, "", "cannot split %s into %d names", t, len(p.Subs))
	}
	for i, q := range p.Subs {
		if ts != nil {
			c.bind(q, ts[i])
		} else {
			c.bind(q, tyErr)
		}
	}
}

// target checks the left side of an assignment and returns its type.
func (c *checker) target(e Expr) *Type {
	switch x := e.(type) {
	case *Ident:
		s := c.lookup(x.Name)
		if s == nil {
			if x.Name == "_" {
				return newVar()
			}
			help := c.elsewhere(x.Name)
			if help == "" {
				help = "declare it first: `let " + x.Name + " = ...`"
			}
			c.err(x.pos, help, "`%s` is not declared", x.Name)
			return tyErr
		}
		if s.fn != nil {
			return c.err(x.pos, "", "`%s` is a function and cannot be assigned", x.Name)
		}
	case *Field:
		t := c.raw(x, nil)
		if xt := x.X.Type(); xt != nil && tableOf(xt) != nil && x.Name == "id" || xt != nil && prune(xt).K == kPartial {
			return c.err(x.pos, "", "`%s` cannot be changed", x.Name)
		}
		if x.tuple >= 0 {
			return c.err(x.pos, "build a new tuple", "tuples cannot be changed")
		}
		return t
	case *Index:
		t := c.check(x.X, nil)
		if t.K == kStr || t.K == kTuple {
			return c.err(x.pos, "build a new one, or use a list", "%s values cannot be changed", t)
		}
		return c.check(x, nil)
	default:
		return c.err(e.P(), "", "this cannot be assigned to")
	}
	return c.raw(e, nil)
}

func (c *checker) assign(s *AssignStmt) {
	if s.Op != "=" {
		t := c.target(s.Targets[0])
		l := s.Targets[0]
		if t.K == kOpt && c.nonNone[c.path(l)] {
			t = t.elem()
		}
		raw := &Raw{node: node{pos: l.P(), t: t}}
		s.bin = &Binary{node: node{pos: s.pos}, Op: s.Op, L: raw, R: s.X}
		rt := c.check(s.bin, nil)
		if t.K == kInt && rt.K == kFloat {
			help := "declare the variable as a float, for example `let x = 0.0`"
			if s.Op == "/" {
				help = "use `//=` for integer division"
			}
			c.err(s.pos, help, "the result is a float, but the variable is an int")
			return
		}
		var x Expr = s.bin
		c.conv(&x, t, "the result")
		s.X = x
		return
	}
	if len(s.Targets) == 1 {
		t := c.target(s.Targets[0])
		c.checkTo(&s.X, t, "the value")
		c.assigned(s.Targets[0], t, s.X)
		return
	}
	var ts []*Type
	for _, l := range s.Targets {
		ts = append(ts, c.target(l))
	}
	if tu, ok := s.X.(*TupleLit); ok && len(tu.Xs) == len(ts) {
		for i := range tu.Xs {
			c.checkTo(&tu.Xs[i], ts[i], "the value")
		}
		for i, l := range s.Targets {
			c.assigned(l, ts[i], tu.Xs[i])
		}
		return
	}
	t := c.check(s.X, nil)
	if t.K == kList {
		for _, u := range ts {
			c.same(s.X.P(), t.Args[0], u, "the value")
		}
	} else if t.K != kNever && !unify(tupleOf(ts...), t) {
		c.err(s.X.P(), "", "cannot assign %s to %d targets of type %s", t, len(ts), tupleOf(ts...))
	}
	for i, l := range s.Targets {
		c.assigned(l, ts[i], s.X)
	}
}

func (c *checker) assigned(target Expr, t *Type, x Expr) {
	c.forget(target)
	if prune(t).K == kOpt {
		if id, ok := target.(*Ident); ok && !endsIn(x) {
			if cv, ok := x.(*Conv); !ok || cv.Kind != "opt" {
				c.noned[c.lookup(id.Name)] = true
			}
		}
		if cv, ok := x.(*Conv); ok && cv.Kind == "opt" {
			if p := c.path(target); p != "" {
				c.know([]string{p})
			}
		}
	}
}

// --- conversions ---

func (c *checker) checkTo(e *Expr, to *Type, what string) {
	c.check(*e, to)
	c.conv(e, to, what)
}

// bare takes off the conversion that gives an expression that never returns, such as fail(...), the type
// that is needed in its place.
func bare(e Expr) Expr {
	if cv, ok := e.(*Conv); ok && cv.Kind == "never" {
		return cv.X
	}
	return e
}

// endsIn reports whether evaluating e ends the program or the block: its value is never there.
func endsIn(e Expr) bool {
	t := bare(e).Type()
	return t != nil && prune(t).K == kNever
}

func wrap(e *Expr, kind string, t *Type) {
	*e = &Conv{node: node{(*e).P(), t}, X: *e, Kind: kind}
}

// conv makes *e a value of type to: it unifies the types or inserts a conversion.
func (c *checker) conv(e *Expr, to *Type, what string) {
	from := prune((*e).Type())
	to = prune(to)
	if from.K == kErr || to.K == kErr {
		return
	}
	switch {
	case from.K == kNever: // fail(...) stands for a value of any type
		wrap(e, "never", to)
		return
	case to.K == kGo:
		c.toGo(e, to.Go, what)
		return
	case to.K == kFloat && from.K == kInt:
		wrap(e, "float", tyFloat)
		return
	case to.K == kBig && from.K == kInt:
		wrap(e, "big", tyBig)
		return
	case to.K == kOpt && from.K != kOpt && from.K != kVar:
		c.conv(e, to.Args[0], what)
		wrap(e, "opt", to)
		return
	}
	if to.K == kVar && from.K == kVoid {
		c.err((*e).P(), "", "%s is missing: this expression has no value", what)
		return
	}
	c.same((*e).P(), from, to, what)
}

func (c *checker) same(p Pos, from, to *Type, what string) {
	if unify(from, to) {
		return
	}
	from, to = prune(from), prune(to)
	help := ""
	switch {
	case from.K == kOpt && from.elem().K == to.K:
		help = "it may be none: check `x != none` first, use `x!`, or give a default with `x ?? d`"
	case from.K == kFloat && to.K == kInt:
		help = "use `int(x)` to cut off the fraction, or `//` for integer division"
	case from.K == kBig && to.K == kInt:
		help = "use `int(x)`"
	case to.K == kStr && from.K != kVoid:
		help = "use `str(x)` or an f-string"
	case from.K == kStr && (to.K == kInt || to.K == kFloat || to.K == kBig):
		help = fmt.Sprintf("use `%s(x)`", to)
	}
	c.err(p, help, "%s should be %s, but it is %s", what, to, from)
}

// join finds a type both values convert to, or nil.
func join(a, b *Type) *Type {
	a, b = prune(a), prune(b)
	switch {
	case a.K == kNever || a.K == kErr:
		return b
	case b.K == kNever || b.K == kErr:
		return a
	case a.K == kInt && (b.K == kFloat || b.K == kBig):
		return b
	case b.K == kInt && (a.K == kFloat || a.K == kBig):
		return a
	case a.K == kOpt && b.K != kOpt && b.K != kVar:
		if t := join(a.Args[0], b); t != nil {
			return optOf(t)
		}
		return nil
	case b.K == kOpt && a.K != kOpt && a.K != kVar:
		return join(b, a)
	case a.K == kTuple && b.K == kTuple && len(a.Args) == len(b.Args):
		if unify(a, b) {
			return a
		}
		return nil
	}
	if unify(a, b) {
		return a
	}
	return nil
}

// joinAll gives several expressions one common type.
func (c *checker) joinAll(xs []*Expr, want *Type, what string) *Type {
	var t *Type
	if want != nil && prune(want).K != kVar {
		t = want
	}
	for _, x := range xs {
		c.check(*x, t)
		if want != nil && prune(want).K != kVar {
			continue
		}
		xt := prune((*x).Type())
		if xt.K == kVoid {
			return c.err((*x).P(), "", "this expression has no value")
		}
		if t == nil {
			t = xt
		} else if j := join(t, xt); j != nil {
			t = j
		} else {
			return c.err((*x).P(), "", "%s have different types: %s and %s", what, t, xt)
		}
	}
	if t == nil || prune(t).K == kNever {
		t = newVar()
	}
	for _, x := range xs {
		c.conv(x, t, "this value")
	}
	return prune(t)
}

// --- expressions ---

// check infers the type of e. want is a hint; the caller still converts to it.
func (c *checker) check(e Expr, want *Type) *Type {
	t := prune(c.raw(e, want))
	if t.K == kOpt {
		if p := c.path(e); p != "" && c.nonNone[p] {
			switch e := e.(type) {
			case *Ident:
				e.Unwrap = true
			case *Field:
				e.Unwrap = true
			}
			t = t.elem()
		}
	}
	e.setType(t)
	return t
}

// raw is check without using what is known about none.
func (c *checker) raw(e Expr, want *Type) *Type {
	if want != nil {
		want = prune(want)
		if want.K == kOpt {
			if _, ok := e.(*NoneLit); !ok {
				want = want.elem()
			}
		}
	}
	t := prune(c.infer(e, want))
	e.setType(t)
	return t
}

func (c *checker) infer(e Expr, want *Type) *Type {
	switch e := e.(type) {
	case *Raw:
		return e.t
	case *Conv:
		return e.t
	case *IntLit:
		if !e.V.IsInt64() {
			return tyBig
		}
		return tyInt
	case *FloatLit:
		return tyFloat
	case *StrLit:
		return tyStr
	case *BoolLit:
		return tyBool
	case *NoneLit:
		if want != nil && want.K == kOpt {
			return want
		}
		return optOf(newVar())
	case *FStr:
		if e.Html {
			return c.html(e)
		}
		c.fstr(e.Parts)
		return tyStr
	case *Ident:
		return c.ident(e, want)
	case *ListLit:
		var el *Type
		if want != nil && want.K == kList {
			el = want.Args[0]
		}
		return listOf(c.joinAll(refs(e.Xs), el, "the list elements"))
	case *SetLit:
		var el *Type
		if want != nil && want.K == kSet {
			el = want.Args[0]
		}
		t := c.joinAll(refs(e.Xs), el, "the set elements")
		c.key(e.pos, t)
		return setOf(t)
	case *MapLit:
		if want != nil && want.K == kSet && len(e.Keys) == 0 {
			return want
		}
		var k, v *Type
		if want != nil && want.K == kMap {
			k, v = want.Args[0], want.Args[1]
		}
		kt := c.joinAll(refs(e.Keys), k, "the keys")
		vt := c.joinAll(refs(e.Vals), v, "the values")
		c.key(e.pos, kt)
		return mapOf(kt, vt)
	case *TupleLit:
		if len(e.Xs) > 8 {
			return c.err(e.pos, "use a struct", "a tuple has at most 8 elements")
		}
		var ts []*Type
		for i := range e.Xs {
			var w *Type
			if want != nil && want.K == kTuple && len(want.Args) == len(e.Xs) {
				w = want.Args[i]
				c.checkTo(&e.Xs[i], w, "this value")
				ts = append(ts, w)
				continue
			}
			t := c.check(e.Xs[i], nil)
			if t.K == kVoid {
				t = c.err(e.Xs[i].P(), "", "this expression has no value")
			}
			if t.K == kNever {
				t = newVar()
				c.conv(&e.Xs[i], t, "this value")
			}
			ts = append(ts, t)
		}
		return tupleOf(ts...)
	case *Unary:
		return c.unary(e)
	case *Binary:
		return c.binary(e, want)
	case *Logic:
		c.cond(&e.L)
		yes, no := c.facts(e.L)
		before := c.nonNone
		if e.Op == "and" {
			c.know(yes)
		} else {
			c.know(no)
		}
		c.cond(&e.R)
		c.nonNone = before
		return tyBool
	case *Compare:
		return c.compare(e)
	case *Coalesce:
		t := c.raw(e.X, nil)
		if t.K == kErr {
			c.check(e.D, want)
			return tyErr
		}
		if t.K == kVar {
			t = optOf(newVar())
			unify(e.X.Type(), t)
		}
		if t.K != kOpt {
			return c.err(e.pos, "remove `?? ...`", "the left side of `??` is %s, which is never none", t)
		}
		d := c.check(e.D, t.Args[0])
		if d.K == kOpt {
			c.conv(&e.D, t, "the default")
			return t
		}
		if j := join(t.Args[0], d); j != nil && prune(j).K == t.elem().K {
			c.conv(&e.D, t.Args[0], "the default")
			return t.elem()
		}
		c.conv(&e.D, t.Args[0], "the default")
		return t.elem()
	case *Unwrap:
		t := c.raw(e.X, nil)
		borrow(e.X)
		if t.K == kOpt {
			return t.elem()
		}
		if t.K != kErr {
			return c.err(e.pos, "remove the `!`", "this is %s, which is never none", t)
		}
		return tyErr
	case *Index:
		return c.index(e)
	case *Slice:
		t := c.check(e.X, nil)
		for _, x := range []*Expr{&e.A, &e.B, &e.Stp} {
			if *x != nil {
				c.checkTo(x, tyInt, "a slice bound")
			}
		}
		if t.K == kList || t.K == kStr || t.K == kErr {
			return t
		}
		return c.err(e.pos, "", "cannot take a slice of %s", t)
	case *Field:
		return c.field(e, want)
	case *Call:
		return c.call(e, want)
	case *Lambda:
		return c.lambda(e, want)
	case *If:
		t, _ := c.ifx(e, want, true)
		return t
	case *Match:
		t, _ := c.match(e, want, true)
		return t
	case *Comp:
		return c.comp(e, want)
	}
	panic(fmt.Sprintf("check: %T", e))
}

func refs(xs []Expr) []*Expr {
	r := make([]*Expr, len(xs))
	for i := range xs {
		r[i] = &xs[i]
	}
	return r
}

func (c *checker) ident(e *Ident, want *Type) *Type {
	if s := c.lookup(e.Name); s != nil {
		e.Sym = s
		return s.t
	}
	if vs := c.variants[e.Name]; vs != nil {
		v := c.pick(vs, want, e.pos, e.Name)
		if v == nil {
			return tyErr
		}
		if len(v.Fields) == 0 {
			e.code = variantGo(v)
			return v.enum.t
		}
		e.alt = c.asLambda(e, len(v.Fields))
		if want == nil || want.K != kFn {
			return c.err(e.pos, "write `"+e.Name+"(...)`", "variant `%s` needs %d value(s)", e.Name, len(v.Fields))
		}
		return c.check(e.alt, want)
	}
	switch e.Name {
	case "pi":
		e.code = "math.Pi"
		return tyFloat
	case "inf":
		e.code = "math.Inf(1)"
		return tyFloat
	}
	if isBuiltin(e.Name) {
		if want != nil && want.K == kFn {
			e.alt = c.asLambda(e, len(want.Args))
			return c.check(e.alt, want)
		}
		help := "call it, or wrap it: `x => " + e.Name + "(x)`"
		if l := c.globalOf(e.Name); l != nil && c.cur != nil {
			help = fmt.Sprintf("above the global `%s` (line %d) the name means the built-in function: move that declaration up, or rename it", e.Name, l.pos.Line)
		} else if l != nil && c.early {
			help = fmt.Sprintf("in a default value the name means the built-in function, not the global `%s`: rename the global", e.Name)
		}
		return c.err(e.pos, help, "the built-in function `%s` needs arguments here", e.Name)
	}
	if t := c.types[e.Name]; t != nil {
		if tableOf(t) != nil { // a table used as a list
			e.code = "T_" + e.Name + ".list()"
			c.prog.usesTables = true
			return listOf(t)
		}
		return c.err(e.pos, "", "`%s` is a type, not a value", e.Name)
	}
	help := c.elsewhere(e.Name)
	if help != "" {
	} else if h := foreign[e.Name]; h != "" {
		help = h
	} else if s := c.similar(e.Name); s != "" {
		help = "did you mean `" + s + "`?"
	}
	c.err(e.pos, help, "`%s` is not declared", e.Name)
	return tyErr
}

// elsewhere is the help for a name that is not declared in the one file that was given, if another
// file of its folder declares it.
func (c *checker) elsewhere(name string) string {
	if c.prog.hint == nil {
		return ""
	}
	return c.prog.hint(name)
}

func (c *checker) similar(name string) string {
	best, dist := "", 3
	try := func(s string) {
		if d := distance(name, s); d < dist && d < len(name) {
			best, dist = s, d
		}
	}
	for _, sc := range c.scopes {
		for _, k := range slices.Sorted(maps.Keys(sc)) {
			try(k)
		}
	}
	for _, k := range slices.Sorted(maps.Keys(c.variants)) {
		try(k)
	}
	for _, k := range builtinNames {
		try(k)
	}
	return best
}

func distance(a, b string) int {
	row := make([]int, len(b)+1)
	for j := range row {
		row[j] = j
	}
	for i := 1; i <= len(a); i++ {
		prev := row[0]
		row[0] = i
		for j := 1; j <= len(b); j++ {
			cost := 1
			if a[i-1] == b[j-1] {
				cost = 0
			}
			prev, row[j] = row[j], min(row[j]+1, row[j-1]+1, prev+cost)
		}
	}
	return row[len(b)]
}

// asLambda turns a function name used as a value into (a, b) => name(a, b).
func (c *checker) asLambda(fn Expr, n int) Expr {
	l := &Lambda{node: node{pos: fn.P()}}
	call := &Call{node: node{pos: fn.P()}}
	switch fn := fn.(type) {
	case *Ident:
		call.Fn = &Ident{node: node{pos: fn.pos}, Name: fn.Name}
	case *Field:
		call.Fn = &Field{node: node{pos: fn.pos}, X: fn.X, Name: fn.Name, NamePos: fn.NamePos, tuple: -1}
	}
	for i := 0; i < n; i++ {
		name := fmt.Sprintf("arg%d", i)
		l.Params = append(l.Params, &Param{Name: name, Pos: fn.P()})
		call.Args = append(call.Args, &Ident{node: node{pos: fn.P()}, Name: name})
	}
	l.Body = &Block{Pos: fn.P(), End: fn.P(), Stmts: []Stmt{&ExprStmt{sp{fn.P()}, call}}}
	return l
}

func (c *checker) pick(vs []*Variant, want *Type, p Pos, name string) *Variant {
	if len(vs) == 1 {
		return vs[0]
	}
	if want != nil {
		w := want
		if w.K == kFn {
			w = prune(w.Ret)
		}
		for _, v := range vs {
			if w.K == kEnum && w.Enum == v.enum {
				return v
			}
		}
	}
	c.err(p, fmt.Sprintf("write `%s.%s`", vs[0].enum.Name, name), "several enums have a variant `%s`", name)
	return nil
}

func (c *checker) unary(e *Unary) *Type {
	if e.Op == "not" {
		c.cond(&e.X)
		return tyBool
	}
	t := c.check(e.X, nil)
	if t.K == kVar {
		unify(t, tyInt)
		t = tyInt
	}
	if t.K == kErr || t.K == kInt || t.K == kBig || t.K == kFloat && e.Op == "-" {
		return t
	}
	return c.err(e.pos, "", "`%s` does not work on %s", e.Op, t)
}

func (c *checker) binary(e *Binary, want *Type) *Type {
	t := c.binaryBase(e, want)
	if e.goT != nil && goBase(goOf(e.goT)).K == prune(t).K {
		return goOf(e.goT)
	}
	e.goT = nil
	return t
}

func (c *checker) binaryBase(e *Binary, want *Type) *Type {
	var hint *Type
	if want != nil && (want.K == kFloat || want.K == kList || want.K == kSet) {
		hint = want
	}
	if hint != nil && hint.K == kFloat {
		hint = nil
	}
	a := c.check(e.L, hint)
	if a.K == kList && e.Op == "+" || a.K == kSet {
		hint = a
	}
	b := c.check(e.R, hint)
	if ga, gb := goBase(a), goBase(b); ga != nil || gb != nil { // 2 * time.Second
		if ga != nil && gb != nil && !unify(a, b) {
			return c.err(e.pos, "", "`%s` does not work on %s and %s", e.Op, a, b)
		}
		e.goT = a.Go
		if ga == nil {
			e.goT = b.Go
		}
		a, b = c.open(&e.L), c.open(&e.R)
	}
	if a.K == kErr || b.K == kErr {
		if a.K == kErr && b.K != kErr && b.K != kInt {
			return b
		}
		return a
	}
	if a.K == kVar && b.K == kVar {
		return c.err(e.pos, "give the variable or parameter a type: `name: int`", "the types of these values are not known yet")
	}
	if a.K == kVar || b.K == kVar {
		if e.Op == "*" && (a.K == kStr || a.K == kList || b.K == kStr || b.K == kList) {
			unify(a, tyInt)
			unify(b, tyInt)
		}
		unify(a, b)
		a, b = prune(a), prune(b)
	}
	bad := func(help string) *Type {
		if help == "" && (a.K == kOpt || b.K == kOpt) {
			help = "a value may be none: check `x != none` first, use `x!`, or give a default with `x ?? d`"
		}
		if help == "" && e.Op == "+" && (a.K == kStr || b.K == kStr) {
			help = "use `str(x)` or an f-string"
		}
		return c.err(e.pos, help, "`%s` does not work on %s and %s", e.Op, a, b)
	}
	num := func() *Type {
		if !a.numeric() || !b.numeric() {
			return bad("")
		}
		t := join(a, b)
		if t == nil {
			return bad("convert one side with `float(x)` or `big(x)`")
		}
		c.conv(&e.L, t, "the left side")
		c.conv(&e.R, t, "the right side")
		return t
	}
	switch e.Op {
	case "+":
		if a.K == kStr && b.K == kStr {
			return tyStr
		}
		if a.K == kHtml && b.K == kHtml {
			return tyHtml
		}
		if a.K == kList && b.K == kList {
			if !unify(a, b) {
				return bad("")
			}
			return a
		}
		return num()
	case "-":
		if a.K == kSet && b.K == kSet && unify(a, b) {
			return a
		}
		return num()
	case "*":
		if b.K == kStr || b.K == kList {
			if a.K != kInt {
				return bad("")
			}
			e.L, e.R, a, b = e.R, e.L, b, a
		}
		if a.K == kStr && b.K == kInt {
			return tyStr
		}
		if a.K == kList && b.K == kInt {
			if mutableRef(a.Args[0]) {
				return c.err(e.pos, "write `[... for _ in range(n)]` to make separate ones", "this would repeat the same %s, not copies of it", a.elem())
			}
			return a
		}
		return num()
	case "/":
		if a.K == kBig || b.K == kBig {
			return bad("use `//` for integers")
		}
		if !a.numeric() || !b.numeric() {
			return bad("")
		}
		c.conv(&e.L, tyFloat, "the left side")
		c.conv(&e.R, tyFloat, "the right side")
		return tyFloat
	case "//":
		return num()
	case "%":
		if a.K == kStr {
			return bad("use an f-string")
		}
		return num()
	case "**":
		if l, ok := e.R.(*IntLit); ok && a.K == kInt && l.V.Sign() < 0 {
			c.conv(&e.L, tyFloat, "")
			c.conv(&e.R, tyFloat, "")
			return tyFloat
		}
		return num()
	case "<<", ">>":
		if (a.K == kInt || a.K == kBig) && b.K == kInt {
			return a
		}
		return bad("")
	case "&", "|", "^":
		if a.K == kSet && b.K == kSet && unify(a, b) || a.K == kBool && b.K == kBool {
			return a
		}
		if a.K == kFloat || b.K == kFloat {
			return bad("")
		}
		return num()
	}
	return bad("")
}

func (c *checker) compare(e *Compare) *Type {
	for i := range e.Xs {
		// a == none asks about the variable itself, even after it was checked
		if i > 0 && isNone(e.Xs[i-1]) || i+1 < len(e.Xs) && isNone(e.Xs[i+1]) {
			c.raw(e.Xs[i], nil)
			continue
		}
		var hint *Type
		if i > 0 {
			hint = e.Xs[i-1].Type()
			if op := e.Ops[i-1]; op == "in" || op == "not in" {
				if tu, ok := e.Xs[i].(*TupleLit); ok { // x in (1, 2, 3)
					e.Xs[i] = &ListLit{tu.node, tu.Xs}
				}
				hint = nil
				if t := prune(e.Xs[i-1].Type()); t.K == kEnum {
					hint = listOf(t)
				}
			}
		}
		c.check(e.Xs[i], hint)
	}
	for i, op := range e.Ops {
		l, r := &e.Xs[i], &e.Xs[i+1]
		a, b := prune((*l).Type()), prune((*r).Type())
		e.ts = append(e.ts, nil)
		if a.K == kErr || b.K == kErr {
			continue
		}
		if op == "in" || op == "not in" {
			el := tyStr
			switch b.K {
			case kStr:
			case kList, kSet, kMap:
				el = b.Args[0]
			case kOpt:
				c.err(e.pos, "check `x != none` first, or use `x!`", "the right side of `in` may be none")
				continue
			default:
				c.err(e.pos, "", "`in` does not work on %s", b)
				continue
			}
			c.conv(l, el, "the left side of `in`")
			e.ts[i] = b
			continue
		}
		if isNone(*l) || isNone(*r) {
			if op != "==" && op != "!=" {
				c.err(e.pos, "", "none can only be compared with == and !=")
			}
			continue
		}
		if goBase(a) != nil && a.K != b.K || goBase(b) != nil && a.K != b.K || goBase(a) != nil && op != "==" && op != "!=" {
			a, b = c.open(l), c.open(r)
		}
		t := join(a, b)
		if t == nil {
			help := ""
			if a.K == kOpt || b.K == kOpt {
				help = "a value may be none: check `x != none` first, use `x!`, or give a default with `x ?? d`"
			}
			c.err(e.pos, help, "cannot compare %s with %s", a, b)
			continue
		}
		if len(e.Xs) == 2 {
			c.conv(l, t, "")
			c.conv(r, t, "")
		} else if !unify(a, b) {
			c.err(e.pos, "split the chain with `and`", "a chained comparison needs values of one type, not %s and %s", a, b)
			continue
		}
		if op == "==" || op == "!=" {
			if !comparable_(t) {
				c.err(e.pos, "", "values of type %s cannot be compared", t)
			}
		} else if !ordered(t) {
			help := ""
			if prune(t).K == kOpt {
				help = "a value may be none: check `x != none` first, use `x!`, or give a default with `x ?? d`"
			}
			c.err(e.pos, help, "values of type %s have no order", t)
		}
		e.ts[i] = t
	}
	return tyBool
}

func (c *checker) index(e *Index) *Type {
	c.check(e.X, nil)
	borrow(e.X)
	t := c.open(&e.X)
	switch t.K {
	case kErr:
		c.check(e.I, nil)
		return tyErr
	case kMap:
		c.checkTo(&e.I, t.Args[0], "the key")
		return t.Args[1]
	case kList, kStr:
		c.checkTo(&e.I, tyInt, "the index")
		if t.K == kStr {
			return tyStr
		}
		return t.Args[0]
	case kTuple:
		l, ok := e.I.(*IntLit)
		if !ok {
			return c.err(e.pos, "", "a tuple index must be a number written in the program")
		}
		n := int(l.V.Int64())
		if n < 0 {
			n += len(t.Args)
		}
		if !l.V.IsInt64() || n < 0 || n >= len(t.Args) {
			return c.err(e.pos, "", "this tuple has %d elements", len(t.Args))
		}
		l.V = big.NewInt(int64(n))
		l.t = tyInt
		return t.Args[n]
	case kVar:
		return c.err(e.X.P(), "give the variable a type when you declare it", "the type of this value is not known yet")
	case kOpt:
		return c.err(e.pos, "check `x != none` first, or use `x!`", "this value may be none")
	}
	return c.err(e.pos, "", "cannot index %s", t)
}

// typeName returns the type if e is the bare name of one (and not a variable).
func (c *checker) typeName(e Expr) *Type {
	if id, ok := e.(*Ident); ok && c.lookup(id.Name) == nil {
		if a := c.aliases[id.Name]; a != nil {
			return c.typ(a.TE)
		}
		return c.types[id.Name]
	}
	return nil
}

func (c *checker) field(e *Field, want *Type) *Type {
	if p := c.pkgOf(e.X); p != nil {
		return c.goValue(p, e)
	}
	if t := c.typeName(e.X); t != nil && t.K == kEnum {
		for _, v := range t.Enum.Variants {
			if v.Name == e.Name {
				if len(v.Fields) == 0 {
					e.code = variantGo(v)
					return t
				}
				if want != nil && want.K == kFn {
					e.alt = c.asLambda(e, len(v.Fields))
					return c.check(e.alt, want)
				}
				return c.err(e.NamePos, "write `"+e.Name+"(...)`", "variant `%s` needs %d value(s)", e.Name, len(v.Fields))
			}
		}
		return c.err(e.NamePos, "", "enum `%s` has no variant `%s`", t, e.Name)
	}
	t := c.check(e.X, nil)
	borrow(e.X)
	switch t.K {
	case kErr:
		return tyErr
	case kTuple:
		n := 0
		if !isDigit(e.Name[0]) {
			return c.err(e.NamePos, "tuple elements are `t.0`, `t.1`, ...", "a tuple has no field `%s`", e.Name)
		}
		fmt.Sscan(e.Name, &n)
		if n >= len(t.Args) {
			return c.err(e.NamePos, "", "this tuple has %d elements", len(t.Args))
		}
		e.tuple = n
		return t.Args[n]
	case kStruct:
		var names []string
		for _, f := range t.Struct.Fields {
			if f.Name == e.Name {
				return f.t
			}
			names = append(names, f.Name)
		}
		for _, m := range t.Struct.Methods {
			if m.Name == e.Name {
				return c.err(e.NamePos, "call it: `."+e.Name+"(...)`", "`%s` is a method", e.Name)
			}
		}
		return c.err(e.NamePos, "its fields are: "+strings.Join(names, ", "), "struct `%s` has no field `%s`", t, e.Name)
	case kPartial:
		return c.partialField(e, t)
	case kGo:
		return c.goField(e, t)
	case kOpt:
		return c.err(e.NamePos, "check `x != none` first, or use `x!."+e.Name+"`", "this value may be none, so it has no field `%s`", e.Name)
	case kEnum:
		return c.err(e.NamePos, "use `match` to get at the values of a variant", "enum `%s` has no fields", t)
	case kVar:
		return c.err(e.X.P(), "give the variable or parameter a type", "the type of this value is not known yet")
	}
	return c.err(e.NamePos, "", "%s has no field `%s`", t, e.Name)
}

func (c *checker) ifx(e *If, want *Type, val bool) (*Type, bool) {
	c.cond(&e.Cond)
	yes, no := c.facts(e.Cond)
	before := c.nonNone
	c.know(yes)
	if !val {
		div1 := c.block(e.Then)
		a := c.nonNone
		c.nonNone = before
		c.know(no)
		div2 := false
		if e.Else != nil {
			div2 = c.block(e.Else)
		}
		c.merge(a, div1, c.nonNone, div2)
		e.t = tyVoid
		return tyVoid, div1 && div2
	}
	if e.Else == nil {
		return c.err(e.pos, "add `else { ... }`", "an `if` used as a value needs an `else`"), false
	}
	t1, div1 := c.valueBlock(e.Then, want)
	a := c.nonNone
	c.nonNone = before
	c.know(no)
	if want == nil && t1.K != kNever {
		want = t1
	}
	t2, div2 := c.valueBlock(e.Else, want)
	c.merge(a, div1, c.nonNone, div2)
	t := join(t1, t2)
	if t == nil {
		return c.err(e.pos, "", "the branches have different types: %s and %s", t1, t2), false
	}
	c.convBlock(e.Then, t)
	c.convBlock(e.Else, t)
	return t, div1 && div2
}

func (c *checker) comp(e *Comp, want *Type) *Type {
	for _, cl := range e.Clauses {
		t := c.loopElem(&cl.In)
		c.push()
		defer c.pop()
		c.bind(cl.Names, t)
		for i := range cl.Ifs {
			c.cond(&cl.Ifs[i])
			yes, _ := c.facts(cl.Ifs[i])
			before := c.nonNone
			defer func() { c.nonNone = before }()
			c.know(yes)
		}
	}
	part := func(x *Expr, w *Type) *Type {
		t := c.check(*x, w)
		if w != nil && w.K != kVar {
			c.conv(x, w, "this value")
			return w
		}
		if t.K == kVoid {
			return c.err((*x).P(), "", "this expression has no value")
		}
		if t.K == kNever {
			t = newVar()
			c.conv(x, t, "this value")
		}
		return t
	}
	arg := func(k Kind, i int) *Type {
		if want != nil && want.K == k {
			return prune(want.Args[i])
		}
		return nil
	}
	switch e.Kind {
	case 'm':
		k := part(&e.Key, arg(kMap, 0))
		v := part(&e.Val, arg(kMap, 1))
		c.key(e.Key.P(), k)
		return mapOf(k, v)
	case 's':
		t := part(&e.Val, arg(kSet, 0))
		c.key(e.Val.P(), t)
		return setOf(t)
	}
	return listOf(part(&e.Val, arg(kList, 0)))
}

// loopElem checks something a loop goes over and returns the element type.
func (c *checker) loopElem(ep *Expr) *Type {
	c.check(*ep, nil)
	borrow(*ep)
	t := c.open(ep)
	e := *ep
	if el := elemOf(t); el != nil {
		return el
	}
	help := ""
	switch t.K {
	case kInt:
		help = "use `range(n)`"
	case kOpt:
		help = "check `x != none` first, or use `x!`"
	case kVar:
		el := newVar()
		unify(t, listOf(el))
		return el
	case kErr:
		return tyErr
	}
	return c.err(e.P(), help, "cannot loop over %s", t)
}

func elemOf(t *Type) *Type {
	switch t = prune(t); t.K {
	case kList, kSet, kMap:
		return t.Args[0]
	case kStr:
		return tyStr
	}
	return nil
}

// asList checks any iterable argument and converts it to a list.
func (c *checker) asList(e *Expr, want *Type) *Type {
	var w *Type
	if want != nil {
		w = listOf(want)
	}
	if want != nil {
		c.check(*e, w)
	}
	el := want
	if want == nil {
		el = c.loopElem(e)
	} else if x := elemOf((*e).Type()); x != nil {
		el = x
	} else {
		el = c.loopElem(e)
	}
	if prune((*e).Type()).K != kList && prune(el).K != kErr {
		wrap(e, "list", listOf(el))
	}
	return el
}

func (c *checker) lambda(e *Lambda, want *Type) *Type {
	var ps []*Type
	ret := newVar()
	if want != nil && want.K == kFn {
		if len(want.Args) != len(e.Params) {
			return c.err(e.pos, "", "this function takes %d parameter(s), but %d are expected here", len(e.Params), len(want.Args))
		}
		ret = want.Ret
	}
	if e.Ret != nil {
		ret = c.typ(e.Ret)
	}
	savedFn, savedNar := c.fn, c.nonNone
	if c.early { // a function value in a global runs when the program may have changed them
		c.forgetAbsent()
	}
	c.push()
	for i, q := range e.Params {
		q.t = newVar()
		if q.TE != nil {
			q.t = c.typ(q.TE)
		}
		if want != nil && want.K == kFn {
			c.same(q.Pos, want.Args[i], q.t, "this parameter")
		}
		q.sym = c.define(q.Name, q.Pos, q.t)
		ps = append(ps, q.t)
	}
	c.fn = &fnCtx{ret: ret, route: savedFn != nil && savedFn.route}
	if prune(ret).K == kVar { // is there a result?
		n := len(e.Body.Stmts)
		if n == 0 {
			unify(ret, tyVoid)
		} else if ok, val := c.tail(e.Body.Stmts[n-1]); !(ok && val && !c.silent(e.Body.Stmts[n-1])) && !returnsValue(e.Body) {
			unify(ret, tyVoid)
		}
	}
	c.body(e.Body, ret, "this function")
	c.pop()
	c.fn, c.nonNone = savedFn, savedNar
	e.ret = ret
	return fnOf(ret, ps...)
}

func returnsValue(b *Block) bool {
	found := false
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() || found {
				return
			}
			switch x := v.Interface().(type) {
			case *ReturnStmt:
				found = found || x.X != nil
			case *Lambda, *FnStmt, *Sym, *Type, *Variant, *big.Int:
				return
			}
			walk(v.Elem())
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		}
	}
	walk(reflect.ValueOf(b))
	return found
}

// --- match ---

func (c *checker) match(e *Match, want *Type, val bool) (*Type, bool) {
	t := c.raw(e.X, nil)
	if c.nonNone[c.path(e.X)] {
		t = c.check(e.X, nil)
	}
	if t.K == kNever {
		t = newVar()
		c.conv(&e.X, t, "")
	} else if t.K == kVoid {
		t = c.err(e.X.P(), "", "this expression has no value")
	}
	before := c.nonNone
	path := c.path(e.X)
	noneSeen, covered := false, false
	var rows [][]*Pattern // the arms without a guard
	var res *Type
	div := len(e.Arms) > 0
	var out map[string]bool
	outSet := false
	if val {
		res = tyNever
	}
	for _, a := range e.Arms {
		c.push()
		c.nonNone = before
		if covered {
			c.err(a.Pos, "", "this arm can never be reached")
		}
		nonePat := false
		c.alternatives(a.Pats, func(q *Pattern) {
			c.pattern(q, t, noneSeen)
			nonePat = nonePat || q.Kind == "none"
		})
		if t.K == kOpt && !nonePat && path != "" {
			strict := noneSeen
			for _, q := range a.Pats {
				strict = strict || q.Kind != "bind" && q.Kind != "wild"
			}
			if strict {
				c.know([]string{path})
			}
		}
		if a.Guard != nil {
			c.cond(&a.Guard)
			yes, _ := c.facts(a.Guard)
			c.know(yes)
		} else {
			for _, q := range a.Pats {
				noneSeen = noneSeen || q.Kind == "none"
				covered = covered || irrefutable(q)
				rows = append(rows, []*Pattern{q})
			}
		}
		var armDiv bool
		if val {
			var at *Type
			w := want
			if w == nil && res.K != kNever {
				w = res
			}
			at, armDiv = c.valueBlock(a.Body, w)
			if j := join(res, at); j != nil {
				res = prune(j)
			} else {
				c.err(a.Body.Pos, "", "the arms have different types: %s and %s", res, at)
				res = tyErr
			}
		} else {
			armDiv = c.block(a.Body)
		}
		div = div && armDiv
		if !armDiv {
			if !outSet {
				out, outSet = c.nonNone, true
			} else {
				c.merge(out, false, c.nonNone, false)
				out = c.nonNone
			}
		}
		c.pop()
	}
	c.nonNone = before
	if outSet {
		c.nonNone = out
	}
	if !covered && t.K != kErr {
		if missing := uncovered(rows, []*Type{t}); missing == nil {
		} else if inner := t; val || inner.K == kEnum || inner.K == kOpt && inner.elem().K == kEnum {
			c.err(e.pos, "add an arm for it, or `_ => ...`", "this match does not handle `%s`", missing[0])
		} else {
			div = false
		}
	}
	if val {
		for _, a := range e.Arms {
			c.convBlock(a.Body, res)
		}
		e.t = res
		return res, div
	}
	e.t = tyVoid
	return tyVoid, div
}

// altNames are the names that the alternatives of a pattern bind: `Circle(r) | Ball(r)`. The first one declares
// them, and each of the others binds the same names with the same types.
type altNames struct {
	names map[string]*Sym
	first bool
	bound map[string]bool // by the alternative that is being checked
	outer *altNames
}

func (c *checker) alternatives(qs []*Pattern, check func(q *Pattern)) {
	if len(qs) == 1 {
		check(qs[0])
		return
	}
	a := &altNames{names: map[string]*Sym{}, outer: c.alts}
	c.alts = a
	defer func() { c.alts = a.outer }()
	for i, q := range qs {
		a.first, a.bound = i == 0, map[string]bool{}
		check(q)
		for _, n := range slices.Sorted(maps.Keys(a.names)) {
			if !a.bound[n] && a.names[n].t.K != kErr {
				c.err(q.Pos, "every alternative must bind the same names: use separate arms, or `_` for values you don't need", "this alternative does not bind `%s`", n)
			}
		}
	}
}

// bindName declares a name of a pattern, or finds it if an alternative before this one has declared it.
func (c *checker) bindName(name string, p Pos, t *Type) *Sym {
	a := c.alts
	if a == nil {
		return c.define(name, p, t)
	}
	if !a.first {
		s := a.names[name]
		if s == nil {
			c.err(p, "every alternative must bind the same names: use separate arms, or `_` for values you don't need", "the first alternative does not bind `%s`", name)
			return c.define(name, p, tyErr)
		}
		if !unify(s.t, t) {
			c.err(p, "use separate arms", "`%s` is %s here, but %s in the first alternative", name, t, s.t)
		}
		a.bound[name] = true
		return s
	}
	c.alts = a.outer
	s := c.bindName(name, p, t)
	c.alts = a
	a.names[name], a.bound[name] = s, true
	return s
}

func bindsNames(q *Pattern) bool {
	for _, s := range q.Subs {
		if bindsNames(s) {
			return true
		}
	}
	return q.Kind == "bind"
}

func irrefutable(q *Pattern) bool {
	return !q.opt && (q.Kind == "wild" || q.Kind == "bind" || q.Kind == "tuple" && allIrrefutable(q.Subs))
}

func allIrrefutable(qs []*Pattern) bool {
	for _, q := range qs {
		if !irrefutable(q) {
			return false
		}
	}
	return true
}

// uncovered returns an example value that no row of patterns matches, as text, or nil.
func uncovered(rows [][]*Pattern, ts []*Type) []string {
	if len(ts) == 0 {
		if len(rows) == 0 {
			return []string{}
		}
		return nil
	}
	for i, r := range rows {
		if r[0].Kind == "or" { // one row for each alternative
			var more [][]*Pattern
			for _, s := range r[0].Subs {
				more = append(more, append([]*Pattern{s}, r[1:]...))
			}
			return uncovered(slices.Concat(rows[:i], more, rows[i+1:]), ts)
		}
	}
	// take keeps the rows whose first pattern can match one form of the value, and puts
	// the patterns for its parts in front.
	any := &Pattern{Kind: "wild"}
	take := func(parts []*Type, match func(q *Pattern) ([]*Pattern, bool)) []string {
		var sub [][]*Pattern
		for _, r := range rows {
			q := r[0]
			ps, ok := []*Pattern(nil), (q.Kind == "wild" || q.Kind == "bind") && !q.some
			if !ok {
				ps, ok = match(q)
			}
			for ok && len(ps) < len(parts) {
				ps = append(slices.Clone(ps), any)
			}
			if ok {
				sub = append(sub, append(slices.Clone(ps), r[1:]...))
			}
		}
		return uncovered(sub, append(slices.Clone(parts), ts[1:]...))
	}
	form := func(name string, n int, w []string) []string {
		if n > 0 {
			name += "(" + strings.Join(w[:n], ", ") + ")"
		}
		return append([]string{name}, w[n:]...)
	}
	t := prune(ts[0])
	if !slices.ContainsFunc(rows, func(r []*Pattern) bool { return r[0].some || r[0].Kind != "wild" && r[0].Kind != "bind" }) {
		// nothing looks inside this value, so don't either (its type may be recursive)
		t = tyInt
	}
	fieldTypes := func(ps []*Param) (r []*Type) {
		for _, q := range ps {
			r = append(r, q.t)
		}
		return
	}
	switch t.K {
	case kOpt:
		if w := take(nil, func(q *Pattern) ([]*Pattern, bool) { return nil, q.Kind == "none" }); w != nil {
			return form("none", 0, w)
		}
		return take([]*Type{t.Args[0]}, func(q *Pattern) ([]*Pattern, bool) {
			inner := *q
			inner.opt, inner.some = false, false
			return []*Pattern{&inner}, q.Kind != "none"
		})
	case kEnum:
		for _, v := range t.Enum.Variants {
			w := take(fieldTypes(v.Fields), func(q *Pattern) ([]*Pattern, bool) { return q.Subs, q.variant == v })
			if w != nil {
				return form(v.Name, len(v.Fields), w)
			}
		}
		return nil
	case kBool:
		for _, b := range []bool{false, true} {
			w := take(nil, func(q *Pattern) ([]*Pattern, bool) {
				l, ok := q.Lit.(*BoolLit)
				return nil, ok && l.V == b
			})
			if w != nil {
				return form(fmt.Sprint(b), 0, w)
			}
		}
		return nil
	case kTuple:
		if w := take(t.Args, func(q *Pattern) ([]*Pattern, bool) { return q.Subs, q.Kind == "tuple" }); w != nil {
			return form("", len(t.Args), w)
		}
		return nil
	}
	if w := take(nil, func(*Pattern) ([]*Pattern, bool) { return nil, false }); w != nil {
		return form("_", 0, w)
	}
	return nil
}

// pattern checks one pattern against a value of type t.
func (c *checker) pattern(q *Pattern, t *Type, noneSeen bool) {
	t = prune(t)
	if q.Kind == "or" {
		q.t = t
		c.alternatives(q.Subs, func(s *Pattern) { c.pattern(s, t, false) })
		return
	}
	if t.K == kOpt && q.Kind != "none" && q.Kind != "wild" {
		if q.Kind == "bind" && c.patVariant(q, t.elem()) == nil {
			if q.some = noneSeen; q.some {
				t = t.elem()
			}
			q.t = t
			q.sym = c.bindName(q.Name, q.Pos, t)
			return
		}
		q.opt = true
		t = t.elem()
	}
	q.t = t
	if t.K == kErr {
		if q.Kind == "bind" {
			q.sym = c.bindName(q.Name, q.Pos, tyErr)
		}
		for _, s := range q.Subs {
			c.pattern(s, tyErr, false)
		}
		return
	}
	switch q.Kind {
	case "none":
		if t.K != kOpt {
			c.err(q.Pos, "", "this value is %s, which is never none", t)
		}
	case "lit":
		c.check(q.Lit, t)
		if t.K == kVar {
			unify(t, q.Lit.Type())
		}
		c.conv(&q.Lit, t, "this pattern")
	case "bind":
		if v := c.patVariant(q, t); v != nil {
			q.Kind, q.variant = "variant", v
			return
		}
		if q.Name[0] >= 'A' && q.Name[0] <= 'Z' && t.K == kEnum {
			c.err(q.Pos, "", "enum `%s` has no variant `%s`", t, q.Name)
		}
		q.sym = c.bindName(q.Name, q.Pos, t)
	case "tuple":
		if t.K == kVar {
			var ts []*Type
			for range q.Subs {
				ts = append(ts, newVar())
			}
			unify(t, tupleOf(ts...))
			t = prune(t)
			q.t = t
		}
		if t.K != kTuple || len(t.Args) != len(q.Subs) {
			c.err(q.Pos, "", "a pattern of %d values does not match %s", len(q.Subs), t)
			t = nil
		}
		for i, s := range q.Subs {
			if t == nil {
				c.pattern(s, tyErr, false)
			} else {
				c.pattern(s, t.Args[i], false)
			}
		}
	case "variant":
		v := c.patVariant(q, t)
		if v == nil {
			if q.Name == "Some" || q.Name == "some" {
				c.err(q.Pos, "match `none` first; then a plain name `v => ...` is the value", "there is no `%s`", q.Name)
			} else if t.K == kEnum {
				c.err(q.Pos, "", "enum `%s` has no variant `%s`", t, q.Name)
			} else {
				c.err(q.Pos, "", "`%s(...)` does not match a value of type %s", q.Name, t)
			}
			for _, s := range q.Subs {
				c.pattern(s, tyErr, false)
			}
			return
		}
		q.variant = v
		if q.Parens && len(q.Subs) != len(v.Fields) {
			c.err(q.Pos, "use `_` for values you don't need", "variant `%s` has %d value(s), but the pattern has %d", v.Name, len(v.Fields), len(q.Subs))
		}
		for i, s := range q.Subs {
			if i < len(v.Fields) {
				c.pattern(s, v.Fields[i].t, false)
			} else {
				c.pattern(s, tyErr, false)
			}
		}
	}
}

func (c *checker) patVariant(q *Pattern, t *Type) *Variant {
	if t = prune(t); t.K != kEnum || q.Enum != "" && q.Enum != t.Enum.Name {
		return nil
	}
	for _, v := range t.Enum.Variants {
		if v.Name == q.Name {
			return v
		}
	}
	return nil
}

func variantGo(v *Variant) string { return "v_" + v.enum.Name + "_" + v.Name }
