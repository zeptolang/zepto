package main

import (
	"math/big"
	"reflect"
	"slices"
)

// Optimizations that let simple programs stay simple. None of them changes what a program does.

// visit calls f for every syntax node below v; f returns false to skip a node's children.
func visit(v any, f func(n any) bool) {
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			switch v.Interface().(type) {
			case *Sym, *Type, *Variant, *big.Int, *StructDecl, *EnumDecl:
				return
			}
			if v.Kind() == reflect.Pointer && !f(v.Interface()) {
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
	walk(reflect.ValueOf(v))
}

// --- sort only as much as is used ---

// "found.sort(key=...)" followed by nothing but "found[a:b]" and "len(found)" needs only the first b
// elements in order. topSorts finds such calls and notes b on them.
func topSorts(f *FnDecl) {
	type use struct {
		sorts  []*Call
		slices []*Slice
		other  bool
		defs   int
		early  []Pos // uses that are fine before the list is sorted: filling it, looping over it
	}
	uses := map[*Sym]*use{}
	of := func(s *Sym) *use {
		if uses[s] == nil {
			uses[s] = &use{}
		}
		return uses[s]
	}
	params := map[*Sym]bool{}
	for _, p := range f.Params {
		params[p.sym] = true
	}
	assigned := map[*Sym]bool{}
	fresh := func(e Expr) bool { // a new list that nothing else refers to
		if cv, ok := e.(*Conv); ok {
			e = cv.X
		}
		switch e := e.(type) {
		case *Comp, *ListLit:
			return true
		case *Ident:
			return e.code != "" // a table as a list
		case *Call:
			return e.freshList
		}
		return false
	}
	// the variable and whether it is only looked at in an allowed way
	local := func(e Expr) *Sym {
		if id, ok := e.(*Ident); ok && id.Sym != nil && id.Sym.fn == nil && id.alt == nil && !id.Unwrap {
			return id.Sym
		}
		return nil
	}
	var scan func(v any)
	scan = func(v any) {
		visit(v, func(n any) bool {
			switch n := n.(type) {
			case *LetStmt:
				if s := n.Pat.sym; s != nil {
					u := of(s)
					u.defs++
					u.other = u.other || !fresh(n.X)
				}
			case *AssignStmt:
				for _, t := range n.Targets {
					if s := local(t); s != nil {
						assigned[s] = true
						if len(n.Targets) == 1 && n.Op == "=" && fresh(n.X) { // found = [... for x in found if ...]
							of(s).early = append(of(s).early, n.pos)
							scan(n.X)
							return false
						}
						of(s).other = true
					}
				}
			case *ForStmt:
				if s := local(n.In); s != nil {
					of(s).early = append(of(s).early, n.pos)
					scan(n.Body)
					return false
				}
			case *CompClause:
				if s := local(n.In); s != nil {
					of(s).early = append(of(s).early, n.In.P())
					scan(n.Ifs)
					return false
				}
			case *Call:
				if _, inPlace := n.Fn.(*Field); n.sortsList && inPlace { // xs.sort(); sorted(xs) reads all of xs
					if s := local(n.argv[0]); s != nil {
						u := of(s)
						u.sorts = append(u.sorts, n)
						for _, a := range n.argv[1:] {
							scan(a)
						}
						return false
					}
				}
				if n.isLen && local(n.argv[0]) != nil {
					return false
				}
				if f, ok := n.Fn.(*Field); ok && n.method == nil && len(n.argv) > 0 && n.argv[0] == f.X && fills[f.Name] {
					if s := local(f.X); s != nil {
						of(s).early = append(of(s).early, f.NamePos)
						for _, a := range n.argv[1:] {
							scan(a)
						}
						return false
					}
				}
				for _, a := range n.argv { // what is really evaluated
					scan(a)
				}
				if n.argv != nil {
					return false
				}
			case *Slice:
				if s := local(n.X); s != nil && n.B != nil && n.Stp == nil {
					of(s).slices = append(of(s).slices, n)
					scan(n.A)
					scan(n.B)
					return false
				}
			case *Ident:
				if s := local(n); s != nil {
					of(s).other = true
				}
			}
			return true
		})
	}
	scan(f.Body)
	for _, u := range uses {
		if u.other || u.defs != 1 || len(u.sorts) == 0 || len(u.slices) == 0 {
			continue
		}
		limit := u.slices[0].B
		ok := bound(limit, params, assigned) && !inLoop(f.Body, u.sorts) && (len(u.sorts) == 1 || exclusive(f.Body, u.sorts))
		for _, p := range u.early {
			for _, c := range u.sorts {
				ok = ok && before(p, c.Fn.(*Field).NamePos)
			}
		}
		for _, s := range u.slices[1:] {
			ok = ok && sameBound(limit, s.B)
		}
		for _, c := range u.sorts {
			if ok {
				c.top = limit
			}
		}
	}
}

// fills are methods that change a list without giving it to anybody else.
var fills = map[string]bool{"append": true, "extend": true, "insert": true, "clear": true}

// bound accepts sums of numbers and parameters that never change, which can be computed early.
func bound(e Expr, params, assigned map[*Sym]bool) bool {
	switch e := e.(type) {
	case *IntLit:
		return e.V.Sign() >= 0
	case *Ident:
		return params[e.Sym] && !assigned[e.Sym] && !e.Unwrap
	case *Binary:
		return (e.Op == "+" || e.Op == "*") && e.goT == nil && prune(e.t).K == kInt && bound(e.L, params, assigned) && bound(e.R, params, assigned)
	}
	return false
}

func sameBound(a, b Expr) bool {
	switch a := a.(type) {
	case *IntLit:
		b, ok := b.(*IntLit)
		return ok && a.V.Cmp(b.V) == 0
	case *Ident:
		b, ok := b.(*Ident)
		return ok && a.Sym == b.Sym
	case *Binary:
		b, ok := b.(*Binary)
		return ok && a.Op == b.Op && sameBound(a.L, b.L) && sameBound(a.R, b.R)
	}
	return false
}

// exclusive reports whether at most one of the calls can run: each is in another branch of one if.
func exclusive(body *Block, calls []*Call) bool {
	contains := func(v any) (n int) {
		visit(v, func(x any) bool {
			if c, ok := x.(*Call); ok && slices.Contains(calls, c) {
				n++
			}
			return true
		})
		return
	}
	found := false
	visit(body, func(x any) bool {
		var parts []any
		switch x := x.(type) {
		case *WhileStmt, *ForStmt, *Lambda, *Comp:
			return contains(x) == 0
		case *If:
			for e := x; e != nil; {
				parts = append(parts, e.Then)
				next := (*If)(nil)
				if e.Else != nil {
					if len(e.Else.Stmts) == 1 {
						if es, ok := e.Else.Stmts[0].(*ExprStmt); ok {
							next, _ = es.X.(*If)
						}
					}
					if next == nil {
						parts = append(parts, e.Else)
					}
				}
				e = next
			}
		case *Match:
			for _, a := range x.Arms {
				parts = append(parts, a.Body)
			}
		default:
			return true
		}
		total := 0
		for _, p := range parts {
			n := contains(p)
			if n > 1 {
				return true
			}
			total += n
		}
		found = found || total == len(calls)
		return true
	})
	return found
}

// inLoop reports whether one of the calls may run more than once.
func inLoop(body *Block, calls []*Call) (yes bool) {
	visit(body, func(x any) bool {
		switch x.(type) {
		case *WhileStmt, *ForStmt, *Lambda, *Comp, *FnStmt:
			if !yes {
				visit(x, func(y any) bool {
					c, ok := y.(*Call)
					yes = yes || ok && slices.Contains(calls, c)
					return true
				})
			}
			return false
		}
		return true
	})
	return
}

func optimize(p *Program) {
	each := func(f *FnDecl) {
		topSorts(f)
		visit(f.Body, func(n any) bool { // sorted(xs, key=...)[:10]
			if s, ok := n.(*Slice); ok && s.B != nil && s.Stp == nil && !impure(s.B) {
				if c, ok := s.X.(*Call); ok && c.sortsList && c.freshList && !impure(c) {
					if l, ok := s.B.(*IntLit); ok && l.V.Sign() >= 0 {
						c.top = s.B
					} else if id, ok := s.B.(*Ident); ok && id.Sym != nil && !id.Unwrap {
						c.top = s.B
					}
				}
			}
			return true
		})
	}
	for _, f := range p.Fns {
		each(f)
	}
	for _, r := range p.Routes {
		each(r.fn)
	}
	for _, t := range p.Tests {
		each(t.fn)
	}
	visitMethods(p, each)
}

// --- requests that only read ---

// readOnly reports whether a route can't change anything that other requests see, so that it may run at
// the same time as others of its kind. When in doubt it says no.
func readOnly(r *RouteDecl, global map[*Sym]bool, constant map[*Sym]bool, defaults []Expr) bool {
	ok := true
	seen := map[*FnDecl]bool{}
	var fn func(f *FnDecl)
	check := func(v any) {
		visit(v, func(n any) bool {
			switch n := n.(type) {
			case *Ident:
				if n.Sym != nil && global[n.Sym] && n.Sym.fn == nil && !constant[n.Sym] {
					ok = false
				}
				if n.Sym != nil && n.Sym.fn != nil {
					fn(n.Sym.fn)
				}
				if n.alt != nil {
					ok = false
				}
			case *AssignStmt:
				for _, t := range n.Targets {
					if f := rowField(t); f != nil {
						ok = false
					}
				}
			case *Call:
				if n.method != nil {
					fn(n.method)
				}
				if n.Changes {
					ok = false
				}
				visitAll(n.argv, func(e Expr) { fnCheck(e, &ok, global, constant, fn) })
			case *Field:
				if n.goCode != nil || n.goVar != nil || n.alt != nil {
					ok = false
				}
			}
			return ok
		})
	}
	fn = func(f *FnDecl) {
		if !seen[f] && ok {
			seen[f] = true
			check(f.Body)
			for _, p := range f.Params {
				if p.Def != nil {
					check(p.Def)
				}
			}
		}
	}
	fn(r.fn)
	for _, p := range r.Params {
		if p.callFn != nil {
			fn(p.callFn)
		}
	}
	for _, d := range defaults { // a struct made by the route, or read from its body, runs them
		check(d)
	}
	return ok
}

// mayRepeat reports whether a route touches nothing but tables: no global variable that can change, no
// output, files, Go or fetch, in all code it can reach. Only such a route may run a second time after
// a password hash (runtime/web.go, routeRun). When in doubt it says no.
func mayRepeat(r *RouteDecl, global map[*Sym]bool, constant map[*Sym]bool, defaults []Expr) bool {
	ok := true
	outside := []string{"print", "eprint", "write_file", "append_file", "make_dir", "remove_file", "make_executable", "exit", "serve",
		"read_all", "read_lines", "read_line", "input", "__fetch", "send", "sleep"}
	seen := map[*FnDecl]bool{}
	var fn func(f *FnDecl)
	check := func(v any) {
		visit(v, func(n any) bool {
			switch n := n.(type) {
			case *Ident:
				if n.Sym != nil && global[n.Sym] && n.Sym.fn == nil && !constant[n.Sym] || n.alt != nil {
					ok = false
				}
				if n.Sym != nil && n.Sym.fn != nil {
					fn(n.Sym.fn)
				}
			case *Call:
				if id, is := n.Fn.(*Ident); is && id.Sym == nil && slices.Contains(outside, id.Name) {
					ok = false
				}
				if n.method != nil {
					fn(n.method)
				}
				visitAll(n.argv, func(e Expr) { fnCheck(e, &ok, global, constant, fn) })
			case *Field:
				if n.goCode != nil || n.goVar != nil || n.alt != nil {
					ok = false
				}
			}
			return ok
		})
	}
	fn = func(f *FnDecl) {
		if !seen[f] && ok {
			seen[f] = true
			check(f.Body)
			for _, p := range f.Params {
				if p.Def != nil {
					check(p.Def)
				}
			}
		}
	}
	fn(r.fn)
	for _, p := range r.Params {
		if p.callFn != nil {
			fn(p.callFn)
		}
	}
	for _, d := range defaults { // a struct made by the route, or read from its body, runs them
		check(d)
	}
	return ok
}

// fieldDefaults are the default values of the fields of all structs, tables and enum variants. Any
// route may run them (a constructor, a body read from JSON, parse_json), so readOnly and mayRepeat look
// at all of them. Defaults of parameters are seen with the functions and routes they belong to.
func fieldDefaults(p *Program) (ds []Expr) {
	add := func(fs []*Param) {
		for _, f := range fs {
			if f.Def != nil {
				ds = append(ds, f.Def)
			}
		}
	}
	for _, s := range p.Structs {
		add(s.Fields)
	}
	for _, e := range p.Enums {
		for _, v := range e.Variants {
			add(v.Fields)
		}
	}
	return
}

func visitAll(es []Expr, f func(Expr)) {
	for _, e := range es {
		f(e)
	}
}

// fnCheck looks at arguments the checker added, which are not part of the source.
func fnCheck(e Expr, ok *bool, global, constant map[*Sym]bool, fn func(*FnDecl)) {
	if id, is := e.(*Ident); is && id.Sym != nil && global[id.Sym] && id.Sym.fn == nil && !constant[id.Sym] {
		*ok = false
	}
}

func immutable(t *Type) bool {
	t = prune(t)
	switch t.K {
	case kInt, kFloat, kBool, kStr, kBig, kHtml:
		return true
	case kTuple, kOpt:
		return !slices.ContainsFunc(t.Args, func(a *Type) bool { return !immutable(a) })
	}
	return false
}

// globalsOf lists the global variables, and those that never change after the start.
func globalsOf(p *Program) (global, constant map[*Sym]bool) {
	global, constant = map[*Sym]bool{}, map[*Sym]bool{}
	var names func(q *LetPat)
	names = func(q *LetPat) {
		if q.sym != nil {
			global[q.sym] = true
			constant[q.sym] = immutable(q.sym.t)
		}
		for _, s := range q.Subs {
			names(s)
		}
	}
	for _, l := range p.Lets {
		names(l.Pat)
	}
	visit(p, func(n any) bool {
		if a, ok := n.(*AssignStmt); ok {
			for _, t := range a.Targets {
				if id, ok := t.(*Ident); ok && global[id.Sym] {
					constant[id.Sym] = false
				}
			}
		}
		return true
	})
	for _, r := range p.Routes {
		visit(r.Body, func(n any) bool {
			if a, ok := n.(*AssignStmt); ok {
				for _, t := range a.Targets {
					if id, ok := t.(*Ident); ok && global[id.Sym] {
						constant[id.Sym] = false
					}
				}
			}
			return true
		})
	}
	visitMethods(p, func(m *FnDecl) {
		visit(m.Body, func(n any) bool {
			if a, ok := n.(*AssignStmt); ok {
				for _, t := range a.Targets {
					if id, ok := t.(*Ident); ok && global[id.Sym] {
						constant[id.Sym] = false
					}
				}
			}
			return true
		})
	})
	return
}

func visitMethods(p *Program, f func(*FnDecl)) {
	for _, s := range p.Structs {
		for _, m := range s.Methods {
			f(m)
		}
	}
	for _, e := range p.Enums {
		for _, m := range e.Methods {
			f(m)
		}
	}
}
