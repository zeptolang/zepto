package main

import (
	"slices"
	"strings"
)

// A change to a copy of a part of a row is lost if nobody looks at the copy afterwards: the author
// meant the row. This file finds such changes. A variable that holds a copy is followed through the
// code in the order in which it runs. Every mention of it is one of three things:
//   - a change of what it holds (p.qty = 7, p.tags.append(x), p.bump());
//   - a look at a value in it that cannot change itself (p.qty, len(p.tags));
//   - an escape: it gets another owner (return p, out.append(p), f(p)), who may look at it at any time.
// A change is lost if the copy never escapes and no look can run after the change. Tests for `none`
// do not count as looks. Where the code is too clever to be sure, the change counts as seen.

type lostKind int

const (
	lostOther lostKind = iota // the value escapes, or a change of it is looked at
	lostLooks                 // it is only looked at
	lostPure                  // it is changed, and nothing else comes of it
)

// held is a copy, with all variables that refer to it or to a part of it.
type held struct {
	loops   int // loops around the place where it was made
	fns     int // functions around it
	escapes bool
	changes []lostEvent
	looks   []lostEvent
}

type lostEvent struct {
	n     int   // when, in the order of the code
	loops []int // the loops around it
	pos   Pos
	name  string
}

type lostWalk struct {
	f     *lostFinder
	vars  map[*Sym]*held
	all   []*held
	loops []int
	fns   int
	n     int
	own   *held // looks at it are part of a change of it: p.qty = p.qty + 1
}

type lostFinder struct {
	c     *checker
	kinds map[*Sym]lostKind
	parts map[*FnDecl]int // 1: gives back a part of a row, 2: does not
}

func (c *checker) lostChanges() {
	f := &lostFinder{c: c, kinds: map[*Sym]lostKind{}, parts: map[*FnDecl]int{}}
	one := func(code any) {
		w := &lostWalk{f: f, vars: map[*Sym]*held{}}
		w.walk(code)
		for _, h := range w.all {
			if e := h.lost(); e != nil {
				c.err(e.pos, "change the part through the row, as in `row.parts[i].qty += 1` or `row.tags.append(x)`, or put the changed copy back: `row.part = "+e.name+"`",
					"`%s` is a copy of a part of a row, so this change is lost", e.name)
			}
		}
		f.temporary(code)
	}
	one(c.prog)
	visitMethods(c.prog, func(m *FnDecl) { one(m) })
}

// lost returns the first change that nobody sees.
func (h *held) lost() *lostEvent {
	if h.escapes {
		return nil
	}
	for i := range h.changes {
		e := &h.changes[i]
		seen := slices.ContainsFunc(h.looks, func(l lostEvent) bool {
			// later, or in a loop that is inside the life of the copy and comes round again
			return l.n > e.n || len(l.loops) > h.loops && len(e.loops) > h.loops && l.loops[h.loops] == e.loops[h.loops]
		})
		if !seen {
			return e
		}
	}
	return nil
}

// kind tells what a function does with the value of a parameter, or a method with its self.
func (f *lostFinder) kind(fn *FnDecl, s *Sym) lostKind {
	if s == nil || fn.Body == nil {
		return lostOther
	}
	if k, ok := f.kinds[s]; ok {
		return k
	}
	f.kinds[s] = lostOther // while it is looked at: a function that calls itself is not trusted
	w := &lostWalk{f: f, vars: map[*Sym]*held{}}
	h := w.hold(s)
	w.walk(fn.Body)
	switch {
	case h.escapes:
	case len(h.changes) == 0:
		f.kinds[s] = lostLooks
	case !slices.ContainsFunc(h.changes, func(e lostEvent) bool {
		return (&held{loops: h.loops, changes: []lostEvent{e}, looks: h.looks}).lost() == nil
	}):
		f.kinds[s] = lostPure
	}
	return f.kinds[s]
}

func unconv(e Expr) Expr {
	for cv, ok := e.(*Conv); ok; cv, ok = e.(*Conv) {
		e = cv.X
	}
	return e
}

// start returns what an expression like f(x)!.parts[0] begins with: here the call of f.
func start(e Expr) Expr {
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
		default:
			return e
		}
	}
}

// callee returns the function or method of the program that is called.
func callee(x *Call) *FnDecl {
	if id, ok := x.Fn.(*Ident); ok && id.Sym != nil {
		return id.Sym.fn
	}
	return x.method
}

// calledCopy reports whether a call gives back a copy of something in a row, and names what was called.
func (f *lostFinder) calledCopy(x *Call) (string, bool) {
	if name, ok := copyOfRow(x); ok {
		return name, true
	}
	if fn := callee(x); fn != nil && x.t != nil && clonable(x.t) && f.givesPart(fn) {
		return fn.Name, true
	}
	return "", false
}

// givesPart reports whether everything a function returns is a part of a row, hence a copy, or new.
func (f *lostFinder) givesPart(fn *FnDecl) bool {
	if v := f.parts[fn]; v != 0 || fn.Body == nil {
		return v == 1
	}
	f.parts[fn] = 2
	made, changed := map[*Sym]Expr{}, map[*Sym]bool{}
	visit(fn.Body, func(n any) bool {
		switch n := n.(type) {
		case *LetStmt:
			if n.Pat.sym != nil {
				made[n.Pat.sym] = n.X
			}
		case *AssignStmt:
			for _, t := range n.Targets {
				if id, ok := t.(*Ident); ok {
					changed[id.Sym] = true
				}
			}
		}
		return true
	})
	part, other := false, false
	visit(fn.Body, func(n any) bool {
		switch n := n.(type) {
		case *Lambda, *FnStmt:
			return false
		case *ReturnStmt:
			x := unconv(n.X)
			if id, ok := x.(*Ident); ok && made[id.Sym] != nil && !changed[id.Sym] {
				x = unconv(made[id.Sym])
			}
			if f.fromRow(x) {
				part = true
			} else if !f.fresh(x) {
				other = true
			}
		}
		return true
	})
	if part && !other {
		f.parts[fn] = 1
	}
	return f.parts[fn] == 1
}

// fresh reports whether an expression surely is no reference to something that exists elsewhere.
func (f *lostFinder) fresh(e Expr) bool {
	fresh := func(xs []Expr) bool { // nothing in it is shared
		return !slices.ContainsFunc(xs, func(x Expr) bool { return x.Type() == nil || carries(x.Type()) && !f.fresh(x) })
	}
	switch x := unconv(e).(type) {
	case nil, *NoneLit:
		return true
	case *ListLit:
		return fresh(x.Xs)
	case *SetLit:
		return fresh(x.Xs)
	case *MapLit:
		return fresh(x.Vals)
	case *Call:
		id, ok := x.Fn.(*Ident)
		return ok && (id.Sym == nil && id.Name == "fail" || f.c.prog.structNamed(id.Name) && fresh(callArgs(x)))
	}
	return false
}

// partOrNew reports whether all values are copies of parts of rows or new, and at least one is a copy.
func (f *lostFinder) partOrNew(xs ...Expr) bool {
	return slices.ContainsFunc(xs, f.fromRow) && !slices.ContainsFunc(xs, func(x Expr) bool { return !f.fromRow(x) && !f.fresh(x) })
}

func (p *Program) structNamed(name string) bool {
	return slices.ContainsFunc(p.Structs, func(s *StructDecl) bool { return s.Name == name && !s.Table })
}

// fromRow reports whether an expression gives a copy of a part of a row, or a new list of such copies.
func (f *lostFinder) fromRow(e Expr) bool {
	e = unconv(e)
	if e == nil || e.Type() == nil {
		return false
	}
	if rowField(e) != nil {
		return true
	}
	switch x := e.(type) {
	case *Coalesce:
		return f.partOrNew(x.X, x.D)
	case *Slice:
		return clonable(x.t) && f.fromRow(x.X)
	case *Binary:
		return clonable(x.t) && f.partOrNew(x.L, x.R)
	case *If:
		return clonable(x.t) && x.Else != nil && f.partOrNew(blockValue(x.Then), blockValue(x.Else))
	case *Comp: // [p for p in row.parts if ...]
		if x.Kind != 'l' || len(x.Clauses) == 0 || x.Val.Type() == nil || !clonable(x.Val.Type()) {
			return false
		}
		s := rootSym(x.Val)
		return s != nil && slices.ContainsFunc(x.Clauses, func(cl *CompClause) bool {
			return slices.ContainsFunc(patSyms(cl.Names), func(q *LetPat) bool { return q.sym == s }) && f.fromRow(cl.In)
		})
	}
	if root := start(e); root != e && clonable(e.Type()) {
		return rowField(root) == nil && f.fromRow(root)
	}
	if call, ok := e.(*Call); ok {
		if _, ok := f.calledCopy(call); ok {
			return true
		}
		if fl, ok := call.Fn.(*Field); ok { // row.by.items()
			return rowField(fl.X) != nil && fl.X.Type() != nil && tableOf(fl.X.Type()) == nil
		}
	}
	return false
}

// blockValue returns the value of a block that is nothing but a value, or the block's last statement's.
func blockValue(b *Block) Expr {
	if len(b.Stmts) > 0 {
		if x, ok := b.Stmts[len(b.Stmts)-1].(*ExprStmt); ok {
			return x.X
		}
	}
	return &Ident{} // something unknown
}

func patSyms(p *LetPat) []*LetPat {
	if p == nil {
		return nil
	}
	r := []*LetPat{}
	if p.sym != nil {
		r = append(r, p)
	}
	for _, q := range p.Subs {
		r = append(r, patSyms(q)...)
	}
	return r
}

// temporary refuses changes of a copy that does not even have a name: sorted(row.parts)[0].qty = 1.
func (f *lostFinder) temporary(code any) {
	temp := func(e Expr, at Pos) {
		what := ""
		switch x := start(e).(type) {
		case *Call:
			if name, ok := f.calledCopy(x); ok {
				what = "`" + name + "`"
			}
		case *Slice:
			what = "a slice"
		case *Coalesce, *Binary, *If, *Comp:
			what = "this expression"
		}
		if _, ok := start(e).(*Call); what != "" && (ok || f.fromRow(start(e))) {
			f.c.err(at, "change the part through the row, as in `row.parts[i].qty += 1`, or keep the copy in a variable, change it and put it back",
				"%s gives a copy of what is in the row, so this change is lost", what)
		}
	}
	visit(code, func(n any) bool {
		switch n := n.(type) {
		case *AssignStmt:
			for _, t := range n.Targets {
				if _, plain := t.(*Ident); !plain {
					temp(t, n.pos)
				}
			}
		case *ExprStmt:
			if call, ok := n.X.(*Call); ok {
				for _, e := range f.changed(call) {
					temp(e, n.pos)
				}
			}
		}
		return true
	})
}

// changed returns what a call changes and does nothing else with, when its result is not used.
func (f *lostFinder) changed(x *Call) (r []Expr) {
	switch fn := x.Fn.(type) {
	case *Field:
		if x.method == nil {
			if t := fn.X.Type(); changing[fn.Name] && t != nil && slices.Contains([]Kind{kList, kMap, kSet}, prune(t).K) {
				r = append(r, fn.X)
			}
			return r
		}
	case *Ident:
		if fn.Sym == nil {
			if strings.HasPrefix(fn.Name, "heap") && len(x.Args) > 0 {
				r = append(r, x.Args[0])
			}
			return r
		}
	default:
		return nil
	}
	fn, args := callee(x), x.argv
	if fn == nil {
		return nil
	}
	if fn.Self && x.method != nil && len(args) > 0 {
		if f.kind(fn, fn.sym) == lostPure {
			r = append(r, args[0])
		}
		args = args[1:]
	}
	for i, a := range args {
		if i < len(fn.Params) && a != nil && a.Type() != nil && clonable(a.Type()) && f.kind(fn, fn.Params[i].sym) == lostPure {
			r = append(r, a)
		}
	}
	return r
}

// --- the walk ---

func (w *lostWalk) hold(s *Sym) *held {
	h := &held{loops: len(w.loops), fns: w.fns}
	w.all = append(w.all, h)
	w.vars[s] = h
	return h
}

func (w *lostWalk) event(pos Pos, name string) lostEvent {
	w.n++
	return lostEvent{n: w.n, loops: slices.Clone(w.loops), pos: pos, name: name}
}

// path returns the copy that an expression like p.parts[0] belongs to.
func (w *lostWalk) path(e Expr) *held {
	if s := rootSym(e); s != nil {
		return w.vars[s]
	}
	return nil
}

func (w *lostWalk) walk(n any) { visit(n, w.node) }

// indexes walks what stands between the brackets of p.parts[i].tags[j].
func (w *lostWalk) indexes(e Expr) {
	for {
		switch x := e.(type) {
		case *Conv:
			e = x.X
		case *Field:
			e = x.X
		case *Index:
			w.walk(x.I)
			e = x.X
		case *Unwrap:
			e = x.X
		default:
			return
		}
	}
}

func (w *lostWalk) escape(h *held) { h.escapes = true }

func (w *lostWalk) look(h *held, e Expr) {
	if h.fns != w.fns {
		w.escape(h) // a function value runs at any time
	} else if h != w.own {
		h.looks = append(h.looks, w.event(e.P(), ""))
	}
}

func (w *lostWalk) change(h *held, e Expr, at Pos) {
	if h.fns != w.fns {
		w.escape(h)
		return
	}
	name := ""
	if id := rootIdent(e); id != nil {
		name = id.Name
	}
	h.changes = append(h.changes, w.event(at, name))
}

func rootIdent(e Expr) *Ident {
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
			return x
		default:
			return nil
		}
	}
}

// bind gives names to a value: new copies, or further names for parts of a copy. It reports whether
// that is all there is to say about the value.
func (w *lostWalk) bind(p *LetPat, x Expr, elem bool) bool {
	x = unconv(x)
	if t, ok := x.(*TupleLit); ok && !elem && p.sym == nil && len(t.Xs) == len(p.Subs) {
		for i, q := range p.Subs {
			if !w.bind(q, t.Xs[i], false) {
				w.walk(t.Xs[i])
			}
		}
		return true
	}
	if h := w.path(x); h != nil {
		names := patSyms(p)
		if len(names) == 0 || p.sym == nil || h.fns != w.fns {
			return false
		}
		w.indexes(x)
		if p.t != nil && clonable(p.t) {
			w.vars[p.sym] = h
		} else {
			w.look(h, x)
		}
		return true
	}
	if w.f.fromRow(x) {
		w.walk(x)
		for _, q := range patSyms(p) {
			if q.t != nil && clonable(q.t) {
				w.hold(q.sym)
			}
		}
		return true
	}
	return false
}

func (w *lostWalk) bindPattern(q *Pattern, h *held) {
	if q.sym != nil && q.sym.t != nil && clonable(q.sym.t) {
		if h != nil {
			w.vars[q.sym] = h
		} else {
			w.hold(q.sym)
		}
	}
	for _, s := range q.Subs {
		w.bindPattern(s, h)
	}
}

func (w *lostWalk) loop(f func()) {
	w.n++
	w.loops = append(w.loops, w.n)
	f()
	w.loops = w.loops[:len(w.loops)-1]
}

func (w *lostWalk) node(n any) bool {
	switch n := n.(type) {
	case *RouteDecl: // tags: [str] = tags_of is like let tags = tags_of(...)
		for i, p := range n.Params {
			if p.callFn == nil || !clonable(p.t) || !w.f.givesPart(p.callFn) {
				continue
			}
			h := w.hold(p.sym)
			h.escapes = slices.ContainsFunc(n.Params[i+1:], func(o *Param) bool { // given to another function
				return slices.ContainsFunc(o.args, func(a *routeArg) bool { return a.p.Name == p.Name })
			})
		}
	case *LetStmt:
		return !w.bind(n.Pat, n.X, false)
	case *WhileStmt:
		w.loop(func() { w.walk(n.Cond); w.walk(n.Body) })
		return false
	case *ForStmt:
		if h := w.path(n.In); h != nil && (n.Pat.t == nil || !clonable(n.Pat.t)) && !carriesAny(n.Pat) {
			w.indexes(n.In)
			w.look(h, n.In)
			w.loop(func() { w.walk(n.Body) })
			return false
		}
		w.loop(func() {
			// the list is read once, before the loop, but a copy made here is new in every round
			if !w.bind(n.Pat, n.In, true) {
				w.walk(n.In)
			}
			w.walk(n.Body)
		})
		return false
	case *Comp:
		w.loop(func() {
			for _, cl := range n.Clauses {
				if h := w.path(cl.In); h != nil && !carriesAny(cl.Names) {
					w.indexes(cl.In)
					w.look(h, cl.In)
				} else if !w.bind(cl.Names, cl.In, true) {
					w.walk(cl.In)
				}
				for _, x := range cl.Ifs {
					w.walk(x)
				}
			}
			if n.Key != nil {
				w.walk(n.Key)
			}
			w.walk(n.Val)
		})
		return false
	case *Lambda, *FnStmt:
		w.fns++
		if l, ok := n.(*Lambda); ok {
			w.walk(l.Body)
		} else {
			w.walk(n.(*FnStmt).F.Body)
		}
		w.fns--
		return false
	case *Match:
		h := w.path(n.X)
		row := h == nil && w.f.fromRow(n.X)
		if h != nil && clonable(n.X.Type()) {
			w.indexes(n.X)
		} else {
			w.walk(n.X)
		}
		for _, a := range n.Arms {
			if h != nil || row {
				for _, q := range a.Pats {
					w.bindPattern(q, h)
				}
			}
			if a.Guard != nil {
				w.walk(a.Guard)
			}
			w.walk(a.Body)
		}
		return false
	case *AssignStmt:
		w.assign(n)
		return false
	case *ExprStmt:
		call, ok := n.X.(*Call)
		if !ok {
			return true
		}
		changed := w.f.changed(call)
		changed = slices.DeleteFunc(changed, func(e Expr) bool { return w.path(e) == nil })
		if len(changed) == 0 {
			return true
		}
		for _, e := range changed {
			w.indexes(e)
		}
		was := w.own
		w.own = w.path(changed[0])
		for _, a := range callArgs(call) {
			if !slices.ContainsFunc(changed, func(e Expr) bool { return unconv(e) == unconv(a) }) {
				w.walk(a)
			}
		}
		w.own = was
		for _, e := range changed {
			w.change(w.path(e), e, n.pos)
		}
		return false
	case *Compare:
		if slices.ContainsFunc(n.Xs, func(x Expr) bool { return isNone(unconv(x)) }) {
			for _, x := range n.Xs {
				if w.path(x) != nil {
					w.indexes(x)
				} else {
					w.walk(x)
				}
			}
			return false
		}
		for _, x := range n.Xs {
			w.lookAt(x)
		}
		return false
	case *FmtPart:
		for _, s := range n.Spec {
			w.walk(s)
		}
		if n.X != nil {
			w.lookAt(n.X)
		}
		return false
	case *Call:
		w.call(n)
		return false
	case *Ident, *Field, *Index, *Unwrap:
		e := n.(Expr)
		h := w.path(e)
		if h == nil {
			return true
		}
		w.indexes(e)
		if e.Type() == nil || carries(e.Type()) {
			w.escape(h)
		} else {
			w.look(h, e)
		}
		return false
	}
	return true
}

func carriesAny(p *LetPat) bool {
	return p != nil && slices.ContainsFunc(patSyms(p), func(q *LetPat) bool { return q.t == nil || carries(q.t) })
}

// lookAt is a place where a value is only looked at, also if it is a list or a struct: f"{p}", p == q.
func (w *lostWalk) lookAt(e Expr) {
	if h := w.path(e); h != nil {
		w.indexes(e)
		w.look(h, e)
	} else {
		w.walk(e)
	}
}

func callArgs(x *Call) []Expr {
	r := slices.Clone(x.Args)
	for _, a := range x.Named {
		r = append(r, a.X)
	}
	return r
}

func (w *lostWalk) assign(n *AssignStmt) {
	was := w.own
	for _, t := range n.Targets {
		if h := w.path(t); h != nil {
			w.own = h
		}
	}
	if n.X != nil {
		w.walk(n.X)
	}
	w.own = was
	for _, t := range n.Targets {
		h := w.path(t)
		id, plain := t.(*Ident)
		switch {
		case h == nil:
			w.walk(t)
		case plain && (n.Op != "+" && n.Op != "|" || !clonable(id.t)):
			w.escape(h) // the name gets another value
		default:
			w.indexes(t)
			w.change(h, t, n.pos)
		}
	}
}

func (w *lostWalk) call(n *Call) {
	fnArg := slices.ContainsFunc(n.argv, func(a Expr) bool { return a != nil && a.Type() != nil && prune(a.Type()).K == kFn })
	plain := n.t != nil && !carries(n.t) && !fnArg
	fn := callee(n)
	f, isField := n.Fn.(*Field)
	if isField {
		switch h := w.path(f.X); {
		case h == nil:
			w.walk(f.X)
		case n.method != nil:
			w.indexes(f.X)
			if plain && w.f.kind(n.method, n.method.sym) == lostLooks {
				w.look(h, f.X)
			} else {
				w.escape(h)
			}
		default:
			w.indexes(f.X)
			if !changing[f.Name] && (plain || f.Name == "copy") {
				w.look(h, f.X)
			} else {
				w.escape(h)
			}
		}
	} else if _, named := n.Fn.(*Ident); !named {
		w.walk(n.Fn)
	} else if h := w.path(n.Fn); h != nil {
		w.escape(h)
	}
	params := map[Expr]*Param{}
	if fn != nil {
		args := n.argv
		if fn.Self && n.method != nil && len(args) > 0 {
			args = args[1:]
		}
		for i, a := range args {
			if i < len(fn.Params) && a != nil {
				params[unconv(a)] = fn.Params[i]
			}
		}
	}
	id, _ := n.Fn.(*Ident)
	builtin := id != nil && id.Sym == nil && isBuiltin(id.Name) && !strings.HasPrefix(id.Name, "heap")
	for _, a := range callArgs(n) {
		h := w.path(a)
		if h == nil {
			w.walk(a)
			continue
		}
		p := params[unconv(a)]
		switch {
		case !carries(unconv(a).Type()), plain && builtin, plain && fn != nil && p != nil && w.f.kind(fn, p.sym) == lostLooks:
			w.lookAt(a)
		default:
			w.indexes(a)
			w.escape(h)
		}
	}
}
