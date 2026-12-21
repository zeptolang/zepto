package main

// The native backend, third stage: structs, enums and match, function values, maps and sets.
//
// A struct is a pointer to its fields, one word each. An enum value is a pointer to {number of the
// variant, values...}; a variant without values is one object in the data. A function value is a
// pointer to {code, cells...}: every variable that a function value uses lives in a cell on the
// heap, and the function gets its own pointer as a hidden first argument. Maps and sets are
// objects of the runtime (native/rt/map.c).

import (
	"encoding/binary"
	"fmt"
	"math"
	"regexp/syntax"
	"slices"
	"sort"
	"strconv"
	"strings"
	"unicode"

	"github.com/zeptolang/zepto/native"
)

// nvisit is visit, and also looks into the function values the checker made for names used as values.
func nvisit(v any, f func(n any) bool) {
	visit(v, func(n any) bool {
		switch n := n.(type) {
		case *Ident:
			if n.alt != nil {
				nvisit(n.alt, f)
			}
		case *Field:
			if n.alt != nil {
				nvisit(n.alt, f)
			}
		}
		return f(n)
	})
}

// freeVars lists the local variables of enclosing functions that the function value uses.
func (g *ngen) freeVars(params []*Param, body *Block) []*Sym {
	declared := map[*Sym]bool{}
	for _, q := range params {
		declared[q.sym] = true
	}
	used := map[*Sym]bool{}
	nvisit(body, func(n any) bool {
		switch n := n.(type) {
		case *LetPat:
			declared[n.sym] = true
		case *Pattern:
			declared[n.sym] = true
		case *TryStmt:
			declared[n.sym] = true
		case *Param:
			declared[n.sym] = true
		case *FnDecl:
			declared[n.sym] = true
		case *Ident:
			if n.Sym != nil {
				used[n.Sym] = true
			}
		}
		return true
	})
	var out []*Sym
	for s := range used {
		if _, global := g.globals[s]; declared[s] || global || s.fn != nil && g.fnames[s.fn] != "" {
			continue
		}
		out = append(out, s)
	}
	sort.Slice(out, func(a, b int) bool {
		return before(out[a].pos, out[b].pos) || out[a].pos == out[b].pos && out[a].Name < out[b].Name
	})
	return out
}

// capturedIn finds the variables of a function that function values inside it use.
func (g *ngen) capturedIn(body any) map[*Sym]bool {
	captured := map[*Sym]bool{}
	nvisit(body, func(n any) bool {
		switch n := n.(type) {
		case *Lambda:
			for _, s := range g.freeVars(n.Params, n.Body) {
				captured[s] = true
			}
		case *FnDecl:
			for _, s := range g.freeVars(n.Params, n.Body) {
				captured[s] = true
			}
		}
		return true
	})
	return captured
}

func (g *ngen) noRegsIfTry(body *Block) {
	visit(body, func(n any) bool {
		switch n.(type) {
		case *TryStmt:
			g.f.NoRegs = true
		case *Lambda, *FnDecl:
			return false // a function of its own
		}
		return true
	})
}

// closure makes the function value: its code as a function of its own, and the object {code, cells}.
func (g *ngen) closure(params []*Param, body *Block, ret *Type) native.Reg {
	free := g.freeVars(params, body)
	g.lambdas++
	name := fmt.Sprintf("lambda.%d", g.lambdas)
	clo := g.rt("rt_alloc", tyInt, g.konst(int64(8*(1+len(free)))), g.konst(0))
	code := native.NewIns(native.OpAddr)
	code.Dst, code.Sym = g.f.NewReg(native.I), name
	g.emit(code)
	g.store(clo, 0, code.Dst)
	for i, s := range free {
		if !g.cell[s] {
			unsupported("this use of `%s` in a function value", s.Name)
		}
		g.store(clo, int64(8*(i+1)), g.vars[s])
	}
	saved := *g
	self := &Sym{Name: "function", t: tyInt}
	g.start(name, append([]*Param{{sym: self, t: tyInt}}, params...), ret)
	g.f.Where = saved.f.Where // Go names a function value after the function it is in
	g.noRegsIfTry(body)
	me := g.vars[self]
	for i, s := range free {
		g.vars[s], g.cell[s] = g.load(me, int64(8*(i+1)), tyInt).r, true
	}
	var syms []*Sym
	for _, q := range params {
		syms = append(syms, q.sym)
	}
	g.boxParams(syms)
	g.block(body, native.NoReg)
	g.finish()
	m, lambdas, later := g.m, g.lambdas, g.later
	*g = saved
	g.m, g.lambdas, g.later = m, lambdas, later
	return clo
}

// fnStmt is a function declared inside a function: a variable that holds a function value.
func (g *ngen) fnStmt(f *FnDecl) {
	g.declare(f.sym, f.t, native.NoReg)
	clo := g.closure(f.Params, f.Body, f.t.Ret)
	g.setVar(f.sym, clo)
}

// callValue calls a function value.
func (g *ngen) callValue(clo native.Reg, args []nval, ret *Type) nval {
	i := native.NewIns(native.OpCallR)
	i.A = g.load(clo, 0, tyInt).r
	i.Args = []native.Reg{clo}
	for _, a := range args {
		i.Args = append(i.Args, a.r)
	}
	if k := prune(ret).K; k != kVoid && k != kNever {
		i.Dst = g.reg(ret)
	}
	g.emit(i)
	return nval{i.Dst, ret}
}

// --- enums and match ---

func variantIndex(v *Variant) int {
	for i, w := range v.enum.Variants {
		if w == v {
			return i
		}
	}
	panic("variant")
}

// variant returns the single object of a variant without values.
func (g *ngen) variant(v *Variant) native.Reg {
	i := native.NewIns(native.OpAddr)
	i.Dst, i.Sym = g.f.NewReg(native.I), g.variantSym(v)
	g.emit(i)
	return i.Dst
}

func (g *ngen) variantSym(v *Variant) string {
	key := "variant " + variantGo(v)
	sym, ok := g.strs[key]
	if !ok {
		b := make([]byte, 8)
		binary.LittleEndian.PutUint64(b, uint64(variantIndex(v)))
		sym = g.m.AddData(b)
		g.strs[key] = sym
	}
	return sym
}

// variantOf reports which variant with values a call makes: Circle(2.0) or Shape.Circle(2.0).
func (g *ngen) variantOf(e *Call) *Variant {
	t := prune(e.Type())
	if t.K != kEnum {
		return nil
	}
	name := ""
	switch f := e.Fn.(type) {
	case *Ident:
		if f.Sym == nil {
			name = f.Name
		}
	case *Field:
		if x, ok := f.X.(*Ident); ok && x.Sym == nil && e.method == nil {
			name = f.Name
		}
	}
	for _, v := range t.Enum.Variants {
		if v.Name == name && len(v.Fields) > 0 {
			return v
		}
	}
	return nil
}

func (g *ngen) match(e *Match) nval {
	t := prune(e.Type())
	v := g.expr(e.X)
	if g.isVar[v.r] {
		r := g.reg(v.t)
		g.mov(r, v.r)
		v.r = r
	}
	res := native.NoReg
	if t.K != kVoid && t.K != kNever {
		res = g.reg(t)
	}
	done := g.f.NewBlock()
	for _, a := range e.Arms {
		next := g.f.NewBlock()
		shared := len(a.Pats) > 1 || bindsInAlternatives(a.Pats[0])
		if shared { // alternatives that bind names share their variables (gen.bindArm): declared first
			g.pdeclare(a.Pats[0])
		}
		if len(a.Pats) == 1 {
			g.ptest(a.Pats[0], v, next)
			g.pbind(a.Pats[0], v, shared)
		} else {
			body := g.f.NewBlock()
			for _, q := range a.Pats {
				alt := g.f.NewBlock()
				g.ptest(q, v, alt)
				g.pbind(q, v, true)
				g.jmp(body)
				g.enter(alt)
			}
			g.jmp(next)
			g.enter(body)
		}
		if a.Guard != nil {
			ok := g.f.NewBlock()
			g.br(g.expr(a.Guard).r, ok, next)
			g.enter(ok)
		}
		g.block(a.Body, res)
		g.jmp(done)
		g.enter(next)
	}
	g.jmp(done)
	g.enter(done)
	return nval{res, t}
}

// ptest goes on if the value matches the pattern, and jumps to fail if not.
func (g *ngen) ptest(q *Pattern, v nval, fail *native.Block) {
	if q.Kind == "or" {
		ok := g.f.NewBlock()
		for _, sub := range q.Subs {
			alt := g.f.NewBlock()
			g.ptest(sub, v, alt)
			g.jmp(ok)
			g.enter(alt)
		}
		g.jmp(fail)
		g.enter(ok)
		return
	}
	if q.opt {
		some := g.f.NewBlock()
		g.br(v.r, some, fail)
		g.enter(some)
		v = g.unbox(v.r, prune(v.t).elem())
	}
	ok := g.f.NewBlock()
	switch q.Kind {
	case "none":
		g.brc(native.EQ, v.r, native.NoReg, 0, ok, fail)
		g.enter(ok)
	case "lit":
		lit := g.expr(q.Lit)
		var eq native.Reg
		switch t := prune(q.t); {
		case t.K == kFloat:
			eq = g.set(native.EQ, true, v.r, lit.r)
		case t.K == kStr:
			eq = g.rt("strEq", tyBool, v.r, lit.r)
		case direct(t) && t.K != kTuple:
			eq = g.set(native.EQ, false, v.r, lit.r)
		default:
			eq = g.rt("rt_eq", tyBool, g.desc(t), g.word(v), g.word(lit))
		}
		g.br(eq, ok, fail)
		g.enter(ok)
	case "variant":
		g.brc(native.EQ, g.load(v.r, 0, tyInt).r, native.NoReg, int64(variantIndex(q.variant)), ok, fail)
		g.enter(ok)
		for i, sub := range q.Subs {
			if i < len(q.variant.Fields) {
				g.ptest(sub, g.load(v.r, int64(8*(i+1)), prune(q.variant.Fields[i].t)), fail)
			}
		}
	case "tuple":
		for i, sub := range q.Subs {
			g.ptest(sub, g.load(v.r, int64(8*i), prune(prune(q.t).Args[i])), fail)
		}
	}
}

// pdeclare declares the names that a pattern binds, without values.
func (g *ngen) pdeclare(q *Pattern) {
	if q.Kind == "bind" {
		g.declare(q.sym, q.sym.t, native.NoReg)
	}
	for i, s := range q.Subs {
		if q.Kind != "or" || i == 0 { // the other alternatives bind the same names
			g.pdeclare(s)
		}
	}
}

// pbind gives the names of a pattern their values, after the pattern matched. If set, they are
// declared already (pdeclare) and only assigned.
func (g *ngen) pbind(q *Pattern, v nval, set bool) {
	if q.opt {
		v = g.unbox(v.r, prune(v.t).elem())
	}
	switch q.Kind {
	case "bind":
		if q.some {
			v = g.unbox(v.r, prune(v.t).elem())
		}
		if set {
			g.setVar(q.sym, v.r)
		} else {
			g.declare(q.sym, v.t, v.r)
		}
	case "or": // the first alternative that matches binds the names (gen.bindOne)
		if !bindsNames(q) {
			return
		}
		done := g.f.NewBlock()
		for i, sub := range q.Subs {
			if i < len(q.Subs)-1 {
				other := g.f.NewBlock()
				g.ptest(sub, v, other)
				g.pbind(sub, v, set)
				g.jmp(done)
				g.enter(other)
			} else {
				g.pbind(sub, v, set)
				g.jmp(done)
			}
		}
		g.enter(done)
	case "variant":
		for i, sub := range q.Subs {
			if i < len(q.variant.Fields) {
				g.pbind(sub, g.load(v.r, int64(8*(i+1)), prune(q.variant.Fields[i].t)), set)
			}
		}
	case "tuple":
		for i, sub := range q.Subs {
			g.pbind(sub, g.load(v.r, int64(8*i), prune(prune(q.t).Args[i])), set)
		}
	}
}

// --- structs ---

func fieldIndex(s *StructDecl, name string) int {
	for i, f := range s.Fields {
		if f.Name == name {
			return i
		}
	}
	unsupported("the field `%s`", name)
	return 0
}

// --- partial bodies (fromPartial of web.go): {the struct, a word 0 or 1 per field: was it sent} ---

func (g *ngen) partialBody(q native.Reg, t *Type) native.Reg {
	s := prune(t.Args[0]).Struct
	obj := g.rt("json_object", tyInt, g.rt("web_json", tyInt, q))
	n := int64(8 * max(1, len(s.Fields)))
	val, has := g.rt("rt_alloc", tyInt, g.konst(n), g.konst(0)), g.rt("rt_alloc", tyInt, g.konst(n), g.konst(1))
	for i, f := range s.Fields {
		g.jsonType(f.t, map[string]bool{})
		c := g.f.NewReg(native.I)
		g.mov(c, g.rt("json_field", tyInt, obj, g.str(f.Name)))
		sent, done := g.f.NewBlock(), g.f.NewBlock()
		g.br(c, sent, done)
		g.enter(sent)
		g.store(has, int64(8*i), g.konst(1))
		x := g.unword(g.rt("json_conv", tyInt, c, g.desc(f.t)), f.t)
		g.rules(f.TE, f.t, x, func(m native.Reg) { g.rt("json_broken", nil, c, m); g.dead() })
		g.store(val, int64(8*i), x.r)
		g.jmp(done)
		g.enter(done)
	}
	p := g.rt("rt_alloc", tyInt, g.konst(16), g.konst(0))
	g.store(p, 0, val)
	g.store(p, 8, has)
	return p
}

// partialField is body.title: the value if it was sent, else none.
func (g *ngen) partialField(e *Field) nval {
	s := prune(prune(e.X.Type()).Args[0]).Struct
	i := fieldIndex(s, e.Name)
	ft := prune(s.Fields[i].t)
	p := g.expr(e.X).r
	res := g.f.NewReg(native.I)
	sent, none, done := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
	g.br(g.load(g.load(p, 8, tyInt).r, int64(8*i), tyInt).r, sent, none)
	g.enter(sent)
	x := g.load(g.load(p, 0, tyInt).r, int64(8*i), ft)
	if ft.K == kOpt {
		g.mov(res, x.r)
	} else {
		g.mov(res, g.wrapOpt(x))
	}
	g.jmp(done)
	g.enter(none)
	g.mov(res, g.konst(0))
	g.jmp(done)
	g.enter(done)
	v := nval{res, optOf(ft)}
	if ft.K == kOpt {
		v.t = ft
	}
	if e.Unwrap {
		return g.unwrap(v)
	}
	return v
}

// partialCall is body.has(name) or body.apply(target).
func (g *ngen) partialCall(e *Call, f *Field) nval {
	s := prune(prune(f.X.Type()).Args[0]).Struct
	a := g.operands(e.argv...)
	val, has := g.load(a[0].r, 0, tyInt).r, g.load(a[0].r, 8, tyInt).r
	switch f.Name {
	case "has":
		res := g.f.NewReg(native.I)
		g.mov(res, g.konst(0))
		done := g.f.NewBlock()
		for i, fd := range s.Fields {
			yes, next := g.f.NewBlock(), g.f.NewBlock()
			g.br(g.rt("strEq", tyBool, a[1].r, g.str(fd.Name)), yes, next)
			g.enter(yes)
			g.mov(res, g.load(has, int64(8*i), tyInt).r)
			g.jmp(done)
			g.enter(next)
		}
		g.jmp(done)
		g.enter(done)
		return nval{res, tyBool}
	case "apply":
		to := prune(e.argv[1].Type()).Struct
		if to.Table {
			g.rt("table_before", nil, g.tableAddr(to), a[1].r)
		}
		for i, fd := range s.Fields {
			j := fieldIndex(to, fd.Name)
			at, bt := prune(fd.t), prune(to.Fields[j].t)
			yes, next := g.f.NewBlock(), g.f.NewBlock()
			g.br(g.load(has, int64(8*i), tyInt).r, yes, next)
			g.enter(yes)
			x := g.load(val, int64(8*i), at)
			if bt.K == kOpt && at.K != kOpt {
				g.store(a[1].r, int64(8*j), g.wrapOpt(x))
			} else {
				g.store(a[1].r, int64(8*j), x.r)
			}
			g.jmp(next)
			g.enter(next)
		}
		if to.Table {
			g.rt("table_after", nil, g.tableAddr(to), a[1].r)
		}
		return nval{native.NoReg, tyVoid}
	}
	unsupported("`.%s` of a partial value", f.Name)
	panic("unreachable")
}

// field reads x.name of a struct.
func (g *ngen) field(e *Field) nval {
	if e.partial != nil {
		return g.partialField(e)
	}
	st := prune(e.X.Type())
	if st.K != kStruct || e.goCode != nil || e.goVar != nil || e.partial != nil || e.code != "" {
		unsupported("`.%s` of %s", e.Name, st)
	}
	i := fieldIndex(st.Struct, e.Name)
	v := g.load(g.expr(e.X).r, int64(8*i), prune(st.Struct.Fields[i].t))
	if e.Unwrap {
		v = g.unwrap(v)
	}
	return g.own(e, e.borrowed, v)
}

// --- type descriptions of structs, enums, maps and sets ---

// strSym returns the symbol of a string constant.
func (g *ngen) strSym(s string) string { return g.strData(s) }

func (g *ngen) descNamed(t *Type, key string) string {
	rel := func(sym string, off int, to string) {
		g.m.DataRel = append(g.m.DataRel, native.DataRel{Off: g.m.DataSym[sym] + off, Sym: to})
	}
	if t.K == kStruct {
		fs := t.Struct.Fields
		b := make([]byte, 16+8*(1+4*len(fs)))
		binary.LittleEndian.PutUint64(b, descKinds[kStruct])
		binary.LittleEndian.PutUint64(b[8:], uint64(len(fs)))
		sym := g.m.AddData(b)
		g.strs[key] = sym
		rel(sym, 16, g.strSym(t.Struct.Name))
		for i, f := range fs {
			rel(sym, 24+16*i, g.strSym(f.Name))
			rel(sym, 32+16*i, g.descSym(f.t))
		}
		if g.jsonParse { // parse_json runs the defaults of fields that the JSON leaves out
			for i, f := range fs {
				if f.Def != nil {
					rel(sym, 24+16*len(fs)+8*i, g.defaultFn(t.Struct, f))
				}
				if f.TE != nil && g.tg.hasRule(f.TE) && !t.Struct.Table { // and checks the rules of fields
					rel(sym, 24+24*len(fs)+8*i, g.checkFn(t.Struct, f))
				}
			}
		}
		return sym
	}
	vs := t.Enum.Variants
	b := make([]byte, 16+8*(2+len(vs)))
	binary.LittleEndian.PutUint64(b, descKinds[kEnum])
	binary.LittleEndian.PutUint64(b[8:], uint64(len(vs)))
	if t.Enum.Builtin { // the Json enum: JSON values themselves
		binary.LittleEndian.PutUint64(b[24+8*len(vs):], 1)
	}
	sym := g.m.AddData(b)
	g.strs[key] = sym
	rel(sym, 16, g.strSym(t.Enum.Name))
	for i, v := range vs {
		vb := make([]byte, 16+8*(2*len(v.Fields)+1)) // types, names of the fields, the single object
		binary.LittleEndian.PutUint64(vb, uint64(len(v.Fields)))
		vsym := g.m.AddData(vb)
		rel(vsym, 8, g.strSym(v.Name))
		for j, f := range v.Fields {
			rel(vsym, 16+8*j, g.descSym(f.t))
			rel(vsym, 16+8*(len(v.Fields)+j), g.strSym(f.Name))
		}
		if len(v.Fields) == 0 {
			rel(vsym, 16, g.variantSym(v))
		}
		rel(sym, 24+8*i, vsym)
	}
	return sym
}

// defaultFn is a function without arguments that returns the default value of a struct field as a
// word, for parse_json (native/rt/json.c). It is written after the functions of the program.
func (g *ngen) defaultFn(s *StructDecl, f *Param) string {
	name := "default." + s.Name + "." + f.Name
	if g.strs["fn "+name] == "" {
		g.strs["fn "+name] = name
		g.later = append(g.later, func() {
			g.captured = g.capturedIn(f.Def)
			g.start(name, nil, tyInt)
			v := g.expr(f.Def)
			if v.r == native.NoReg { // fail(...)
				g.rt("rt_unreachable", nil)
				g.dead()
				return
			}
			ret := native.NewIns(native.OpRet)
			ret.A = g.word(v)
			g.emit(ret)
		})
	}
	return name
}

// checkFn is a function of one word, the value of a struct field that parse_json has read, that
// returns the message of the first rule of the field (`age: int(0..150)`) the value breaks, or 0:
// the checks that gen.rules (web.go) writes into jsonTo_ functions.
func (g *ngen) checkFn(s *StructDecl, f *Param) string {
	name := "check." + s.Name + "." + f.Name
	if g.strs["fn "+name] == "" {
		g.strs["fn "+name] = name
		g.later = append(g.later, func() {
			g.captured = map[*Sym]bool{}
			x := &Sym{Name: "x", t: tyInt}
			g.start(name, []*Param{{sym: x, t: tyInt}}, tyInt)
			ret := func(m native.Reg) {
				i := native.NewIns(native.OpRet)
				i.A = m
				g.emit(i)
			}
			g.rules(f.TE, prune(f.t), g.unword(g.vars[x], prune(f.t)), ret)
			ret(g.konst(0))
		})
	}
	return name
}

// ruleInt and ruleFloat read a bound of a rule as gen.rules writes it into Go code.
func ruleInt(s string) int64 {
	v, err := strconv.ParseInt(s, 0, 64)
	if err != nil {
		unsupported("the bound %s of a rule", s)
	}
	return v
}

func ruleFloat(s string) float64 {
	v, err := strconv.ParseFloat(s, 64)
	if err != nil {
		unsupported("the bound %s of a rule", s)
	}
	return v
}

// rules is gen.rules: fail gets the message of a broken rule.
func (g *ngen) rules(te TypeExpr, t *Type, x nval, fail func(m native.Reg)) {
	t = prune(t)
	check := func(m native.Reg) { // m is a message or 0
		bad, ok := g.f.NewBlock(), g.f.NewBlock()
		g.br(m, bad, ok)
		g.enter(bad)
		fail(m)
		g.jmp(ok)
		g.enter(ok)
	}
	bound := func(s, open string) native.Reg {
		if s == "" {
			s = open
		}
		return g.konst(ruleInt(s))
	}
	switch te := te.(type) {
	case *NameType:
		if a := g.tg.alias(te); a != nil {
			g.rules(a, t, x, fail)
		}
	case *RuleType:
		g.rules(te.Base, t, x, fail)
		switch {
		case te.Values != nil:
			l := g.newList(tyStr, 0)
			for _, v := range te.Values {
				g.rt("list_push", nil, l, g.str(v))
			}
			check(g.rt("rule_one_of", tyInt, x.r, l))
		case te.Format != "":
			msg := map[string]string{"date": "must be a date like 2026-05-01", "datetime": "must be a time like 2026-05-01T12:30"}[te.Format]
			check(g.rt("rule_time", tyInt, x.r, g.konst(map[bool]int64{true: 1}[te.Format == "datetime"]), g.str(msg)))
		case t.K == kStr:
			check(g.rt("rule_size", tyInt, g.rt("rt_runecount", tyInt, x.r), bound(te.Min, "0"), bound(te.Max, "-1"), g.str("character")))
			if te.Pattern != "" {
				check(g.rt("rule_pattern", tyInt, x.r, g.str(regexProgram(te.Pattern)), g.str("must match "+te.Pattern)))
			}
		case t.K == kInt || t.K == kFloat:
			lo, hi := []native.Reg{g.konst(0), g.konst(0)}, []native.Reg{g.konst(0), g.konst(0)}
			for i, s := range []string{te.Min, te.Max} {
				if s == "" {
					continue
				}
				r := []native.Reg{g.konst(1), g.konst(0)}
				if t.K == kInt {
					r[1] = g.konst(ruleInt(s))
				} else {
					r[1] = g.konst(int64(math.Float64bits(ruleFloat(s))))
				}
				if i == 0 {
					lo = r
				} else {
					hi = r
				}
			}
			fn := map[bool]string{true: "rule_range_int", false: "rule_range_float"}[t.K == kInt]
			check(g.rt(fn, tyInt, g.word(x), lo[0], lo[1], hi[0], hi[1]))
		case t.K == kBig:
			lo, hi := g.konst(0), g.konst(0)
			if te.Min != "" {
				lo = g.rt("bigLit", tyBig, g.str(te.Min))
			}
			if te.Max != "" {
				hi = g.rt("bigLit", tyBig, g.str(te.Max))
			}
			check(g.rt("rule_big", tyInt, x.r, lo, hi))
		default: // the number of elements of a list, map or set
			n := g.load(x.r, 0, tyInt).r
			if t.K == kList {
				n = g.listLen(x.r)
			}
			check(g.rt("rule_size", tyInt, n, bound(te.Min, "0"), bound(te.Max, "-1"), g.str("element")))
		}
	case *GenType:
		if !g.tg.hasRule(te) {
			return
		}
		switch t.K {
		case kOpt:
			some, done := g.f.NewBlock(), g.f.NewBlock()
			g.br(x.r, some, done)
			g.enter(some)
			g.rules(te.Args[0], t.Args[0], g.unbox(x.r, prune(t.Args[0])), fail)
			g.jmp(done)
			g.enter(done)
		case kList:
			l := g.reg(t)
			g.mov(l, x.r)
			i := g.f.NewReg(native.I)
			g.mov(i, g.konst(0))
			head, body, after := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
			g.jmp(head)
			g.enter(head)
			g.brc(native.LT, i, g.listLen(l), 0, body, after)
			g.enter(body)
			g.rules(te.Args[0], t.Args[0], g.elemLoad(l, i, prune(t.Args[0])), func(m native.Reg) { fail(g.rt("at_index", tyInt, i, m)) })
			ins := native.NewIns(native.OpAdd)
			ins.Dst, ins.A, ins.Imm = i, i, 1
			g.emit(ins)
			g.jmp(head)
			g.enter(after)
		case kMap:
			g.mapLoop(x.r, func(m, j native.Reg) {
				g.rules(te.Args[0], t.Args[0], g.mapKey(m, j, t), fail)
				g.rules(te.Args[1], t.Args[1], g.mapVal(m, j, t), fail)
			}, func() {})
		}
	}
}

// deepRules returns the name of a function of one word (a value of type t) that checks the rules of
// struct fields inside it and returns the first message (as ".floor must be ..." or "[2].floor must
// be ..."), or 0 when every rule holds. It returns "" when t has none (web.go's deepRules).
func (g *ngen) deepRules(t *Type) string {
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
			for _, f := range s.Fields {
				if f.TE != nil && g.tg.hasRule(f.TE) || needs(f.t, seen) {
					return true
				}
			}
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
			for _, a := range t.Args {
				if needs(a, seen) {
					return true
				}
			}
		case kMap:
			return needs(t.Args[1], seen)
		}
		return false
	}
	t = prune(t)
	if !needs(t, map[any]bool{}) {
		return ""
	}
	key := t.String()
	if g.deep == nil {
		g.deep = map[string]string{}
	}
	if name, ok := g.deep[key]; ok {
		return name
	}
	name := fmt.Sprintf("rulesIn%d", len(g.deep))
	g.deep[key] = name
	g.later = append(g.later, func() {
		g.captured = map[*Sym]bool{}
		x := &Sym{Name: "x", t: tyInt}
		g.start(name, []*Param{{sym: x, t: tyInt}}, tyInt)
		g.quiet = true
		defer func() { g.quiet = false }()
		xv := g.vars[x]
		ret := func(m native.Reg) {
			i := native.NewIns(native.OpRet)
			i.A = m
			g.emit(i)
		}
		inner := func(ft *Type, v native.Reg, wrap func(m native.Reg) native.Reg) {
			if d := g.deepRules(ft); d != "" {
				m := g.call(d, tyInt, v)
				bad, ok := g.f.NewBlock(), g.f.NewBlock()
				g.br(m, bad, ok)
				g.enter(bad)
				ret(wrap(m))
				g.enter(ok)
			}
		}
		switch t.K {
		case kStruct:
			for i, f := range t.Struct.Fields {
				ft := prune(f.t)
				has := f.TE != nil && g.tg.hasRule(f.TE)
				d := g.deepRules(ft)
				if !has && d == "" {
					continue
				}
				fv := g.load(xv, int64(8*i), ft)
				if has {
					prefix := "." + f.Name + " "
					g.rules(f.TE, ft, fv, func(m native.Reg) { ret(g.rt("rt_cat", tyStr, g.str(prefix), m)) })
				}
				if d != "" {
					prefix := "." + f.Name
					inner(ft, fv.r, func(m native.Reg) native.Reg { return g.rt("rt_cat", tyStr, g.str(prefix), m) })
				}
			}
		case kEnum:
			tag := g.load(xv, 0, tyInt).r
			for vi, v := range t.Enum.Variants {
				anyDeep := false
				for _, f := range v.Fields {
					if g.deepRules(f.t) != "" {
						anyDeep = true
						break
					}
				}
				if !anyDeep {
					continue
				}
				hit, next := g.f.NewBlock(), g.f.NewBlock()
				g.brc(native.EQ, tag, native.NoReg, int64(vi), hit, next)
				g.enter(hit)
				for fi, f := range v.Fields {
					ft := prune(f.t)
					if g.deepRules(ft) != "" {
						fv := g.load(xv, int64(8*(fi+1)), ft)
						prefix := fmt.Sprintf("(%s).%d", v.Name, fi)
						inner(ft, fv.r, func(m native.Reg) native.Reg { return g.rt("rt_cat", tyStr, g.str(prefix), m) })
					}
				}
				ret(g.konst(0))
				g.enter(next)
			}
		case kList:
			l := g.reg(t)
			g.mov(l, xv)
			i := g.f.NewReg(native.I)
			g.mov(i, g.konst(0))
			head, body, after := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
			g.jmp(head)
			g.enter(head)
			g.brc(native.LT, i, g.listLen(l), 0, body, after)
			g.enter(body)
			et := prune(t.Args[0])
			el := g.elemLoad(l, i, et)
			inner(et, el.r, func(m native.Reg) native.Reg { return g.rt("rule_at", tyStr, i, m) })
			ins := native.NewIns(native.OpAdd)
			ins.Dst, ins.A, ins.Imm = i, i, 1
			g.emit(ins)
			g.jmp(head)
			g.enter(after)
		case kOpt:
			some, done := g.f.NewBlock(), g.f.NewBlock()
			g.br(xv, some, done)
			g.enter(some)
			et := prune(t.Args[0])
			v := g.unbox(xv, et)
			ret(g.call(g.deepRules(et), tyInt, v.r))
			g.enter(done)
		case kTuple:
			for i, a := range t.Args {
				at := prune(a)
				if g.deepRules(at) != "" {
					v := g.load(xv, int64(8*i), at)
					prefix := fmt.Sprintf("[%d]", i)
					inner(at, v.r, func(m native.Reg) native.Reg { return g.rt("rt_cat", tyStr, g.str(prefix), m) })
				}
			}
		case kMap:
			vt := prune(t.Args[1])
			g.mapLoop(xv, func(mreg, j native.Reg) {
				v := g.mapVal(mreg, j, t)
				inner(vt, v.r, func(m native.Reg) native.Reg {
					k := g.mapKey(mreg, j, t)
					return g.rt("rule_key", tyStr, g.toStr(k), m)
				})
			}, func() {})
		}
		ret(g.konst(0))
	})
	return name
}

// jsonType refuses parse_json into a type that json.go reads in a way native/rt/json.c does not.
func (g *ngen) jsonType(t *Type, seen map[string]bool) {
	t = prune(t)
	if seen[t.String()] {
		return
	}
	seen[t.String()] = true
	switch t.K {
	case kStruct:
		for _, f := range t.Struct.Fields {
			g.jsonType(f.t, seen)
		}
	case kEnum:
		for _, v := range t.Enum.Variants {
			for _, f := range v.Fields {
				g.jsonType(f.t, seen)
			}
		}
	default:
		for _, a := range t.Args {
			g.jsonType(a, seen)
		}
	}
}

// --- maps and sets ---

func (g *ngen) newMap(t *Type) native.Reg {
	vkind := int64(1)
	if t.K == kMap {
		vkind = kindOf(scalar(t.Args[1]))
	}
	return g.rt("map_new", t, g.desc(t.Args[0]), g.konst(kindOf(scalar(t.Args[0]))), g.konst(vkind))
}

// mapGet is m.get(k): an optional. flat is for a map of optionals, where missing and none are the same.
func (g *ngen) mapGet(m, k nval, flat bool) nval {
	vt := prune(prune(m.t).Args[1])
	res := g.f.NewReg(native.I)
	p := g.rt("map_find", tyInt, m.r, g.word(k))
	g.mov(res, p)
	found, done := g.f.NewBlock(), g.f.NewBlock()
	g.br(p, found, done)
	g.enter(found)
	switch {
	case flat || ptrLike(vt):
		g.mov(res, g.load(p, 0, tyInt).r)
	default:
		g.mov(res, g.rt("rt_box", tyInt, g.load(p, 0, tyInt).r))
	}
	g.jmp(done)
	g.enter(done)
	if flat {
		return nval{res, vt}
	}
	return nval{res, optOf(vt)}
}

// mapLoop runs body for every entry of a map or set. bind gets the map the loop started with (the
// variable may get another one in the body) and the number of the entry.
func (g *ngen) mapLoop(m native.Reg, bind func(m, entry native.Reg), body func()) {
	hold := g.f.NewReg(native.I)
	g.mov(hold, m)
	n := g.load(hold, 0, tyInt).r
	i, j := g.f.NewReg(native.I), g.f.NewReg(native.I)
	g.mov(i, g.konst(0))
	head, bodyB, after := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
	g.jmp(head)
	g.enter(head)
	g.mov(j, g.rt("map_next", tyInt, hold, i, n))
	g.brc(native.GE, j, native.NoReg, 0, bodyB, after)
	g.enter(bodyB)
	ins := native.NewIns(native.OpAdd)
	ins.Dst, ins.A, ins.Imm = i, j, 1
	g.emit(ins)
	bind(hold, j)
	g.loops = append(g.loops, &nloop{after, head, len(g.tries)})
	body()
	g.loops = g.loops[:len(g.loops)-1]
	g.jmp(head)
	g.enter(after)
}

func (g *ngen) mapKey(m, j native.Reg, t *Type) nval {
	return g.unword(g.rt("map_key", tyInt, m, j), prune(t.Args[0]))
}

func (g *ngen) mapVal(m, j native.Reg, t *Type) nval {
	return g.unword(g.rt("map_val", tyInt, m, j), prune(t.Args[1]))
}

// keysOf computes key(x) for every element of a list, for sort(key=...) and min(key=...).
func (g *ngen) keysOf(l, key nval) (native.Reg, *Type) {
	kt := prune(prune(key.t).Ret)
	et := prune(l.t).elem()
	keys := g.newList(kt, 0)
	if elemSize(kt) != 8 { // the runtime reads keys as words
		keys = g.rt("list_new", listOf(kt), g.konst(0), g.konst(8), g.konst(1))
	}
	n := g.load(l.r, listLenOff, tyInt).r
	i := g.f.NewReg(native.I)
	g.mov(i, g.konst(0))
	head, body, after := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
	g.jmp(head)
	g.enter(head)
	g.brc(native.LT, i, n, 0, body, after)
	g.enter(body)
	g.bound(i, g.load(l.r, listLenOff, tyInt).r)
	k := g.callValue(key.r, []nval{g.elemLoad(l.r, i, et)}, kt)
	g.rt("list_push", nil, keys, g.word(k))
	ins := native.NewIns(native.OpAdd)
	ins.Dst, ins.A, ins.Imm = i, i, 1
	g.emit(ins)
	g.jmp(head)
	g.enter(after)
	return keys, kt
}

// fnValue makes a function value of a top-level function: an object whose code drops the hidden
// first argument and calls the function.
func (g *ngen) fnValue(f *FnDecl, name string) native.Reg {
	adapter := name + ".value"
	if g.strs["adapter "+name] == "" {
		g.strs["adapter "+name] = adapter
		fn := &native.Func{Name: adapter}
		g.m.Funcs = append(g.m.Funcs, fn)
		b := fn.NewBlock()
		fn.Place(b)
		call := native.NewIns(native.OpCall)
		call.Sym = name
		fn.Params = append(fn.Params, fn.NewReg(native.I))
		for _, q := range f.Params {
			r := fn.NewReg(cls(q.t))
			fn.Params = append(fn.Params, r)
			call.Args = append(call.Args, r)
		}
		ret := native.NewIns(native.OpRet)
		if k := prune(f.t.Ret).K; k != kVoid && k != kNever {
			call.Dst = fn.NewReg(cls(f.t.Ret))
			ret.A = call.Dst
		}
		b.Ins = append(b.Ins, call, ret)
	}
	clo := g.rt("rt_alloc", tyInt, g.konst(8), g.konst(0))
	code := native.NewIns(native.OpAddr)
	code.Dst, code.Sym = g.f.NewReg(native.I), adapter
	g.emit(code)
	g.store(clo, 0, code.Dst)
	return clo
}

// --- routes (runtime/web.go and the code gen.go's routes writes) ---

// routes writes route_N and bind_N for every route, and the table of routes that web_serve takes
// (native/rt/web.c): {n, n * {method, path, bind_N, flags}}.
func (g *ngen) routes() string {
	rs := g.prog.Routes
	global, constant := globalsOf(g.prog)
	defaults := fieldDefaults(g.prog)
	b := make([]byte, 8+32*len(rs))
	binary.LittleEndian.PutUint64(b, uint64(len(rs)))
	for i, r := range rs {
		var flags uint64
		if r.events {
			flags = 2 // ROUTE_EVENTS
		} else if readOnly(r, global, constant, defaults) {
			flags = 1 // ROUTE_READS
		}
		if flags != 0 {
			binary.LittleEndian.PutUint64(b[8+32*i+24:], flags)
		}
	}
	sym := g.m.AddData(b)
	for i, r := range rs {
		name := fmt.Sprintf("route_%d", i)
		g.fnames[r.fn] = name
		g.function(name, r.fn)
		g.bind(i, r)
		at := g.m.DataSym[sym] + 8 + 32*i
		g.m.DataRel = append(g.m.DataRel, native.DataRel{Off: at, Sym: g.strSym(r.Method)}, native.DataRel{Off: at + 8, Sym: g.strSym(r.Path)},
			native.DataRel{Off: at + 16, Sym: fmt.Sprintf("bind_%d", i)})
	}
	return sym
}

// everys writes every_N and everyPeriod_N for every `every` block, and the table that web_serve takes
// (native/rt/web.c): {n, n * {at, period_fn, run_fn}}.
func (g *ngen) everys() string {
	es := g.prog.Everys
	b := make([]byte, 8+24*len(es))
	binary.LittleEndian.PutUint64(b, uint64(len(es)))
	sym := g.m.AddData(b)
	for i, d := range es {
		run := fmt.Sprintf("every_%d", i)
		period := fmt.Sprintf("everyPeriod_%d", i)
		g.function(run, d.fn)
		g.function(period, d.period)
		atStr := g.prog.Files[d.Pos.File].Name + ":" + strconv.Itoa(d.Pos.Line)
		at := g.m.DataSym[sym] + 8 + 24*i
		g.m.DataRel = append(g.m.DataRel, native.DataRel{Off: at, Sym: g.strSym(atStr)},
			native.DataRel{Off: at + 8, Sym: period}, native.DataRel{Off: at + 16, Sym: run})
	}
	return sym
}

// pathPart reads the part of the path that fills a parameter and checks its rules (web.go's pathPart).
func (g *ngen) pathPart(q native.Reg, p *Param) native.Reg {
	t := prune(p.t)
	name := g.str(p.Name)
	badParam := func(m native.Reg) { g.rt("web_bad_param", nil, name, m); g.dead() }
	v := g.reg(t)
	if t.K == kInt {
		g.mov(v, g.rt("web_path_int", tyInt, q, name))
	} else {
		g.mov(v, g.rt("web_path_str", tyStr, q, name))
	}
	g.rules(p.TE, t, nval{v, t}, badParam)
	return v
}

// routeParamArg turns an earlier route parameter into the type a `= f` function expects, following
// the Conv chain checker.fill placed around the *Raw placeholder (web.go's fill).
func (g *ngen) routeParamArg(e Expr, args []native.Reg, params []*Param) nval {
	if cv, ok := e.(*Conv); ok {
		x := g.routeParamArg(cv.X, args, params)
		t := prune(cv.t)
		switch cv.Kind {
		case "float":
			return nval{g.op(native.OpIToF, native.F, x.r, native.NoReg), t}
		case "big":
			return nval{g.rt("bigOf", t, x.r), t}
		case "bigfloat":
			return nval{g.rt("bigToFloat", t, x.r), t}
		}
		return g.convData(cv, x)
	}
	raw, ok := e.(*Raw)
	if !ok || !strings.HasPrefix(raw.Code, "p") {
		unsupported("a route parameter argument")
	}
	idx, err := strconv.Atoi(raw.Code[1:])
	if err != nil || idx < 0 || idx >= len(args) {
		unsupported("a route parameter argument")
	}
	return nval{args[idx], prune(params[idx].t)}
}

// bind reads the parameters of route i from the request, calls the route and makes its answer, as
// bind_N of the Go build does: in the same order, with the same errors.
func (g *ngen) bind(i int, r *RouteDecl) {
	g.captured = map[*Sym]bool{}
	qs := &Sym{Name: "q", t: tyInt}
	g.start(fmt.Sprintf("bind_%d", i), []*Param{{sym: qs, t: tyInt}}, tyInt)
	g.quiet = true // the Go build writes it without lines of the program
	defer func() { g.quiet = false }()
	q := g.vars[qs]
	var args []native.Reg
	for j, p := range r.Params {
		t := prune(p.t)
		name := g.str(p.Name)
		badParam := func(m native.Reg) { g.rt("web_bad_param", nil, name, m); g.dead() }
		v := g.reg(t)
		switch r.binds[j] {
		case "path":
			g.mov(v, g.pathPart(q, p))
		case "req":
			g.rt("web_check_size", nil, q)
			g.mov(v, g.rt("web_request", t, q, g.desc(tyStr)))
		case "call":
			fn, ok := g.fnames[p.callFn]
			if !ok {
				unsupported("the function `%s` of a parameter", p.Name)
			}
			// Match web.go: path parts are read and validated first (inside == false), then 413 if
			// the function reads the body, then inside = true before default expressions and the call.
			pathRegs := make([]native.Reg, len(p.args))
			for k, a := range p.args {
				if a.kind == "path" {
					pathRegs[k] = g.pathPart(q, a.p)
				}
			}
			if readsBody(p.callFn) {
				g.rt("web_check_size", nil, q)
			}
			g.rt("web_inside", nil, q, g.konst(1))
			callArgs := make([]native.Reg, len(p.args))
			for k, a := range p.args {
				switch a.kind {
				case "req":
					callArgs[k] = g.rt("web_request", tyInt, q, g.desc(tyStr))
				case "param":
					callArgs[k] = g.routeParamArg(a.x, args, r.Params).r
				case "path":
					callArgs[k] = pathRegs[k]
				case "default":
					d := g.expr(a.p.Def)
					if d.r == native.NoReg {
						if cls(prune(a.p.t)) == native.F {
							d.r = g.fconst(0)
						} else {
							d.r = g.konst(0)
						}
					}
					callArgs[k] = d.r
				default:
					unsupported("a route parameter `= %s`", p.callFn.Name)
				}
			}
			g.mov(v, g.call(fn, t, callArgs...))
			g.rt("web_inside", nil, q, g.konst(0))
		case "upload":
			opt := int64(0)
			if t.K == kOpt {
				opt = 1
			}
			g.mov(v, g.rt("web_upload", t, q, name, g.konst(opt)))
		case "body":
			switch t.K {
			case kStr:
				g.mov(v, g.rt("web_body", tyStr, q))
			case kPartial:
				g.mov(v, g.partialBody(q, t))
			default:
				g.jsonType(t, map[string]bool{})
				node := g.rt("web_json", tyInt, q)
				g.mov(v, g.unword(g.rt("json_conv", tyInt, node, g.desc(t)), t).r)
			}
			if t.K != kPartial {
				g.rules(p.TE, t, nval{v, t}, badParam)
			}
		case "field":
			g.jsonType(t, map[string]bool{})
			obj := g.rt("web_object", tyInt, q)
			c := g.f.NewReg(native.I)
			g.mov(c, g.rt("json_field", tyInt, obj, name))
			has, none, done := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
			g.br(c, has, none)
			g.enter(has)
			g.mov(v, g.unword(g.rt("json_conv", tyInt, c, g.desc(t)), t).r)
			g.rules(p.TE, t, nval{v, t}, func(m native.Reg) { g.rt("json_broken", nil, c, m); g.dead() })
			g.jmp(done)
			g.enter(none)
			if t.K != kOpt {
				g.rt("json_missing", nil, g.rt("web_object", tyInt, q), name)
				g.dead()
			} else {
				g.mov(v, g.konst(0))
				g.jmp(done)
			}
			g.enter(done)
		default: // the query string
			inner := t
			if t.K == kOpt {
				inner = t.elem()
			}
			s := g.f.NewReg(native.I)
			g.mov(s, g.rt("web_param", tyInt, q, name))
			has, none, done := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
			g.br(s, has, none)
			g.enter(has)
			var x nval
			switch inner.K {
			case kInt:
				x = nval{g.rt("web_query_int", tyInt, name, s), inner}
			case kBool:
				x = nval{g.rt("web_query_bool", tyBool, name, s), inner}
			case kFloat:
				x = g.unword(g.rt("web_query_float", tyInt, name, s), inner)
			default:
				x = nval{s, inner}
			}
			if t.K == kOpt {
				x = nval{g.wrapOpt(x), t}
			}
			g.mov(v, x.r)
			g.rules(p.TE, t, nval{v, t}, badParam)
			g.jmp(done)
			g.enter(none)
			switch {
			case p.Def != nil:
				if d := g.expr(p.Def); d.r != native.NoReg {
					g.mov(v, d.r)
				}
			case t.K != kOpt && slices.Contains(r.binds, "upload"):
				g.rt("web_missing_form_param", nil, name)
				g.dead()
			case t.K != kOpt:
				g.rt("web_missing_param", nil, name)
				g.dead()
			default:
				g.mov(v, g.konst(0))
			}
			g.jmp(done)
			g.enter(done)
		}
		args = append(args, v)
	}
	g.rt("web_check_query", nil, q)
	g.rt("web_inside", nil, q, g.konst(1))
	if r.events {
		isHead := g.rt("web_events_begin", tyInt, q)
		run, done := g.f.NewBlock(), g.f.NewBlock()
		g.br(isHead, done, run)
		g.enter(run)
		g.call(g.fnames[r.fn], tyVoid, args...)
		g.jmp(done)
		g.enter(done)
		a := g.rt("web_answer", tyInt, g.konst(200), g.str("text/event-stream"), g.str(""), g.konst(0))
		i2 := native.NewIns(native.OpRet)
		i2.A = a
		g.emit(i2)
		g.finish()
		return
	}
	ret := prune(r.fn.t.Ret)
	res := g.call(g.fnames[r.fn], ret, args...)
	status := int64(r.Status)
	if status == 0 {
		status = 200
		if ret.K == kVoid {
			status = 204
		}
	}
	var a native.Reg
	switch {
	case ret.K == kVoid:
		a = g.rt("web_answer", tyInt, g.konst(status), g.str(""), g.str(""), g.konst(0))
	case ret.K == kHtml:
		a = g.rt("web_answer", tyInt, g.konst(status), g.str("text/html; charset=utf-8"), res, g.konst(0))
	case ret.K == kStr:
		a = g.rt("web_answer", tyInt, g.konst(status), g.str("text/plain; charset=utf-8"), res, g.konst(0))
	case ret.K == kStruct && ret.Struct.Name == "Response" && ret.Struct.Pos.Line == 0:
		f := func(name string) native.Reg { return g.load(res, int64(8*fieldIndex(ret.Struct, name)), tyInt).r }
		a = g.rt("web_answer", tyInt, f("status"), f("type"), f("body"), f("headers"))
	default:
		body := g.rt("json_write", tyStr, g.desc(ret), g.word(nval{res, ret}), g.konst(0))
		a = g.rt("web_answer", tyInt, g.konst(status), g.str("application/json"), body, g.konst(0))
	}
	i2 := native.NewIns(native.OpRet)
	i2.A = a
	g.emit(i2)
	g.finish()
}

// --- html"..." (htmlCode of html.go) ---

// htmlStr makes the text of an html string: values escaped unless they are Html, addresses with values
// checked as a whole by address().
func (g *ngen) htmlStr(e *FStr) nval {
	isHtml := func(t *Type) bool { return t.K == kHtml || t.K == kList && prune(t.Args[0]).K == kHtml }
	var xs []Expr
	for _, q := range e.Parts {
		if q.X == nil {
		} else if isHtml(prune(q.X.Type())) {
			xs = append(xs, q.X)
		} else {
			xs = append(xs, &FStr{node: node{e.pos, tyStr}, Parts: []*FmtPart{q}})
		}
	}
	a := g.operands(xs...)
	var out, addr []native.Reg
	spans, inside := e.urls, false
	put := func(r native.Reg) {
		if inside {
			addr = append(addr, r)
		} else {
			out = append(out, r)
		}
	}
	for i, q := range e.Parts {
		if q.X != nil {
			v := a[0]
			a = a[1:]
			switch t := prune(q.X.Type()); {
			case t.K == kHtml:
				put(v.r)
			case isHtml(t):
				put(g.rt("joinHtml", tyStr, v.r))
			default:
				put(g.rt("escapeHTML", tyStr, v.r))
			}
			continue
		}
		done := 0
		upTo := func(to int) {
			if to > done {
				put(g.str(q.Lit[done:to]))
				done = to
			}
		}
		for {
			if !inside && len(spans) > 0 && spans[0].from[0] == i {
				upTo(spans[0].from[1])
				inside = true
			} else if inside && spans[0].to[0] == i {
				upTo(spans[0].to[1])
				inside = false
				list := int64(0)
				if spans[0].list {
					list = 1
				}
				out = append(out, g.rt("address", tyStr, g.konst(list), g.concat(addr)))
				addr, spans = nil, spans[1:]
			} else {
				upTo(len(q.Lit))
				break
			}
		}
	}
	return nval{g.concat(out), tyHtml}
}

// --- regex programs for rule_pattern (native/rt/regex.c) ---

// regexProgram translates the pattern of a rule, which the checker has accepted, into the program
// that rule_pattern runs: the bytes of a string constant, in the format described in native/rt/regex.c.
func regexProgram(pattern string) string {
	re, err := syntax.Parse(pattern, syntax.Perl)
	if err != nil {
		panic(err)
	}
	prog, err := syntax.Compile(re.Simplify())
	if err != nil {
		panic(err)
	}
	const (
		opFail = iota
		opMatch
		opChar
		opSet
		opAlt
		opLook
	)
	skip := func(i uint32) uint32 {
		for prog.Inst[i].Op == syntax.InstNop || prog.Inst[i].Op == syntax.InstCapture {
			i = prog.Inst[i].Out
		}
		return i
	}
	order := []uint32{skip(uint32(prog.Start))}
	number := map[uint32]uint32{order[0]: 0}
	to := func(i uint32) uint32 {
		i = skip(i)
		n, ok := number[i]
		if !ok {
			n = uint32(len(order))
			number[i] = n
			order = append(order, i)
		}
		return n
	}
	var code, sets []uint32
	type use struct{ code, set int }
	var uses []use
	known := map[string]int{}
	looks := uint32(0)
	for k := 0; k < len(order); k++ {
		in := prog.Inst[order[k]]
		switch in.Op {
		case syntax.InstFail:
			code = append(code, opFail, 0)
		case syntax.InstMatch:
			code = append(code, opMatch, 0)
		case syntax.InstAlt, syntax.InstAltMatch:
			code = append(code, opAlt|to(in.Arg)<<3, to(in.Out))
		case syntax.InstEmptyWidth:
			looks = 1
			code = append(code, opLook|in.Arg<<3, to(in.Out))
		default:
			rs := in.Rune
			if len(rs) == 1 {
				r := rs[0]
				rs = []rune{r, r}
				if syntax.Flags(in.Arg)&syntax.FoldCase != 0 {
					for f := unicode.SimpleFold(r); f != r; f = unicode.SimpleFold(f) {
						rs = append(rs, f, f)
					}
				}
			}
			if len(rs) == 2 && rs[0] == rs[1] {
				code = append(code, opChar|uint32(rs[0])<<3, to(in.Out))
				continue
			}
			set := runeSet(rs)
			key := fmt.Sprint(set)
			at, ok := known[key]
			if !ok {
				at = len(sets)
				known[key] = at
				sets = append(sets, set...)
			}
			uses = append(uses, use{len(code), at})
			code = append(code, opSet, to(in.Out))
		}
	}
	for _, u := range uses {
		code[u.code] |= uint32(3+len(code)+u.set) << 3
	}
	var b []byte
	for _, w := range slices.Concat([]uint32{uint32(len(order)), 0, looks}, code, sets) {
		b = binary.LittleEndian.AppendUint32(b, w)
	}
	return string(b)
}

func runeSet(rs []rune) []uint32 {
	var pairs [][2]rune
	for i := 0; i < len(rs); i += 2 {
		pairs = append(pairs, [2]rune{rs[i], rs[i+1]})
	}
	slices.SortFunc(pairs, func(a, b [2]rune) int { return int(a[0] - b[0]) })
	set := make([]uint32, 5)
	for _, p := range pairs {
		for r := p[0]; r <= p[1] && r < 0x80; r++ {
			set[r/32] |= 1 << (r % 32)
		}
		if p[1] >= 0x80 {
			set = append(set, uint32(max(p[0], 0x80)), uint32(p[1]))
			set[4]++
		}
	}
	return set
}

// --- tables, schema and migrates (native/rt/table.h) ---

// skipTestFns returns the unreachable top-level functions and methods that directly or transitively
// reference test-only built-ins (`call`, `fake_fetch`), such as helper functions and methods in
// tests.zepto that only `test` blocks call. Reachable functions/methods are never skipped.
func skipTestFns(p *Program) map[*FnDecl]bool {
	strMethod := func(t *Type) *FnDecl {
		for _, m := range methodsOf(t) {
			if m.Name == "str" && m.Self && len(m.Params) == 0 && prune(m.t.Ret).K == kStr {
				return m
			}
		}
		return nil
	}
	scanAll := func(roots []any, addFn func(*FnDecl), addType func(*Type)) {
		seenNode := map[any]bool{}
		var scan func(v any)
		scan = func(v any) {
			if v == nil || seenNode[v] {
				return
			}
			seenNode[v] = true
			nvisit(v, func(n any) bool {
				if e, ok := n.(Expr); ok && e.Type() != nil {
					addType(e.Type())
				}
				switch n := n.(type) {
				case *Ident:
					if n.Sym != nil && n.Sym.fn != nil {
						addFn(n.Sym.fn)
					}
				case *Call:
					if n.method != nil {
						addFn(n.method)
					}
					for _, a := range n.argv {
						scan(a)
					}
				case *Param:
					if n.t != nil {
						addType(n.t)
					}
				}
				return true
			})
		}
		for _, r := range roots {
			scan(r)
		}
	}

	// 1. Exact reachability from all non-test entry points (main, globals, routes, everys, migrates,
	//    tables, and all parameter/field defaults and implicit str() methods of reached code/types).
	reach := map[*FnDecl]bool{}
	var queue []*FnDecl
	addReach := func(f *FnDecl) {
		if f != nil && !reach[f] {
			reach[f] = true
			queue = append(queue, f)
		}
	}
	seenType := map[any]bool{}
	var extraRoots []any
	var addReachType func(t *Type)
	addReachType = func(t *Type) {
		if t = prune(t); t == nil {
			return
		}
		for _, a := range t.Args {
			addReachType(a)
		}
		if t.Ret != nil {
			addReachType(t.Ret)
		}
		switch t.K {
		case kStruct:
			if seenType[t.Struct] {
				return
			}
			seenType[t.Struct] = true
			for _, f := range t.Struct.Fields {
				addReachType(f.t)
				if f.Def != nil {
					extraRoots = append(extraRoots, f.Def)
				}
			}
			addReach(strMethod(t))
		case kEnum:
			if seenType[t.Enum] {
				return
			}
			seenType[t.Enum] = true
			for _, v := range t.Enum.Variants {
				for _, f := range v.Fields {
					addReachType(f.t)
					if f.Def != nil {
						extraRoots = append(extraRoots, f.Def)
					}
				}
			}
			addReach(strMethod(t))
		}
	}
	var seedRoots []any
	for _, f := range p.Fns {
		if f.Name == "main" {
			addReach(f)
		}
	}
	for _, l := range p.Lets {
		seedRoots = append(seedRoots, l.X)
		addReachType(l.Pat.t)
	}
	for _, r := range p.Routes {
		seedRoots = append(seedRoots, r.Body)
		addReachType(r.fn.t.Ret)
		for _, q := range r.Params {
			addReachType(q.t)
			if q.Def != nil {
				seedRoots = append(seedRoots, q.Def)
			}
			addReach(q.callFn)
		}
	}
	for _, d := range p.Everys {
		seedRoots = append(seedRoots, d.X, d.Body)
	}
	for _, m := range p.Migrates {
		seedRoots = append(seedRoots, m.Body)
		if m.Row != nil {
			addReachType(m.Row.t)
		}
		if m.Old != nil {
			addReachType(m.Old.t)
		}
	}
	for _, s := range p.Structs {
		if s.Table {
			addReachType(s.t)
		}
	}
	scanAll(seedRoots, addReach, addReachType)
	for len(queue) > 0 || len(extraRoots) > 0 {
		var batch []any
		for len(queue) > 0 {
			f := queue[0]
			queue = queue[1:]
			addReachType(f.t)
			addReachType(f.owner)
			batch = append(batch, f) // walks f.Params[i].Def and f.Body
		}
		if len(extraRoots) > 0 {
			batch = append(batch, extraRoots...)
			extraRoots = nil
		}
		scanAll(batch, addReach, addReachType)
	}

	// 2. Transitive closure of unreachable functions & methods that reference `call` or `fake_fetch`.
	var unreach []*FnDecl
	for _, f := range p.Fns {
		if !reach[f] {
			unreach = append(unreach, f)
		}
	}
	for _, s := range p.Structs {
		for _, m := range s.Methods {
			if !reach[m] {
				unreach = append(unreach, m)
			}
		}
	}
	for _, e := range p.Enums {
		for _, m := range e.Methods {
			if !reach[m] {
				unreach = append(unreach, m)
			}
		}
	}
	skip := map[*FnDecl]bool{}
	refs := map[*FnDecl][]*FnDecl{}
	for _, f := range unreach {
		if usesTestBuiltin(f) {
			skip[f] = true
			continue
		}
		localSeen := map[any]bool{}
		var rlist []*FnDecl
		var refExtra []any
		addRef := func(callee *FnDecl) {
			if callee != nil {
				rlist = append(rlist, callee)
			}
		}
		var addRefType func(t *Type)
		addRefType = func(t *Type) {
			if t = prune(t); t == nil {
				return
			}
			for _, a := range t.Args {
				addRefType(a)
			}
			if t.Ret != nil {
				addRefType(t.Ret)
			}
			switch t.K {
			case kStruct:
				if !localSeen[t.Struct] {
					localSeen[t.Struct] = true
					for _, fd := range t.Struct.Fields {
						addRefType(fd.t)
						if fd.Def != nil {
							refExtra = append(refExtra, fd.Def)
						}
					}
					addRef(strMethod(t))
				}
			case kEnum:
				if !localSeen[t.Enum] {
					localSeen[t.Enum] = true
					for _, v := range t.Enum.Variants {
						for _, fd := range v.Fields {
							addRefType(fd.t)
							if fd.Def != nil {
								refExtra = append(refExtra, fd.Def)
							}
						}
					}
					addRef(strMethod(t))
				}
			}
		}
		addRefType(f.t)
		addRefType(f.owner)
		scanAll([]any{f}, addRef, addRefType)
		for len(refExtra) > 0 {
			batch := refExtra
			refExtra = nil
			for _, ex := range batch {
				if usesTestBuiltin(ex) {
					skip[f] = true
				}
			}
			scanAll(batch, addRef, addRefType)
		}
		refs[f] = rlist
	}
	for changed := true; changed; {
		changed = false
		for _, f := range unreach {
			if skip[f] {
				continue
			}
			for _, callee := range refs[f] {
				if skip[callee] {
					skip[f] = true
					changed = true
					break
				}
			}
		}
	}
	return skip
}

func usesTestBuiltin(root any) bool {
	found := false
	seen := map[any]bool{}
	var walk func(v any)
	walk = func(v any) {
		if found || v == nil || seen[v] {
			return
		}
		seen[v] = true
		nvisit(v, func(n any) bool {
			if c, ok := n.(*Call); ok {
				if id, ok := c.Fn.(*Ident); ok && id.Sym == nil && (id.Name == "call" || id.Name == "fake_fetch") {
					found = true
					return false
				}
				for _, a := range c.argv {
					walk(a)
				}
			}
			return !found
		})
	}
	walk(root)
	return found
}

// copyable reports whether a value of type t can hold mutable data (lists, maps, sets, non-table structs,
// or tuples/optionals/enums containing them).
func copyable(t *Type) bool {
	var check func(t *Type, seen map[any]bool) bool
	check = func(t *Type, seen map[any]bool) bool {
		if t = prune(t); t == nil {
			return false
		}
		switch t.K {
		case kList, kMap, kSet:
			return true
		case kStruct:
			return !t.Struct.Table
		case kOpt, kTuple:
			return slices.ContainsFunc(t.Args, func(a *Type) bool { return check(a, seen) })
		case kEnum:
			if seen[t.Enum] {
				return false
			}
			seen[t.Enum] = true
			for _, v := range t.Enum.Variants {
				for _, f := range v.Fields {
					if check(f.t, seen) {
						return true
					}
				}
			}
		}
		return false
	}
	return check(t, map[any]bool{})
}

// own copies a mutable value read out of a table row, unless it is borrowed in place (gen.own).
func (g *ngen) own(e Expr, borrowed bool, v nval) nval {
	if !borrowed && rowField(e) != nil && copyable(v.t) {
		return g.unword(g.rt("value_copy", tyInt, g.desc(v.t), g.word(v)), v.t)
	}
	return v
}

// ownElem is own for an element that a loop takes out of a list or map of a row (gen.ownElem).
func (g *ngen) ownElem(of Expr, arg int, v nval) nval {
	if rowField(of) != nil {
		et := prune(of.Type()).Args[arg]
		if copyable(et) {
			return g.unword(g.rt("value_copy", tyInt, g.desc(et), g.word(v)), v.t)
		}
	}
	return v
}

func (g *ngen) tableByName(name string) *StructDecl {
	for _, s := range g.prog.Structs {
		if s.Table && s.Name == name {
			return s
		}
	}
	return nil
}

// tableIdent returns the table when e is an *Ident referring to a table as a list (check.go:2232).
func (g *ngen) tableIdent(e Expr) *StructDecl {
	if id, ok := e.(*Ident); ok && id.Sym == nil && id.code == "T_"+id.Name+".list()" {
		return g.tableByName(id.Name)
	}
	return nil
}

func (g *ngen) reserveTables() {
	for _, s := range g.prog.Structs {
		if s.Table {
			// TableDecl is 9 words = 72 bytes; word 0 (table) is zero in file and filled by tables_init.
			g.tableSyms[s] = g.m.AddData(make([]byte, 72))
		}
	}
}

func (g *ngen) tableAddr(s *StructDecl) native.Reg {
	i := native.NewIns(native.OpAddr)
	i.Dst, i.Sym = g.f.NewReg(native.I), g.tableSyms[s]
	g.emit(i)
	return i.Dst
}

// tableCall lowers T.add(...), T.get(id), T.find(...), T.all(...), T.count(...).
func (g *ngen) tableCall(e *Call, f *Field, s *StructDecl) nval {
	t := prune(e.Type())
	a := g.operands(e.argv...)
	td := g.tableAddr(s)
	switch f.Name {
	case "add":
		ncols := len(s.Fields)
		at := int64(g.f.FrameWords)
		g.f.FrameWords += ncols
		fr := native.NewIns(native.OpFrame)
		fr.Dst, fr.Imm = g.f.NewReg(native.I), at
		g.emit(fr)
		g.store(fr.Dst, 0, g.konst(0)) // id filled by table_add
		for i, v := range a {
			g.store(fr.Dst, int64(8*(i+1)), g.word(v))
		}
		return nval{g.rt("table_add", t, td, fr.Dst), t}
	case "get":
		return nval{g.rt("table_get", t, td, a[0].r), t}
	case "find", "all", "count":
		n := len(e.Named)
		var conds native.Reg
		if n == 0 {
			conds = g.konst(0)
		} else {
			at := int64(g.f.FrameWords)
			g.f.FrameWords += 2 * n
			fr := native.NewIns(native.OpFrame)
			fr.Dst, fr.Imm = g.f.NewReg(native.I), at
			g.emit(fr)
			for k, named := range e.Named {
				col := int64(fieldIndex(s, named.Name))
				g.store(fr.Dst, int64(16*k), g.konst(col))
				g.store(fr.Dst, int64(16*k+8), g.word(a[k]))
			}
			conds = fr.Dst
		}
		return nval{g.rt("table_"+f.Name, t, td, g.konst(int64(n)), conds), t}
	}
	unsupported("table `%s.%s`", s.Name, f.Name)
	panic("unreachable")
}

// inRowCall lowers a method called on a part of a table row (builtins.go's Call.inRow).
func (g *ngen) inRowCall(e *Call) nval {
	t := prune(e.Type())
	a := g.operands(e.argv...)
	var rs *StructDecl
	var row native.Reg
	if e.rowChanges {
		rs = tableOf(e.rowField.X.Type())
		row = g.reg(e.rowField.X.Type())
		g.mov(row, g.expr(e.rowField.X).r)
		g.rt("table_before", nil, g.tableAddr(rs), row)
	}
	var res nval
	if e.method != nil {
		regs := make([]native.Reg, len(a))
		for i := range a {
			regs[i] = a[i].r
		}
		res = nval{g.call(g.fnames[e.method], e.method.t.Ret, regs...), t}
	} else {
		f := e.Fn.(*Field)
		res = g.templateWith(e, e.rowEmit, a, f.Name)
	}
	if t.K != kVoid && t.K != kErr && t.K != kNever && res.r != native.NoReg {
		needCopy := copyable(t)
		if e.method == nil && (t.K == kList || t.K == kMap || t.K == kSet) && !copyable(t.Args[len(t.Args)-1]) {
			needCopy = false
		}
		if needCopy {
			res = g.unword(g.rt("value_copy", tyInt, g.desc(t), g.word(res)), t)
		}
		if e.rowChanges && g.isVar[res.r] {
			tmp := g.reg(t)
			g.mov(tmp, res.r)
			res.r = tmp
		}
	}
	if e.rowChanges {
		g.rt("table_after", nil, g.tableAddr(rs), row)
	}
	return res
}

func (g *ngen) declaredAt(p Pos) string {
	return g.prog.Files[p.File].Name + ":" + strconv.Itoa(p.Line)
}

// schemaType writes a type the way tables.jsonl records it (schema.go's schemaType),
// collecting every named struct/enum definition into g.schemaTypes.
func (g *ngen) schemaType(t *Type) string {
	t = prune(t)
	list := func(ts []*Type) string {
		var s []string
		for _, a := range ts {
			s = append(s, g.schemaType(a))
		}
		return strings.Join(s, ", ")
	}
	define := func(name string, def func() string) string {
		if !g.schemaSeen[name] {
			g.schemaSeen[name] = true
			g.schemaTypes = append(g.schemaTypes, schemaTypeDef{name, def()})
		}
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

func (g *ngen) schemaColsData(s *StructDecl, fs []*Param, isTable bool) string {
	if len(fs) == 0 {
		return ""
	}
	const (
		colDefault = 1
		colUnique  = 2
		colIndex   = 4
		colCascade = 8
	)
	b := make([]byte, 56*len(fs))
	sym := g.m.AddData(b)
	base := g.m.DataSym[sym]
	rel := func(off int, to string) {
		g.m.DataRel = append(g.m.DataRel, native.DataRel{Off: off, Sym: to})
	}
	for i, f := range fs {
		off := base + 56*i
		rel(off+0, g.strSym(f.Name))
		rel(off+8, g.strSym(g.schemaType(f.t)))
		if isTable && f.Was != "" {
			rel(off+16, g.strSym(f.Was))
		}
		rel(off+24, g.strSym(g.declaredAt(f.Pos)))
		var flags uint64
		if f.Def != nil {
			flags |= colDefault
		}
		if isTable {
			if f.Unique {
				flags |= colUnique
			}
			if indexable(f.t) {
				flags |= colIndex
			}
			if f.Cascade {
				flags |= colCascade
			}
			if f.Ref != "" {
				rel(off+40, g.tableSyms[g.tableByName(f.Ref)])
			}
			if f.TE != nil && g.tg.hasRule(f.TE) {
				rel(off+48, g.checkFn(s, f))
			}
		}
		binary.LittleEndian.PutUint64(g.m.Data[off+32:], flags)
	}
	return sym
}

func (g *ngen) strArrayData(xs []string) string {
	if len(xs) == 0 {
		return ""
	}
	sym := g.m.AddData(make([]byte, 8*len(xs)))
	base := g.m.DataSym[sym]
	for i, s := range xs {
		g.m.DataRel = append(g.m.DataRel, native.DataRel{Off: base + 8*i, Sym: g.strSym(s)})
	}
	return sym
}

// migrateTouches mirrors schema.go's migrateTouches, returning unquoted strings.
func (g *ngen) migrateTouches(m *MigrateDecl) (names, changes []string) {
	isTable := func(name string) bool { return g.tableByName(name) != nil }
	add := func(to *[]string, s string) {
		if !slices.Contains(*to, s) {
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
						if f.Name == "apply" && a.Type() != nil && tableOf(a.Type()) != nil {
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

// tables emits ProgramDecl and all TableDecl, MigrateDecl, DropDecl, TypeDecl structs (table.h).
func (g *ngen) tables() string {
	p := g.prog
	rel := func(off int, to string) {
		g.m.DataRel = append(g.m.DataRel, native.DataRel{Off: off, Sym: to})
	}
	var tableDecls []string
	for _, s := range p.Structs {
		if !s.Table {
			continue
		}
		tdSym := g.tableSyms[s]
		tdOff := g.m.DataSym[tdSym]
		colsSym := g.schemaColsData(s, s.Fields, true)
		var setsSym string
		if len(s.Uniques) > 0 {
			var words []uint64
			for _, u := range s.Uniques {
				words = append(words, uint64(len(u.Cols)))
				for _, c := range u.Cols {
					words = append(words, uint64(fieldIndex(s, c.Name)))
				}
			}
			sb := make([]byte, 8*len(words))
			for i, w := range words {
				binary.LittleEndian.PutUint64(sb[8*i:], w)
			}
			setsSym = g.m.AddData(sb)
		}
		rel(tdOff+8, g.strSym(s.Name))
		if s.Was != "" {
			rel(tdOff+16, g.strSym(s.Was))
		}
		rel(tdOff+24, g.strSym(g.declaredAt(s.Pos)))
		rel(tdOff+32, g.descSym(s.t))
		binary.LittleEndian.PutUint64(g.m.Data[tdOff+40:], uint64(len(s.Fields)))
		if colsSym != "" {
			rel(tdOff+48, colsSym)
		}
		binary.LittleEndian.PutUint64(g.m.Data[tdOff+56:], uint64(len(s.Uniques)))
		if setsSym != "" {
			rel(tdOff+64, setsSym)
		}
		tableDecls = append(tableDecls, tdSym)
	}
	var migDecls []string
	for i, m := range p.Migrates {
		fnName := fmt.Sprintf("migrate_%d", i)
		g.function(fnName, m.fn)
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
					if col != "" && !slices.Contains(sets, col) {
						sets = append(sets, col)
					}
				}
			}
			return true
		})
		names, changes := g.migrateTouches(m)
		var oldDescSym, oldColsSym string
		var nOldCols int
		if m.Old != nil {
			os := prune(m.Old.t).Struct
			oldDescSym = g.descSym(m.Old.t)
			oldColsSym = g.schemaColsData(os, os.Fields, false)
			nOldCols = len(os.Fields)
		}
		setsSym := g.strArrayData(sets)
		namesSym := g.strArrayData(names)
		changesSym := g.strArrayData(changes)
		// MigrateDecl: 14 words = 112 bytes
		mSym := g.m.AddData(make([]byte, 112))
		mo := g.m.DataSym[mSym]
		rel(mo+0, g.strSym(m.Name))
		if m.Row != nil {
			rel(mo+8, g.tableSyms[m.table])
		}
		if oldDescSym != "" {
			rel(mo+16, oldDescSym)
		}
		if oldColsSym != "" {
			rel(mo+24, oldColsSym)
		}
		binary.LittleEndian.PutUint64(g.m.Data[mo+32:], uint64(nOldCols))
		rel(mo+40, g.strSym(m.hash))
		rel(mo+48, g.strSym(g.declaredAt(m.Pos)))
		binary.LittleEndian.PutUint64(g.m.Data[mo+56:], uint64(len(sets)))
		binary.LittleEndian.PutUint64(g.m.Data[mo+64:], uint64(len(names)))
		binary.LittleEndian.PutUint64(g.m.Data[mo+72:], uint64(len(changes)))
		if setsSym != "" {
			rel(mo+80, setsSym)
		}
		if namesSym != "" {
			rel(mo+88, namesSym)
		}
		if changesSym != "" {
			rel(mo+96, changesSym)
		}
		rel(mo+104, fnName)
		migDecls = append(migDecls, mSym)
	}
	var tablesArrSym, migsArrSym, dropsSym, typesSym string
	if len(tableDecls) > 0 {
		tablesArrSym = g.m.AddData(make([]byte, 8*len(tableDecls)))
		base := g.m.DataSym[tablesArrSym]
		for i, s := range tableDecls {
			rel(base+8*i, s)
		}
	}
	if len(migDecls) > 0 {
		migsArrSym = g.m.AddData(make([]byte, 8*len(migDecls)))
		base := g.m.DataSym[migsArrSym]
		for i, s := range migDecls {
			rel(base+8*i, s)
		}
	}
	if len(p.Drops) > 0 {
		dropsSym = g.m.AddData(make([]byte, 24*len(p.Drops)))
		base := g.m.DataSym[dropsSym]
		for i, d := range p.Drops {
			off := base + 24*i
			rel(off+0, g.strSym(d.Table))
			if d.Col != "" {
				rel(off+8, g.strSym(d.Col))
			}
			rel(off+16, g.strSym(g.declaredAt(d.Pos)))
		}
	}
	if len(g.schemaTypes) > 0 {
		typesSym = g.m.AddData(make([]byte, 16*len(g.schemaTypes)))
		base := g.m.DataSym[typesSym]
		for i, td := range g.schemaTypes {
			off := base + 16*i
			rel(off+0, g.strSym(td.name))
			rel(off+8, g.strSym(td.text))
		}
	}
	serves := false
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
	// ProgramDecl: 9 words = 72 bytes
	pSym := g.m.AddData(make([]byte, 72))
	po := g.m.DataSym[pSym]
	binary.LittleEndian.PutUint64(g.m.Data[po+0:], uint64(len(tableDecls)))
	binary.LittleEndian.PutUint64(g.m.Data[po+8:], uint64(len(migDecls)))
	binary.LittleEndian.PutUint64(g.m.Data[po+16:], uint64(len(p.Drops)))
	binary.LittleEndian.PutUint64(g.m.Data[po+24:], uint64(len(g.schemaTypes)))
	if tablesArrSym != "" {
		rel(po+32, tablesArrSym)
	}
	if migsArrSym != "" {
		rel(po+40, migsArrSym)
	}
	if dropsSym != "" {
		rel(po+48, dropsSym)
	}
	if typesSym != "" {
		rel(po+56, typesSym)
	}
	if serves && p.tables() {
		binary.LittleEndian.PutUint64(g.m.Data[po+64:], 1)
	}
	return pSym
}
