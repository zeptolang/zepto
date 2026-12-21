package main

// The native backend, second stage: strings, lists, tuples and optionals.
//
// Every value is one word. A list is a pointer to {len, cap, data, element size, kind}; a tuple a
// pointer to its words; an optional is 0 for none, else the pointer itself when the type is always
// a pointer, else a pointer to a box with the value (native/rt/rt.h).

import (
	"encoding/binary"
	"strings"

	"github.com/zeptolang/zepto/native"
)

// Offsets in the List of the runtime.
const (
	listLenOff  = 0
	listDataOff = 16
)

// ptrLike reports whether values of the type are pointers that are never 0.
func ptrLike(t *Type) bool {
	switch prune(t).K {
	case kStr, kList, kMap, kSet, kTuple, kStruct, kEnum, kBig, kFn, kHtml:
		return true
	}
	return false
}

// scalar reports whether a value of the type holds no pointer.
func scalar(t *Type) bool {
	switch prune(t).K {
	case kInt, kFloat, kBool, kVar, kNever, kErr:
		return true
	}
	return false
}

func elemSize(t *Type) int64 {
	if prune(t).K == kBool {
		return 1
	}
	return 8
}

func kindOf(scalarData bool) int64 {
	if scalarData {
		return 1 // ATOMIC
	}
	return 0 // SCAN
}

var descKinds = map[Kind]uint64{kInt: 1, kVar: 1, kNever: 1, kErr: 1, kFloat: 2, kBool: 3, kStr: 4, kHtml: 4, kBig: 5, kList: 6, kSet: 7, kMap: 8, kTuple: 9, kOpt: 10, kStruct: 11, kEnum: 12, kFn: 13}

// descSym returns the symbol of the type's description: {kind, n, descriptions of the arguments}.
func (g *ngen) descSym(t *Type) string {
	t = prune(t)
	key := "desc " + t.String()
	if sym, ok := g.strs[key]; ok {
		return sym
	}
	if t.K == kGo || t.K == kPartial {
		unsupported("values of type %s here", t)
	}
	if t.K == kStruct || t.K == kEnum {
		return g.descNamed(t, key)
	}
	args := t.Args
	if t.K == kFn {
		args = nil
	}
	b := make([]byte, 16+8*len(args))
	binary.LittleEndian.PutUint64(b, descKinds[t.K])
	binary.LittleEndian.PutUint64(b[8:], uint64(len(args)))
	sym := g.m.AddData(b)
	g.strs[key] = sym
	for i, a := range args {
		g.m.DataRel = append(g.m.DataRel, native.DataRel{Off: g.m.DataSym[sym] + 16 + 8*i, Sym: g.descSym(a)})
	}
	return sym
}

func (g *ngen) desc(t *Type) native.Reg {
	i := native.NewIns(native.OpAddr)
	i.Dst, i.Sym = g.f.NewReg(native.I), g.descSym(t)
	g.emit(i)
	return i.Dst
}

// word is the value as the 64-bit word the runtime stores: a float becomes its bits.
func (g *ngen) word(v nval) native.Reg {
	if cls(v.t) == native.F {
		return g.op(native.OpFBits, native.I, v.r, native.NoReg)
	}
	return v.r
}

func (g *ngen) unword(r native.Reg, t *Type) nval {
	if cls(t) == native.F {
		return nval{g.op(native.OpBitsF, native.F, r, native.NoReg), t}
	}
	return nval{r, t}
}

// load reads the word at base + off as a value of type t.
func (g *ngen) load(base native.Reg, off int64, t *Type) nval {
	i := native.NewIns(native.OpLoad)
	i.Dst, i.A, i.Imm, i.Size = g.reg(t), base, off, 8
	g.emit(i)
	return nval{i.Dst, t}
}

func (g *ngen) store(base native.Reg, off int64, v native.Reg) {
	i := native.NewIns(native.OpStore)
	i.A, i.Imm, i.C, i.Size = base, off, v, 8
	g.emit(i)
}

// hdr loads the length or the data pointer of a list or string. Only calls change these words, and
// the base is a valid pointer wherever its register is defined: native.Optimize relies on both.
func (g *ngen) hdr(base native.Reg, off int64) native.Reg {
	i := native.NewIns(native.OpLoad)
	i.Dst, i.A, i.Imm, i.Size, i.Hdr = g.f.NewReg(native.I), base, off, 8, true
	g.emit(i)
	return i.Dst
}

func (g *ngen) listLen(l native.Reg) native.Reg { return g.hdr(l, listLenOff) }

func (g *ngen) elemLoad(l, idx native.Reg, et *Type) nval {
	i := native.NewIns(native.OpLoad)
	i.Dst, i.A, i.B, i.Size = g.reg(et), g.hdr(l, listDataOff), idx, uint8(elemSize(et))
	g.emit(i)
	return nval{i.Dst, et}
}

func (g *ngen) elemStore(l, idx native.Reg, v nval, et *Type) {
	i := native.NewIns(native.OpStore)
	i.A, i.B, i.C, i.Size = g.hdr(l, listDataOff), idx, v.r, uint8(elemSize(et))
	g.emit(i)
}

func (g *ngen) bound(idx, n native.Reg) {
	i := native.NewIns(native.OpBound)
	i.A, i.B = idx, n
	g.emit(i)
}

// listIndex evaluates xs[i] up to the checked index. A negative literal counts from the end.
func (g *ngen) listIndex(l native.Reg, idx nval, ie Expr) native.Reg {
	n := g.listLen(l)
	i := idx.r
	if lit, ok := ie.(*IntLit); ok && lit.V.Sign() < 0 {
		i = g.op(native.OpAdd, native.I, n, i)
	}
	g.bound(i, n)
	return i
}

func (g *ngen) newList(et *Type, n int64) native.Reg {
	return g.rt("list_new", listOf(et), g.konst(n), g.konst(elemSize(et)), g.konst(kindOf(scalar(et))))
}

func (g *ngen) emptyOf(t *Type) nval {
	switch t.K {
	case kList:
		return nval{g.newList(t.elem(), 0), t}
	case kMap, kSet:
		return nval{g.newMap(t), t}
	}
	unsupported("values of type %s", t)
	panic("unreachable")
}

// unwrap takes the value out of an optional and fails if it is none.
func (g *ngen) unwrap(v nval) nval {
	inner := prune(v.t).elem()
	bad, ok := g.f.NewBlock(), g.f.NewBlock()
	g.br(v.r, ok, bad)
	g.enter(bad)
	g.rt("rt_none", nil)
	g.dead()
	g.enter(ok)
	return g.unbox(v.r, inner)
}

// unbox reads the value of an optional that is known not to be none.
func (g *ngen) unbox(r native.Reg, inner *Type) nval {
	if ptrLike(inner) { // a register of its own: this one is never 0, the optional's may be
		i := native.NewIns(native.OpMov)
		i.Dst, i.A, i.Hdr = g.reg(inner), r, true
		g.emit(i)
		return nval{i.Dst, inner}
	}
	return g.load(r, 0, inner)
}

func (g *ngen) convData(e *Conv, x nval) nval {
	t := prune(e.t)
	switch e.Kind {
	case "text": // Html as the body of a Response: the same string
		return nval{x.r, t}
	case "opt":
		if x.r == native.NoReg || ptrLike(x.t) {
			return nval{x.r, t}
		}
		return nval{g.rt("rt_box", t, g.word(x)), t}
	case "list":
		switch prune(x.t).K {
		case kStr:
			return nval{g.rt("strChars", t, x.r), t}
		case kMap, kSet:
			return nval{g.rt("map_keys", t, x.r), t}
		}
	}
	unsupported("the conversion of %s to %s", x.t, t)
	panic("unreachable")
}

func (g *ngen) exprData(e Expr) nval {
	t := prune(e.Type())
	switch e := e.(type) {
	case *NoneLit:
		return nval{g.konst(0), t}
	case *ListLit:
		a := g.operands(e.Xs...)
		et := t.elem()
		l := g.newList(et, int64(len(a)))
		if len(a) > 0 {
			data := g.load(l, listDataOff, tyInt).r
			for i, x := range a {
				ins := native.NewIns(native.OpStore)
				ins.A, ins.Imm, ins.C, ins.Size = data, int64(i)*elemSize(et), x.r, uint8(elemSize(et))
				g.emit(ins)
			}
		}
		return nval{l, t}
	case *TupleLit:
		a := g.operands(e.Xs...)
		all := true
		for _, x := range e.Xs {
			all = all && scalar(x.Type())
		}
		p := g.rt("rt_alloc", t, g.konst(int64(8*len(a))), g.konst(kindOf(all)))
		for i, x := range a {
			g.store(p, int64(8*i), x.r)
		}
		return nval{p, t}
	case *Index:
		xt := prune(e.X.Type())
		if xt.K == kTuple {
			return g.own(e, e.borrowed, g.load(g.expr(e.X).r, 8*e.I.(*IntLit).V.Int64(), t))
		}
		a := g.operands(e.X, e.I)
		lit, _ := e.I.(*IntLit)
		switch xt.K {
		case kStr:
			if lit != nil && lit.V.Sign() < 0 {
				return nval{g.rt("strBack", t, a[0].r, a[1].r), t}
			}
			return nval{g.rt("strAt", t, a[0].r, a[1].r), t}
		case kList:
			if lit == nil && !computedIndex(e.I) { // as gen.go's listAt: the error names the length also for a negative index
				g.rt("listAtCheck", tyInt, a[1].r, g.listLen(a[0].r))
			}
			return g.own(e, e.borrowed, g.elemLoad(a[0].r, g.listIndex(a[0].r, a[1], e.I), t))
		case kMap:
			return g.own(e, e.borrowed, g.unword(g.rt("map_at", tyInt, a[0].r, g.word(a[1])), t))
		}
		unsupported("an index on %s", xt)
	case *Slice:
		xs := []Expr{e.X}
		var slot [3]int
		for i, x := range []Expr{e.A, e.B, e.Stp} {
			if x != nil {
				slot[i] = len(xs)
				xs = append(xs, x)
			}
		}
		a := g.operands(xs...)
		args := []native.Reg{a[0].r}
		for i, x := range []Expr{e.A, e.B} {
			switch lit, isLit := x.(*IntLit); {
			case x == nil:
				args = append(args, g.konst(0), g.konst(0)) // noBound
			case isLit && lit.V.Sign() < 0:
				args = append(args, a[slot[i]].r, g.konst(2)) // fromEnd
			default:
				args = append(args, a[slot[i]].r, g.konst(1)) // fromStart
			}
		}
		if e.Stp != nil {
			args = append(args, a[slot[2]].r)
		} else {
			args = append(args, g.konst(1))
		}
		fn := "strSlice"
		if prune(e.X.Type()).K == kList {
			fn = "listSlice"
		}
		return nval{g.rt(fn, t, args...), t}
	case *Field:
		switch {
		case e.alt != nil:
			return g.expr(e.alt)
		case g.variants[e.code] != nil:
			return nval{g.variant(g.variants[e.code]), t}
		case e.tuple >= 0 && e.code == "":
			return g.own(e, e.borrowed, g.load(g.expr(e.X).r, int64(8*e.tuple), t))
		}
		return g.field(e)
	case *Match:
		return g.match(e)
	case *Lambda:
		return nval{g.closure(e.Params, e.Body, e.ret), t}
	case *MapLit:
		var all []Expr
		for i := range e.Keys {
			all = append(all, e.Keys[i], e.Vals[i])
		}
		a := g.operands(all...)
		m := g.newMap(t)
		for i := 0; i < len(a); i += 2 {
			g.rt("map_set", nil, m, g.word(a[i]), g.word(a[i+1]))
		}
		return nval{m, t}
	case *SetLit:
		a := g.operands(e.Xs...)
		m := g.newMap(t)
		for _, x := range a {
			g.rt("set_add", nil, m, g.word(x))
		}
		return nval{m, t}
	case *Unwrap:
		return g.own(e, e.borrowed, g.unwrap(g.expr(e.X)))
	case *Coalesce:
		x := g.expr(e.X)
		res := g.reg(t)
		some, none, done := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
		g.br(x.r, some, none)
		g.enter(some)
		if t.K == kOpt {
			g.mov(res, x.r)
		} else {
			g.mov(res, g.unbox(x.r, prune(x.t).elem()).r)
		}
		g.jmp(done)
		g.enter(none)
		if d := g.expr(e.D); d.r != native.NoReg {
			g.mov(res, d.r)
		}
		g.jmp(done)
		g.enter(done)
		return nval{res, t}
	case *FStr:
		return g.fstr(e)
	case *Comp:
		var res native.Reg
		if e.Kind == 'l' {
			res = g.newList(t.elem(), 0)
		} else {
			res = g.newMap(t)
		}
		var rec func(i int)
		rec = func(i int) {
			if i == len(e.Clauses) {
				switch e.Kind {
				case 'm':
					a := g.operands(e.Key, e.Val)
					g.rt("map_set", nil, res, g.word(a[0]), g.word(a[1]))
				case 's':
					g.rt("set_add", nil, res, g.word(g.expr(e.Val)))
				default:
					g.rt("list_push", nil, res, g.word(g.expr(e.Val)))
				}
				return
			}
			cl := e.Clauses[i]
			g.loop(cl.In, cl.Names, func() {
				skip := g.f.NewBlock()
				for _, c := range cl.Ifs {
					ok := g.f.NewBlock()
					g.br(g.expr(c).r, ok, skip)
					g.enter(ok)
				}
				rec(i + 1)
				g.jmp(skip)
				g.enter(skip)
			})
		}
		rec(0)
		return nval{res, t}
	}
	unsupported("%s", nativeWhat(e))
	panic("unreachable")
}

// fstr translates an f-string: the values first, then their texts in order, then one joined string.
func (g *ngen) fstr(e *FStr) nval {
	if e.Html {
		return g.htmlStr(e)
	}
	// Each field is evaluated and formatted before the next one is evaluated, as Python does:
	// f"{-12:c}{pow(1000, -15, 6)}" fails in the format of the first field.
	var parts []native.Reg
	for _, q := range e.Parts {
		if q.X == nil {
			parts = append(parts, g.str(q.Lit))
			continue
		}
		xs := []Expr{q.X}
		if q.fs != nil {
			for _, w := range []Expr{q.fs.width, q.fs.prec} {
				if w != nil {
					xs = append(xs, w)
				}
			}
		}
		a := g.operands(xs...)
		take := func() nval { v := a[0]; a = a[1:]; return v }
		v := take()
		f := q.fs
		if f == nil {
			parts = append(parts, g.toStr(v))
			continue
		}
		var w, p native.Reg
		if f.width != nil {
			w = take().r
		} else {
			w = g.konst(0)
		}
		if f.prec != nil {
			p = take().r
		} else {
			p = g.konst(-1)
		}
		fn := map[Kind]string{kInt: "fmtInt", kBig: "fmtBig", kFloat: "fmtFloat", kStr: "fmtStr"}[prune(v.t).K]
		if fn == "" {
			fn, v = "fmtStr", nval{g.toStr(v), tyStr}
		}
		flags := int64(f.align) | int64(f.sign)<<8 | int64(f.typ)<<16 | int64(f.comma)<<24
		if f.alt {
			flags |= 1 << 32
		}
		if f.zero {
			flags |= 1 << 33
		}
		parts = append(parts, g.rt(fn, tyStr, v.r, g.str(f.fill), g.konst(flags), w, p))
	}
	return nval{g.concat(parts), tyStr}
}

// concat joins strings into one.
func (g *ngen) concat(parts []native.Reg) native.Reg {
	switch len(parts) {
	case 0:
		return g.str("")
	case 1:
		return parts[0]
	}
	at := int64(g.f.FrameWords)
	g.f.FrameWords += len(parts)
	i := native.NewIns(native.OpFrame)
	i.Dst, i.Imm = g.f.NewReg(native.I), at
	g.emit(i)
	for k, p := range parts {
		g.store(i.Dst, int64(8*k), p)
	}
	return g.rt("strConcatN", tyStr, i.Dst, g.konst(int64(len(parts))))
}

// loopData is a loop over a list or the characters of a string.
func (g *ngen) loopData(e Expr, pat *LetPat, body func()) {
	c, _ := e.(*Call)
	split := pat.Subs != nil && len(pat.Subs) == 2
	i := g.f.NewReg(native.I)
	head, bodyB, next, after := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
	run := func(step func()) {
		g.loops = append(g.loops, &nloop{after, next, len(g.tries)})
		body()
		g.loops = g.loops[:len(g.loops)-1]
		g.jmp(next)
		g.enter(next)
		step()
		g.jmp(head)
		g.enter(after)
	}
	inc := func() {
		ins := native.NewIns(native.OpAdd)
		ins.Dst, ins.A, ins.Imm = i, i, 1
		g.emit(ins)
	}
	hold := func(v nval) native.Reg { // the loop keeps the list it started with, even if the variable changes
		r := g.reg(v.t)
		g.mov(r, v.r)
		return r
	}
	switch {
	case c != nil && c.enum && split:
		a := g.operands(c.argv...)
		l, off := hold(a[0]), hold(a[1])
		et := prune(c.argv[0].Type()).elem()
		g.mov(i, g.konst(0))
		g.jmp(head)
		g.enter(head)
		g.brc(native.LT, i, g.listLen(l), 0, bodyB, after)
		g.enter(bodyB)
		g.assignPat(pat.Subs[0], nval{g.op(native.OpAdd, native.I, i, off), tyInt}, true)
		g.assignPat(pat.Subs[1], g.elemLoad(l, i, et), true)
		run(inc)
	case c != nil && c.items && split:
		m := g.expr(c.argv[0])
		mt := prune(m.t)
		g.mapLoop(m.r, func(held, j native.Reg) {
			g.assignPat(pat.Subs[0], g.mapKey(held, j, mt), true)
			g.assignPat(pat.Subs[1], g.ownElem(c.argv[0], 1, g.mapVal(held, j, mt)), true)
		}, body)
	case prune(e.Type()).K == kList:
		l := hold(g.expr(e))
		g.mov(i, g.konst(0))
		g.jmp(head)
		g.enter(head)
		g.brc(native.LT, i, g.listLen(l), 0, bodyB, after)
		g.enter(bodyB)
		elem := g.elemLoad(l, i, prune(e.Type()).elem())
		if !pat.looks {
			elem = g.ownElem(e, 0, elem)
		}
		g.assignPat(pat, elem, true)
		run(inc)
	case prune(e.Type()).K == kStr:
		s := hold(g.expr(e))
		n := g.load(s, 0, tyInt).r
		k := g.f.NewReg(native.I)
		g.mov(i, g.konst(0))
		g.jmp(head)
		g.enter(head)
		g.brc(native.LT, i, n, 0, bodyB, after)
		g.enter(bodyB)
		g.mov(k, g.rt("strRuneLen", tyInt, s, i))
		g.assignPat(pat, nval{g.rt("strSub", tyStr, s, i, k), tyStr}, true)
		run(func() {
			ins := native.NewIns(native.OpAdd)
			ins.Dst, ins.A, ins.B = i, i, k
			g.emit(ins)
		})
	case prune(e.Type()).K == kMap || prune(e.Type()).K == kSet:
		m := g.expr(e)
		g.mapLoop(m.r, func(held, j native.Reg) { g.assignPat(pat, g.mapKey(held, j, prune(m.t)), true) }, body)
	default:
		unsupported("a loop over %s", e.Type())
	}
}

// unpack stores the parts of a tuple or list in the names of a pattern.
func (g *ngen) unpack(p *LetPat, v nval, declare bool) {
	if v.r == native.NoReg {
		if declare {
			for _, q := range p.Subs {
				g.assignPat(q, v, true)
			}
		}
		return
	}
	t := prune(p.t)
	if t.K == kList {
		g.rt("splitCheck", nil, g.listLen(v.r), g.konst(int64(len(p.Subs))))
		for i, q := range p.Subs {
			g.assignPat(q, g.elemLoad(v.r, g.konst(int64(i)), t.elem()), declare)
		}
		return
	}
	for i, q := range p.Subs {
		g.assignPat(q, g.load(v.r, int64(8*i), prune(t.Args[i])), declare)
	}
}

// nplace is an assignment target whose parts have been evaluated.
type nplace struct {
	get func() nval
	set func(v nval)
}

func (g *ngen) place(e Expr) nplace {
	switch e := e.(type) {
	case *Ident:
		if e.Sym == nil { // _
			return nplace{nil, func(nval) {}}
		}
		if off, ok := g.globals[e.Sym]; ok {
			g.hasValue(e.Sym)
			return nplace{func() nval { return g.expr(e) }, func(v nval) { g.storeGlobal(off, v.r) }}
		}
		sym := e.Sym
		return nplace{func() nval {
			if g.cell[sym] {
				return g.load(g.vars[sym], 0, sym.t)
			}
			t := g.reg(sym.t)
			g.mov(t, g.vars[sym])
			return nval{t, sym.t}
		}, func(v nval) { g.setVar(sym, v.r) }}
	case *Field:
		st := prune(e.X.Type())
		if st.K != kStruct || e.goVar != nil || e.partial != nil || e.tuple >= 0 {
			unsupported("assignment to `.%s` of %s", e.Name, st)
		}
		x := g.reg(st)
		g.mov(x, g.expr(e.X).r)
		i := fieldIndex(st.Struct, e.Name)
		ft := prune(st.Struct.Fields[i].t)
		if s := tableOf(st); s != nil {
			return nplace{func() nval { return g.load(x, int64(8*i), ft) }, func(v nval) {
				g.rt("table_before", nil, g.tableAddr(s), x)
				g.store(x, int64(8*i), v.r)
				g.rt("table_after", nil, g.tableAddr(s), x)
			}}
		}
		if rf := rowField(e); rf != nil { // row.parts[0].qty = 1 changes the row too
			rs := tableOf(rf.X.Type())
			row := g.reg(rf.X.Type())
			g.mov(row, g.expr(rf.X).r)
			return nplace{func() nval { return g.load(x, int64(8*i), ft) }, func(v nval) {
				g.rt("table_before", nil, g.tableAddr(rs), row)
				g.store(x, int64(8*i), v.r)
				g.rt("table_after", nil, g.tableAddr(rs), row)
			}}
		}
		return nplace{func() nval { return g.load(x, int64(8*i), ft) }, func(v nval) { g.store(x, int64(8*i), v.r) }}
	case *Index:
		xt := prune(e.X.Type())
		if xt.K == kMap {
			a := g.operands(e.X, e.I)
			m, k := g.reg(a[0].t), g.f.NewReg(native.I)
			g.mov(m, a[0].r)
			g.mov(k, g.word(a[1]))
			vt := prune(xt.Args[1])
			if rf := rowField(e.X); rf != nil {
				rs := tableOf(rf.X.Type())
				row := g.reg(rf.X.Type())
				g.mov(row, g.expr(rf.X).r)
				return nplace{func() nval { return g.unword(g.rt("map_at", tyInt, m, k), vt) }, func(v nval) {
					g.rt("table_before", nil, g.tableAddr(rs), row)
					g.rt("map_set", nil, m, k, g.word(v))
					g.rt("table_after", nil, g.tableAddr(rs), row)
				}}
			}
			return nplace{func() nval { return g.unword(g.rt("map_at", tyInt, m, k), vt) }, func(v nval) { g.rt("map_set", nil, m, k, g.word(v)) }}
		}
		if xt.K != kList {
			unsupported("assignment to an element of %s", xt)
		}
		a := g.operands(e.X, e.I)
		l, idx := g.reg(a[0].t), g.reg(tyInt)
		g.mov(l, a[0].r)
		g.mov(idx, a[1].r)
		et := xt.elem()
		at := func() native.Reg { return g.listIndex(l, nval{idx, tyInt}, e.I) }
		if rf := rowField(e.X); rf != nil {
			rs := tableOf(rf.X.Type())
			row := g.reg(rf.X.Type())
			g.mov(row, g.expr(rf.X).r)
			return nplace{func() nval { return g.elemLoad(l, at(), et) }, func(v nval) {
				g.rt("table_before", nil, g.tableAddr(rs), row)
				g.elemStore(l, at(), v, et)
				g.rt("table_after", nil, g.tableAddr(rs), row)
			}}
		}
		return nplace{func() nval { return g.elemLoad(l, at(), et) }, func(v nval) { g.elemStore(l, at(), v, et) }}
	}
	unsupported("assignment to %s", nativeWhat(e))
	panic("unreachable")
}

// assignPlace is an assignment to one target that is not a plain name.
func (g *ngen) assignPlace(s *AssignStmt) {
	target := s.Targets[0]
	if s.Op == "=" {
		v := g.expr(s.X) // the value first, then the target, as the Go generator does
		if g.isVar[v.r] {
			t := g.reg(v.t)
			g.mov(t, v.r)
			v.r = t
		}
		pl := g.place(target)
		if v.r != native.NoReg {
			pl.set(v)
		}
		return
	}
	pl := g.place(target)
	raw := s.bin.L
	for {
		if cv, ok := raw.(*Conv); ok {
			raw = cv.X
			continue
		}
		break
	}
	r, ok := raw.(*Raw)
	if !ok {
		raw = s.bin.R
		if r, ok = raw.(*Raw); !ok {
			unsupported("this assignment with an operator")
		}
	}
	if s.Op == "+" && prune(r.t).K == kList {
		rhs := g.expr(s.bin.R).r
		if rf := rowField(target); rf != nil {
			rs := tableOf(rf.X.Type())
			row := g.reg(rf.X.Type())
			g.mov(row, g.expr(rf.X).r)
			g.rt("table_before", nil, g.tableAddr(rs), row)
			g.rt("list_extend", nil, pl.get().r, rhs)
			g.rt("table_after", nil, g.tableAddr(rs), row)
			return
		}
		g.rt("list_extend", nil, pl.get().r, rhs)
		return
	}
	if s.Op == "|" && prune(r.t).K == kSet {
		rhs := g.expr(s.bin.R).r
		if rf := rowField(target); rf != nil {
			rs := tableOf(rf.X.Type())
			row := g.reg(rf.X.Type())
			g.mov(row, g.expr(rf.X).r)
			g.rt("table_before", nil, g.tableAddr(rs), row)
			g.rt("map_update", nil, pl.get().r, rhs)
			g.rt("table_after", nil, g.tableAddr(rs), row)
			return
		}
		g.rt("map_update", nil, pl.get().r, rhs)
		return
	}
	if ot := prune(target.Type()); ot.K == kOpt { // the value inside, and an optional again
		g.raw[r] = g.unwrap(nval{pl.get().r, ot})
		if v := g.expr(s.X); v.r != native.NoReg {
			pl.set(nval{g.wrapOpt(v), ot})
		}
		return
	}
	g.raw[r] = nval{pl.get().r, r.t}
	if v := g.expr(s.X); v.r != native.NoReg {
		pl.set(v)
	}
}

// wrapOpt makes an optional of a value.
func (g *ngen) wrapOpt(v nval) native.Reg {
	if ptrLike(v.t) {
		return v.r
	}
	return g.rt("rt_box", tyInt, g.word(v))
}

// assignMany is a, b = x, y or a, b = pair.
func (g *ngen) assignMany(s *AssignStmt) {
	var vs []nval
	if tu, ok := s.X.(*TupleLit); ok && len(tu.Xs) == len(s.Targets) {
		for _, v := range g.operands(tu.Xs...) {
			t := g.reg(v.t)
			g.mov(t, v.r)
			vs = append(vs, nval{t, v.t})
		}
	} else {
		v := g.expr(s.X)
		t := prune(s.X.Type())
		if t.K == kList {
			g.rt("splitCheck", nil, g.listLen(v.r), g.konst(int64(len(s.Targets))))
		}
		for i := range s.Targets {
			if t.K == kList {
				vs = append(vs, g.elemLoad(v.r, g.konst(int64(i)), t.elem()))
			} else {
				vs = append(vs, g.load(v.r, int64(8*i), prune(t.Args[i])))
			}
		}
	}
	for i, e := range s.Targets {
		g.place(e).set(vs[i])
	}
}

// inData is x in ys for a string or a list.
func (g *ngen) inData(e *Compare, i int, op string, l, r nval) native.Reg {
	t := prune(e.Xs[i+1].Type())
	var has native.Reg
	switch t.K {
	case kStr:
		has = g.rt("strHas", tyBool, r.r, l.r)
	case kList:
		has = g.rt("listHas", tyBool, r.r, g.word(l), g.desc(t.elem()))
	case kMap, kSet:
		has = g.rt("map_has", tyBool, r.r, g.word(l))
	default:
		unsupported("`in` on %s", t)
	}
	if op == "not in" {
		return g.opi(native.OpXor, has, 1)
	}
	return has
}

// tmethod translates $0.name(args) and $0.name of a code template by the type of $0.
func (g *ngen) tmethod(n *tnode, a []nval, name string) nval {
	recv := g.tnode(n.args[0], a, name, nil)
	var args []nval
	for _, x := range n.args[1:] {
		args = append(args, g.tnode(x, a, name, nil))
	}
	rt := prune(recv.t)
	void := nval{native.NoReg, tyVoid}
	switch rt.K {
	case kList:
		et := rt.elem()
		switch n.name {
		case "len":
			return nval{g.listLen(recv.r), tyInt}
		case "append":
			g.rt("list_push", nil, recv.r, g.word(args[0]))
			return void
		case "extend":
			g.rt("list_extend", nil, recv.r, args[0].r)
			return void
		case "insert":
			g.rt("list_insert", nil, recv.r, args[0].r, g.word(args[1]))
			return void
		case "pop", "popFront":
			return g.unword(g.rt("list_"+n.name, tyInt, recv.r), et)
		case "popAt":
			return g.unword(g.rt("list_popAt", tyInt, recv.r, args[0].r), et)
		case "reverse", "clear":
			g.rt("list_"+n.name, nil, recv.r)
			return void
		case "copy":
			return nval{g.rt("list_copy", rt, recv.r), rt}
		}
	case kMap:
		kt, vt := prune(rt.Args[0]), prune(rt.Args[1])
		switch n.name {
		case "len":
			return nval{g.load(recv.r, 0, tyInt).r, tyInt}
		case "get":
			return g.mapGet(recv, args[0], false)
		case "getOr", "setdefault", "popOr":
			return g.unword(g.rt("map_"+n.name, tyInt, recv.r, g.word(args[0]), g.word(args[1])), vt)
		case "pop":
			return g.unword(g.rt("map_pop", tyInt, recv.r, g.word(args[0])), vt)
		case "keys":
			return nval{g.rt("map_keys", tyInt, recv.r), listOf(kt)}
		case "values":
			return nval{g.rt("map_values", tyInt, recv.r, g.konst(elemSize(vt))), listOf(vt)}
		case "update":
			g.rt("map_update", nil, recv.r, args[0].r)
			return void
		case "copy":
			return nval{g.rt("map_copy", rt, recv.r), rt}
		case "clear":
			g.rt("map_clear", nil, recv.r)
			return void
		}
	case kSet:
		et := prune(rt.Args[0])
		switch n.name {
		case "len":
			return nval{g.load(recv.r, 0, tyInt).r, tyInt}
		case "add", "remove", "discard":
			g.rt("set_"+n.name, nil, recv.r, g.word(args[0]))
			return void
		case "update":
			g.rt("set_update", nil, recv.r, args[0].r)
			return void
		case "union", "intersection", "difference", "symmetric":
			return nval{g.rt("set_"+n.name, rt, recv.r, args[0].r), rt}
		case "issubset", "issuperset":
			return nval{g.rt("set_"+n.name, tyBool, recv.r, args[0].r), tyBool}
		case "copy":
			return nval{g.rt("set_copy", rt, recv.r), rt}
		case "clear":
			g.rt("map_clear", nil, recv.r)
			return void
		case "pop":
			return g.unword(g.rt("set_pop", tyInt, recv.r), et)
		}
	case kOpt:
		if n.name == "ok" {
			i := native.NewIns(native.OpSet)
			i.Dst, i.A, i.Cond = g.f.NewReg(native.I), recv.r, native.NE
			g.emit(i)
			return nval{i.Dst, tyBool}
		}
	case kBig:
		if n.name == "Sign" {
			return nval{g.rt("bigSign", tyInt, recv.r), tyInt}
		}
	}
	unsupported("`%s` of %s", name, rt)
	panic("unreachable")
}

// tcall translates the runtime functions that take a comparison or equality function in Go: here
// they take the description of the element type.
func (g *ngen) tcall(n *tnode, a []nval, name string) (nval, bool) {
	arg := func(i int) nval { return g.tnode(n.args[i], a, name, nil) }
	void := nval{native.NoReg, tyVoid}
	switch n.name {
	case "math1", "math2": // math1("sin", math.Sin, $0): the function, then rt.go's mathResult
		if len(n.args) < 3 || n.args[0].kind != "str" || n.args[1].kind != "name" || !strings.HasPrefix(n.args[1].name, "math.") {
			unsupported("`%s`", name)
		}
		var xs []native.Reg
		for i := range n.args[2:] {
			xs = append(xs, arg(2+i).r)
		}
		r := g.rt(strings.ReplaceAll(n.args[1].name, ".", "_"), tyFloat, xs...)
		y := g.fconst(0)
		if len(xs) == 2 {
			y = xs[1]
		}
		return nval{g.rt("mathResult", tyFloat, r, g.str(n.args[0].name), g.konst(int64(len(xs))), xs[0], y), tyFloat}, true
	case "len":
		return nval{g.load(arg(0).r, 0, tyInt).r, tyInt}, true
	case "listIndex", "listCount", "listRemove":
		l, x := arg(0), arg(1)
		et := prune(l.t).elem()
		if n.name == "listRemove" {
			g.rt(n.name, nil, l.r, g.word(x), g.desc(et))
			return void, true
		}
		return nval{g.rt(n.name, tyInt, l.r, g.word(x), g.desc(et)), tyInt}, true
	case "sortList", "sortListTop", "sorted", "sortedTop":
		l, rev := arg(0), arg(2)
		lt := prune(l.t)
		if n.name == "sortList" || n.name == "sortListTop" {
			g.rt("sortList", nil, l.r, g.desc(lt.elem()), rev.r)
			return void, true
		}
		return nval{g.rt("sorted", lt, l.r, g.desc(lt.elem()), rev.r), lt}, true
	case "best":
		l, sign := arg(0), arg(1)
		et := prune(l.t).elem()
		if len(n.args) == 4 {
			def := arg(3)
			return g.unword(g.rt("bestOr", tyInt, l.r, sign.r, g.desc(et), g.word(def)), et), true
		}
		return g.unword(g.rt("best", tyInt, l.r, sign.r, g.desc(et)), et), true
	case "heappush":
		h, x := arg(0), arg(1)
		g.rt("heappush", nil, h.r, g.word(x), g.desc(prune(h.t).elem()))
		return void, true
	case "heappop":
		h := arg(0)
		et := prune(h.t).elem()
		return g.unword(g.rt("heappop", tyInt, h.r, g.desc(et)), et), true
	case "heapify":
		h := arg(0)
		g.rt("heapify", nil, h.r, g.desc(prune(h.t).elem()))
		return void, true
	case "flat": // m.get(k) of a map of optionals
		if in := n.args[0]; in.kind == "method" && in.name == "get" {
			return g.mapGet(g.tnode(in.args[0], a, name, nil), g.tnode(in.args[1], a, name, nil), true), true
		}
	case "setFrom":
		l := arg(0)
		et := prune(l.t).elem()
		return nval{g.rt("setFrom", tyInt, l.r, g.desc(et), g.konst(kindOf(scalar(et)))), setOf(et)}, true
	case "copyStruct":
		x := arg(0)
		st := prune(x.t)
		all := true
		for _, f := range st.Struct.Fields {
			all = all && scalar(f.t)
		}
		return nval{g.rt("copyWords", st, x.r, g.konst(int64(8*max(len(st.Struct.Fields), 1))), g.konst(kindOf(all))), st}, true
	case "sortListBy", "sortListByTop", "sortedBy", "sortedByTop":
		l, key, rev := arg(0), arg(1), arg(3)
		lt := prune(l.t)
		if n.name == "sortedBy" || n.name == "sortedByTop" {
			l = nval{g.rt("list_copy", lt, l.r), lt}
		}
		keys, kt := g.keysOf(l, key)
		g.rt("sortByKeys", nil, l.r, keys, g.desc(kt), rev.r)
		if n.name == "sortedBy" || n.name == "sortedByTop" {
			return l, true
		}
		return void, true
	case "bestBy":
		l, sign, key := arg(0), arg(1), arg(2)
		et := prune(l.t).elem()
		res := g.reg(et)
		empty, some, done := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
		g.brc(native.EQ, g.load(l.r, listLenOff, tyInt).r, native.NoReg, 0, empty, some)
		g.enter(empty)
		if len(n.args) == 5 {
			g.mov(res, arg(4).r)
			g.jmp(done)
		} else {
			g.rt("fail", nil, g.str("min or max of an empty list"))
			g.dead()
		}
		g.enter(some)
		keys, kt := g.keysOf(l, key)
		i := g.rt("bestByKeys", tyInt, keys, sign.r, g.desc(kt))
		g.bound(i, g.load(l.r, listLenOff, tyInt).r)
		g.mov(res, g.elemLoad(l.r, i, et).r)
		g.jmp(done)
		g.enter(done)
		return nval{res, et}, true
	case "mapList", "filterList": // mapList(f, xs): the function first, as it is written
		f, l := arg(0), arg(1)
		et := prune(l.t).elem()
		rt := et
		if n.name == "mapList" {
			rt = prune(prune(f.t).Ret)
		}
		res := g.newList(rt, 0)
		cnt := g.load(l.r, listLenOff, tyInt).r
		i := g.f.NewReg(native.I)
		g.mov(i, g.konst(0))
		head, body, next, after := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
		g.jmp(head)
		g.enter(head)
		g.brc(native.LT, i, cnt, 0, body, after)
		g.enter(body)
		g.bound(i, g.load(l.r, listLenOff, tyInt).r)
		x := g.elemLoad(l.r, i, et)
		if g.isVar[x.r] {
			unsupported("`%s`", name)
		}
		y := g.callValue(f.r, []nval{x}, prune(prune(f.t).Ret))
		if n.name == "mapList" {
			g.rt("list_push", nil, res, g.word(y))
		} else {
			keep := g.f.NewBlock()
			g.br(y.r, keep, next)
			g.enter(keep)
			g.rt("list_push", nil, res, g.word(x))
		}
		g.jmp(next)
		g.enter(next)
		ins := native.NewIns(native.OpAdd)
		ins.Dst, ins.A, ins.Imm = i, i, 1
		g.emit(ins)
		g.jmp(head)
		g.enter(after)
		return nval{res, listOf(rt)}, true
	}
	return nval{}, false
}

// assert fails with the text of the statement and, for a comparison, both sides (gen.assert).
func (g *ngen) assert(s *AssertStmt) {
	var cond native.Reg
	var a []nval
	c, sides := s.X.(*Compare)
	if sides = sides && len(c.Ops) == 1 && !(c.Ops[0] == "!=" && (isNone(c.Xs[0]) || isNone(c.Xs[1]))); sides {
		a = g.operands(c.Xs...)
		for i := range a {
			if g.isVar[a[i].r] {
				t := g.reg(a[i].t)
				g.mov(t, a[i].r)
				a[i].r = t
			}
		}
		cond = g.compare1(c, 0, c.Ops[0], a[0], a[1])
	} else {
		cond = g.expr(s.X).r
	}
	bad, ok := g.f.NewBlock(), g.f.NewBlock()
	g.br(cond, ok, bad)
	g.enter(bad)
	msg := g.str("")
	if _, lit := s.Msg.(*StrLit); s.Msg != nil && !lit { // a literal message is in the text already
		msg = g.expr(s.Msg).r
	}
	shown := [2]native.Reg{msg, msg}
	structs := int64(0)
	if sides {
		for i, x := range c.Xs {
			if isNone(x) {
				shown[i] = g.str("none")
			} else {
				shown[i] = g.rt("rt_show", tyStr, g.desc(x.Type()), g.word(a[i]))
			}
		}
		if c.Ops[0] == "==" && c.ts[0] != nil && prune(c.ts[0]).K == kStruct {
			structs = 1
		}
	}
	flag := int64(0)
	if sides {
		flag = 1
	}
	g.rt("assertFail", nil, g.str(s.Text), msg, g.konst(flag), shown[0], shown[1], g.konst(structs))
	g.dead()
	g.enter(ok)
}

// computedIndex is gen.go's test for an index that Go cannot compute when it compiles: one that reads
// a variable, a field or an element.
func computedIndex(i Expr) bool {
	computed := false
	visit(i, func(n any) bool {
		switch n := n.(type) {
		case *Ident:
			computed = computed || n.Sym != nil
		case *Field, *Index:
			computed = true
		}
		return !computed
	})
	return computed
}

// oneByteExpr reports whether e is a str of one byte whose byte can be read directly: an ASCII
// literal of one character, or s[i] with an index that is not a negative literal (gen.oneByte).
func oneByteExpr(e Expr) bool {
	switch e := e.(type) {
	case *StrLit:
		return len(e.V) == 1 && e.V[0] < 128
	case *Index:
		lit, isLit := e.I.(*IntLit)
		return prune(e.X.Type()).K == kStr && !(isLit && lit.V.Sign() < 0)
	}
	return false
}

func (g *ngen) byteOf(e Expr) native.Reg {
	if l, ok := e.(*StrLit); ok {
		return g.konst(int64(l.V[0]))
	}
	ix := e.(*Index)
	a := g.operands(ix.X, ix.I)
	bad, ok := g.f.NewBlock(), g.f.NewBlock()
	g.brc(native.ULT, a[1].r, g.hdr(a[0].r, 0), 0, ok, bad)
	g.enter(bad)
	g.rt("strAt", nil, a[0].r, a[1].r) // fails with the message of the runtime
	g.dead()
	g.enter(ok)
	i := native.NewIns(native.OpLoad)
	i.Dst, i.A, i.B, i.Size = g.f.NewReg(native.I), g.hdr(a[0].r, 8), a[1].r, 1
	g.emit(i)
	return i.Dst
}
