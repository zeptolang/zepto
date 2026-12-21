package native

import (
	"fmt"
	"os"
	"strings"
)

// The check mode of the release build (ZEPTO_LL_CHECK=1): it distrusts everything that the translator and Optimize
// promise and the machine code relies on. It works in two ways at once.
//
// While it writes a function it proves, from the representation after Optimize and for every path, that
//
//	the base of a header load is assigned, is a register for which the translator promised a list or string
//	  (llpromise, made before Optimize), and is not one that is compared with none elsewhere, unless this path has
//	  made that comparison: so a load that moved to an earlier place still has a valid base there;
//	the data pointer and the length used at an element or at OpBound are those of the list now: no call and no
//	  assignment of the list came between;
//	the index of an element was compared with that length.
//
// What cannot be proved is written to stderr, "llcheck: FUNCTION bBLOCK iINSTRUCTION: ...", whatever the data of a run
// would be. And it writes tests into the program, which stop it with status 99 and a line of the same form, for what
// the values show: every address is asked of the collector (rt_check in release_test/check.c), lengths and data
// pointers are read again, a register that is not assigned on every path has a flag, and where the variant of an enum
// was compared, the values after it are read only while the object still has it. (The representation does not say
// whether an object is an enum, a tuple or a struct: a value read without any comparison is only found when it lies
// outside of the object.)
type llcheck struct {
	g     *llgen
	in    []*llfacts // what holds at the start of every block
	now   *llfacts
	flags map[Reg]bool // registers that are read where they are not assigned on every path
	*llpromise
}

// llpromise is what the translator says about the registers of a function before Optimize.
type llpromise struct {
	valid map[Reg]bool // a list or string, never none: the base of a header load, and what such a register is a copy of
	maybe map[Reg]bool // compared with none or given none somewhere, and copies of it; not a copy that ngen.unbox marks
}

func newPromise(f *Func) *llpromise {
	p := &llpromise{hdrBases(f), map[Reg]bool{}}
	zero := map[Reg]bool{}
	for _, b := range f.Blocks {
		for k := range b.Ins {
			i := &b.Ins[k]
			if i.Op == OpConst && i.Imm == 0 {
				zero[i.Dst] = true
			}
			if (i.Op == OpBr || i.Op == OpSet) && i.B == NoReg && i.Imm == 0 && (i.Cond == EQ || i.Cond == NE) {
				p.maybe[i.A] = true
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, b := range f.Blocks {
			for k := range b.Ins {
				i := &b.Ins[k]
				if i.Op != OpMov || i.Hdr {
					continue
				}
				if p.valid[i.Dst] && !p.valid[i.A] {
					p.valid[i.A], changed = true, true
				}
				if (p.maybe[i.A] || zero[i.A]) && !p.maybe[i.Dst] {
					p.maybe[i.Dst], changed = true, true
				}
			}
		}
	}
	return p
}

type llfact struct {
	kind byte
	a, b Reg
	n    int64
}

// The facts, beside the registers that are assigned:
//
//	'E' a and b hold the same value
//	'H' a holds the word at n of the header of b; 'h' the same, loaded like a field, so that a store may change it
//	'B' a is below the length of b as an unsigned number; 'S' as a signed one (the counter of a loop)
//	'T' a holds the first word of b
//	'V' the first word of b is n
//	'N' a is not 0; 'C' a is n; 'L' b has n elements
type llfacts struct {
	set  map[llfact]bool
	done []uint64
}

func (s *llfacts) copy() *llfacts {
	c := &llfacts{map[llfact]bool{}, append([]uint64(nil), s.done...)}
	for f := range s.set {
		c.set[f] = true
	}
	return c
}

func (s *llfacts) assigned(r Reg) bool { return s.done[r/64]>>(r%64)&1 != 0 }

// meet keeps what holds in both, and reports whether s changed.
func (s *llfacts) meet(t *llfacts) bool {
	changed := false
	for f := range s.set {
		if !t.set[f] {
			delete(s.set, f)
			changed = true
		}
	}
	for i := range s.done {
		if x := s.done[i] & t.done[i]; x != s.done[i] {
			s.done[i], changed = x, true
		}
	}
	return changed
}

func (s *llfacts) same(r Reg) []Reg {
	out := []Reg{r}
	for f := range s.set {
		if f.kind == 'E' && f.a == r {
			out = append(out, f.b)
		}
	}
	return out
}

// add adds a fact for all registers that hold the same two values.
func (s *llfacts) add(f llfact) {
	as, bs := []Reg{f.a}, []Reg{f.b}
	if f.a != NoReg {
		as = s.same(f.a)
	}
	if f.b != NoReg {
		bs = s.same(f.b)
	}
	for _, a := range as {
		for _, b := range bs {
			s.set[llfact{f.kind, a, b, f.n}] = true
		}
	}
}

func (s *llfacts) assign(r Reg) {
	s.done[r/64] |= 1 << (r % 64)
	for f := range s.set {
		if f.a == r || f.b == r {
			delete(s.set, f)
		}
	}
}

// lists are the lists whose length r holds.
func (s *llfacts) lists(r Reg) []Reg {
	var out []Reg
	for f := range s.set {
		if (f.kind == 'H' || f.kind == 'h') && f.a == r && f.n == 0 {
			out = append(out, f.b)
		}
	}
	return out
}

func (s *llfacts) step(i *Ins) {
	switch i.Op {
	case OpMov:
		if i.Dst == i.A {
			return
		}
		s.assign(i.Dst)
		var more []llfact
		for f := range s.set {
			if f.a == i.A {
				more = append(more, llfact{f.kind, i.Dst, f.b, f.n})
			}
			if f.b == i.A {
				more = append(more, llfact{f.kind, f.a, i.Dst, f.n})
			}
		}
		for _, f := range append(more, llfact{'E', i.Dst, i.A, 0}, llfact{'E', i.A, i.Dst, 0}) {
			if f.a != f.b {
				s.set[f] = true
			}
		}
		return
	case OpCall, OpCallR:
		if i.Sym == "rt_alloc" { // changes no list
			break
		}
		if i.Sym == "splitCheck" && len(i.Args) == 2 { // fails unless the length is the number of names
			for _, l := range s.lists(i.Args[0]) {
				for f := range s.set {
					if f.kind == 'C' && f.a == i.Args[1] {
						s.add(llfact{'L', NoReg, l, f.n})
					}
				}
			}
		}
		for f := range s.set {
			// A call can change every list, but neither registers nor the variant of an enum. rt_try_enter comes
			// back a second time, with everything assigned since.
			if f.kind == 'H' || f.kind == 'h' || f.kind == 'B' || f.kind == 'S' || f.kind == 'L' && i.Sym != "splitCheck" || i.Sym == "rt_try_enter" {
				delete(s.set, f)
			}
		}
	case OpStore: // of a field, perhaps of the object of the fact; the header of a list is only written by calls
		if i.B == NoReg {
			for f := range s.set {
				if f.kind == 'h' && f.n == i.Imm || (f.kind == 'V' || f.kind == 'T') && i.Imm == 0 {
					delete(s.set, f)
				}
			}
		}
	case OpBound:
		if i.B != NoReg {
			for _, l := range s.lists(i.B) {
				s.add(llfact{'B', i.A, l, 0})
			}
		}
	}
	if i.Dst == NoReg {
		return
	}
	a := i.A
	s.assign(i.Dst)
	if i.Op == OpConst {
		s.add(llfact{'C', i.Dst, NoReg, i.Imm})
		if i.Imm != 0 {
			s.add(llfact{'N', i.Dst, NoReg, 0})
		}
	}
	if i.Op != OpLoad || i.Dst == a {
		return
	}
	if i.Hdr {
		s.add(llfact{'H', i.Dst, a, i.Imm})
	} else if i.B == NoReg && i.Size == 8 {
		s.add(llfact{'h', i.Dst, a, i.Imm})
	}
	if i.B == NoReg && i.Imm == 0 && i.Size == 8 && !i.Hdr {
		s.add(llfact{'T', i.Dst, a, 0})
	}
}

// edge adds what a branch tells on the way to T (or to E).
func (s *llfacts) edge(i *Ins, taken bool) {
	if i.Op != OpBr {
		return
	}
	c := i.Cond
	if !taken {
		c = c.Not()
	}
	if i.B == NoReg {
		if c == EQ {
			for f := range s.set {
				if f.kind == 'T' && f.a == i.A {
					s.add(llfact{'V', NoReg, f.b, i.Imm})
				}
			}
		}
		if c == NE && i.Imm == 0 || c == GT && i.Imm >= 0 || c == LT && i.Imm <= 0 {
			s.add(llfact{'N', i.A, NoReg, 0})
		}
		return
	}
	switch c {
	case ULT, LT:
		for _, l := range s.lists(i.B) {
			s.add(llfact{map[Cond]byte{ULT: 'B', LT: 'S'}[c], i.A, l, 0})
		}
	case GT:
		for _, l := range s.lists(i.A) {
			s.add(llfact{'S', i.B, l, 0})
		}
	}
}

// newCheck finds what holds at the start of every block.
func newCheck(g *llgen, f *Func, promise *llpromise) *llcheck {
	c := &llcheck{g: g, in: make([]*llfacts, len(f.Blocks)), flags: map[Reg]bool{}, llpromise: promise}
	start := &llfacts{map[llfact]bool{}, make([]uint64, len(f.Class)/64+1)}
	for _, p := range f.Params {
		start.assign(p)
	}
	c.in[0] = start
	work := []int{0}
	queued := map[int]bool{0: true}
	for len(work) > 0 {
		n := work[0]
		work, queued[n] = work[1:], false
		s := c.in[n].copy()
		pass := func(to int, s *llfacts) {
			if to >= len(f.Blocks) {
				return
			}
			if c.in[to] == nil {
				c.in[to] = s
			} else if !c.in[to].meet(s) {
				return
			}
			if !queued[to] {
				work, queued[to] = append(work, to), true
			}
		}
		ended := false
		for k := range f.Blocks[n].Ins {
			i := &f.Blocks[n].Ins[k]
			if i.Op < OpJmp {
				s.step(i)
				continue
			}
			if i.T != nil && i.T != i.E {
				t := s.copy()
				t.edge(i, true)
				pass(i.T.ID, t)
			}
			if i.E != nil {
				if i.T != i.E {
					s.edge(i, false)
				}
				pass(i.E.ID, s)
			}
			ended = true
			break
		}
		if !ended {
			pass(n+1, s)
		}
	}
	for n, b := range f.Blocks {
		if c.in[n] == nil {
			continue
		}
		s := c.in[n].copy()
		for k := range b.Ins {
			b.Ins[k].uses(func(r Reg) {
				if !s.assigned(r) {
					c.flags[r] = true
				}
			})
			s.step(&b.Ins[k])
		}
	}
	return c
}

// report says what could not be proved.
func (c *llcheck) report(at, format string, a ...any) {
	fmt.Fprintf(os.Stderr, "llcheck: %s: %s\n", at, fmt.Sprintf(format, a...))
}

// fail writes a test: the program stops if the condition cond (an i1) does not hold.
func (c *llcheck) need(cond, at, text, value string) {
	g := c.g
	name := fmt.Sprintf("@check.%d", len(g.decl))
	msg := at + ": " + text
	g.decl[name] = fmt.Sprintf(`%s = private constant [%d x i8] c"%s\00"`, name, len(msg)+1, strings.NewReplacer(`\`, `\5C`, `"`, `\22`).Replace(msg))
	g.decl["rt_check_fail"] = "declare void @rt_check_fail(ptr, i64) noreturn nounwind cold"
	g.n++
	n := g.n
	g.p("  br i1 %s, label %%good%d, label %%bad%d\n", cond, n, n)
	g.rare += fmt.Sprintf("bad%d:\n  call void @rt_check_fail(ptr %s, i64 %s)\n  unreachable\n", n, name, value)
	g.label(fmt.Sprintf("good%d", n))
}

// block writes the test that size bytes at address lie in one living block, in the data or on the stack.
func (c *llcheck) block(address string, size int, store bool, at, what string) {
	g := c.g
	g.decl["rt_check"] = "declare i64 @rt_check(i64, i64, i64)"
	w := 0
	if store {
		w = 1
	}
	ok := g.tmp("icmp eq i64 %s, 0", g.tmp("call i64 @rt_check(i64 %s, i64 %d, i64 %d)", address, size, w))
	c.need(ok, at, what+" is no valid address", address)
}

// before writes the tests for an instruction.
func (c *llcheck) before(i *Ins, b *Block, k int) {
	g, s := c.g, c.now
	at := fmt.Sprintf("%s b%d i%d (%s)", g.f.Name, b.ID, k, opNames[i.Op])
	i.uses(func(r Reg) {
		if !s.assigned(r) {
			if i.Op == OpLoad && i.Hdr {
				c.report(at, "the base %d of a header load is not assigned on every path to here", r)
			}
			set := g.tmp("load volatile i1, ptr %%set%d, align 1", r)
			c.need(set, at, fmt.Sprintf("register %d is read before it is assigned", r), "0")
		}
	})
	switch i.Op {
	case OpLoad, OpStore:
		base := g.get(i.A)
		if i.Op == OpLoad && i.Hdr {
			if !c.valid[i.A] {
				c.report(at, "the base %d of a header load is not one that the translator promised", i.A)
			} else if c.maybe[i.A] && !s.set[llfact{'N', i.A, NoReg, 0}] {
				c.report(at, "the base %d of a header load may be none: it is compared with none elsewhere", i.A)
			}
			c.need(g.tmp("icmp ne i64 %s, 0", base), at, "the list or string is none", base)
			c.block(base, 16, false, at, "the list or string")
			return
		}
		size := int(i.Size)
		if size == 0 {
			size = 8
		}
		if i.B == NoReg {
			c.need(g.tmp("icmp ne i64 %s, 0", base), at, "the base is none", base)
			c.block(g.tmp("add i64 %s, %d", base, i.Imm), size, i.Op == OpStore, at, "the object")
			if i.Op == OpLoad && i.Imm >= 8 {
				for f := range s.set {
					if f.kind == 'V' && f.b == i.A {
						tag := g.tmp("load i64, ptr %s, align 8", g.tmp("inttoptr i64 %s to ptr", base))
						c.need(g.tmp("icmp eq i64 %s, %d", tag, f.n), at, "the enum has another variant", tag)
					}
				}
			}
			return
		}
		x := g.get(i.B)
		fresh, checked := false, false
		for f := range s.set {
			if (f.kind == 'H' || f.kind == 'h') && f.a == i.A && f.n != 0 {
				fresh = true
				l := g.tmp("inttoptr i64 %s to ptr", g.get(f.b))
				data := g.tmp("load i64, ptr %s, align 8", g.tmp("getelementptr i8, ptr %s, i64 %d", l, f.n))
				c.need(g.tmp("icmp eq i64 %s, %s", data, base), at, "the data pointer is not the one of the list any more", base)
				n := g.tmp("load i64, ptr %s, align 8", l)
				c.need(g.tmp("icmp ult i64 %s, %s", x, n), at, "the index is not below the length", x)
				checked = checked || s.set[llfact{'B', i.B, f.b, 0}] || s.set[llfact{'S', i.B, f.b, 0}]
				for n := range s.set {
					for m := range s.set {
						checked = checked || n.kind == 'L' && n.b == f.b && m.kind == 'C' && m.a == i.B && m.n >= 0 && m.n < n.n
					}
				}
			}
		}
		if !fresh {
			c.report(at, "the data pointer %d may be an old one", i.A)
		} else if !checked {
			c.report(at, "the index %d was not compared with the length", i.B)
		}
		c.block(g.tmp("add i64 %s, %s", base, g.tmp("mul i64 %s, %d", x, size)), size, i.Op == OpStore, at, "the element")
	case OpBound:
		if i.B == NoReg {
			return
		}
		ls := s.lists(i.B)
		if len(ls) == 0 {
			c.report(at, "%d may be an old length", i.B)
		}
		for _, l := range ls {
			n := g.tmp("load i64, ptr %s, align 8", g.tmp("inttoptr i64 %s to ptr", g.get(l)))
			have := g.get(i.B)
			c.need(g.tmp("icmp eq i64 %s, %s", n, have), at, "the length is not the one of the list any more", have)
		}
	case OpSDiv:
		if i.B == NoReg {
			if i.Imm == 0 {
				c.report(at, "a division by 0")
			}
			return
		}
		y := g.get(i.B)
		c.need(g.tmp("icmp ne i64 %s, 0", y), at, "the divisor is 0", y)
	case OpFToI:
		x := g.get(i.A)
		in := g.tmp("and i1 %s, %s", g.tmp("fcmp oge double %s, 0xC3E0000000000000", x), g.tmp("fcmp olt double %s, 0x43E0000000000000", x))
		c.need(in, at, "the float is out of the range of int", g.tmp("bitcast double %s to i64", x))
	case OpLoadG, OpStoreG:
		if i.Sym == "bss" && (i.Imm < 0 || i.Imm+8 > int64(g.m.BSS)) {
			c.report(at, "a global outside of bss: %d", i.Imm)
		}
	case OpCallR:
		fn := g.get(i.A)
		c.need(g.tmp("icmp ne i64 %s, 0", fn), at, "the function is none", fn)
		c.block(fn, 4, false, at, "the function")
	case OpDead:
		c.need("false", at, "a place that cannot be reached", "0")
	}
}

// after tests the promise for the bases of header loads where they get their value, and goes on with the facts.
func (c *llcheck) after(i *Ins, b *Block, k int) {
	if i.Op >= OpJmp {
		return
	}
	c.now.step(i)
	if i.Dst != NoReg && c.flags[i.Dst] {
		c.g.p("  store volatile i1 true, ptr %%set%d, align 1\n", i.Dst)
	}
	if i.Dst != NoReg && c.valid[i.Dst] {
		c.base(i.Dst, fmt.Sprintf("%s b%d i%d (%s)", c.g.f.Name, b.ID, k, opNames[i.Op]))
	}
}

func (c *llcheck) base(r Reg, at string) {
	v := c.g.get(r)
	c.need(c.g.tmp("icmp ne i64 %s, 0", v), at, "a register used as list or string becomes none", v)
	c.block(v, 16, false, at, "a register used as list or string")
}
