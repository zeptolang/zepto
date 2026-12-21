package native

import (
	_ "embed"
	"encoding/binary"
	"fmt"
	"os"
	"sort"
	"strings"
)

// LL writes the module as LLVM IR text, which clang builds together with the runtime in native/rt: the release
// build without C in between. It says what the machine code of Build does, instruction by instruction (cgen.go is
// the same through C). Nothing here depends on the processor; darwin only picks the names that the linker gives to
// the start and the end of the writable data.
//
// Virtual registers are allocas of the entry block, which LLVM turns into SSA values at once. In a function with
// NoRegs an error can come back (rt_try_enter returns twice): there the accesses of the registers that the catch can
// read after the body changed them are volatile, so that each such value is in its own place in the frame whenever
// something is called (tryVolatile).
func LL(m *Module, darwin bool) string {
	g := &llgen{darwin: darwin, m: m, fns: map[string]*Func{}, obj: map[string]string{}, decl: map[string]string{}, places: newPlaces(m, darwin), hints: map[string]bool{"const": true, "cold": true, "inline": true, "fuse": true}}
	for _, h := range strings.FieldsFunc(os.Getenv("ZEPTO_LL_HINTS"), func(c rune) bool { return c == ',' }) { // to measure them: "tbaa,-const"
		g.hints[strings.TrimPrefix(h, "-")] = h[0] != '-'
	}
	for _, f := range m.Funcs {
		g.fns[f.Name] = f
	}
	g.objects()
	for _, f := range m.Funcs {
		promise := newPromise(f)
		Optimize(f)
		g.function(f, promise)
	}
	g.main(darwin)
	g.places.finish(g)
	body := g.b.String()
	g.b.Reset()
	g.p("; Written by zepto build --release.\n")
	g.data()
	g.b.WriteString(body)
	var names []string
	for s := range g.decl {
		names = append(names, s)
	}
	sort.Strings(names)
	g.p("\n")
	for _, s := range names {
		g.p("%s\n", g.decl[s])
	}
	g.b.WriteString(llTail)
	g.b.WriteString(g.places.b.String())
	return g.b.String()
}

// The hints. On are the two that helped or were free on the ten kernels of release_test/macperf.py; the others, all
// true too, changed nothing there, because Optimize has already moved the header loads, which is what they are about
// (tbaa and range even made one kernel slower each, by the order in which the passes of LLVM 21 then find things):
//
//	const     the data is constant: nothing ever writes to a literal or a description, the pages are read-only.
//	          With LTO, len of a literal becomes a number in functions that LLVM inlines.
//	cold      overflow, badIndex and all that do not return are rare: they end the program or reach a try.
//	fuse      m[k] = m.get(k, d) op x: one lookup, see fuse.
//	inline    the small functions of core.c that check their arguments and then do what an instruction does (fdiv,
//	          idiv, ishl and others, see inlined) are written here; they are called only when the check fails.
//	tbaa      the kinds of memory below do not overlap.
//	range     a length is at least 0 and below 2^60: rt_alloc could not give more.
//	alloc     rt_alloc and list_new return a block that nothing else points to.
//	attrs     what clang found out about a function of the runtime (reads only, returns always).
//	inv       rt_stack_limit never changes. No longer true: every route has a stack and a limit of its own (wait.h),
//	          so leave it off.
//	inbounds  an element is inside its block, because OpBound or the runtime checked the index before.
//	deref     a list or string from a field or a call is a valid pointer to at least 16 bytes: see hdrBases.
//
// The three kinds of memory that a program sees (tbaa). They never overlap, and only calls (which carry no such mark, so
// they may touch everything) write words of the first kind:
//
//	header: the length and the data pointer of a list or string, as OpLoad.Hdr marks them (ngen.hdr)
//	global: the words of bss
//	memory: elements, fields, boxes, cells and the frame
//
// Elements and fields are not told apart: a list literal writes its elements like fields.
const llTail = `
attributes #0 = { nounwind "frame-pointer"="non-leaf" "disable-tail-calls"="true" }
attributes #1 = { nounwind noinline "frame-pointer"="non-leaf" "disable-tail-calls"="true" }
attributes #2 = { returns_twice nounwind }
attributes #3 = { nobuiltin nomerge }
!0 = !{!"branch_weights", i32 1, i32 1048575}
!1 = !{!"zepto"}
!2 = !{!"header", !1, i64 0}
!3 = !{!"global", !1, i64 0}
!4 = !{!"memory", !1, i64 0}
!5 = !{!2, !2, i64 0}
!6 = !{!3, !3, i64 0}
!7 = !{!4, !4, i64 0}
!8 = !{i64 0, i64 1152921504606846976}
!9 = !{}
!10 = !{i64 16}
!11 = !{i64 8}
!12 = !{!"branch_weights", i32 1048575, i32 1}
`

// The functions of the runtime with their LLVM types and the attributes that clang found by itself when it compiled
// them (release_test/sigs.sh): name, result, parameters, attributes, separated by tabs.
//
//go:embed release_test/sigs.txt
var llSigText string

type llSig struct {
	ret, attrs string
	params     []string
}

func llSigs() map[string]llSig {
	out := map[string]llSig{}
	for _, l := range strings.Split(llSigText, "\n") {
		p := strings.Split(l, "\t")
		if len(p) != 4 {
			continue
		}
		s := llSig{ret: p[1], attrs: p[3]}
		if p[2] != "" {
			s.params = strings.Split(p[2], ",")
		}
		out[p[0]] = s
	}
	return out
}

type llgen struct {
	darwin bool
	m      *Module
	b      strings.Builder
	fns    map[string]*Func
	obj    map[string]string // symbol of the data -> its LLVM global
	decl   map[string]string
	hints  map[string]bool // what LLVM is told beyond the meaning of the instructions, see below
	sigs   map[string]llSig
	places llplaces
	// the function being written
	check *llcheck // or nil
	f     *Func
	valid map[Reg]bool
	vol   map[Reg]bool // the registers whose accesses are volatile
	n     int
	ovf   map[string]bool // the blocks that call overflow
	fused map[*Ins]*llfuse
	dead  bool   // the block has its terminator
	cur   string // the label of the block being written
	rare  string // the blocks of failures, after the others
}

func (g *llgen) p(f string, a ...any) { fmt.Fprintf(&g.b, f, a...) }

func (g *llgen) hint(name, text string) string {
	if g.hints[name] {
		return text
	}
	return ""
}

func lltype(c Class) string { return [...]string{"i64", "double"}[c] }

func llfn(name string) string { return `@"z.` + name + `"` }

// tmp writes an instruction with a result and returns the name of the result.
func (g *llgen) tmp(f string, a ...any) string {
	g.n++
	g.p("  %%t%d = %s\n", g.n, fmt.Sprintf(f, a...))
	return fmt.Sprintf("%%t%d", g.n)
}

func (g *llgen) label(l string) {
	g.p("%s:\n", l)
	g.dead, g.cur = false, l
}

// hdrBases are the registers that the translator uses as a list or string in this function. It guarantees that they
// hold a valid pointer wherever they are defined (ngen.hdr). To be asked before Optimize: it replaces copies by their
// source, for which this need not be true (an optional that was found not to be none).
func hdrBases(f *Func) map[Reg]bool {
	valid := map[Reg]bool{}
	for _, b := range f.Blocks {
		for i := range b.Ins {
			if b.Ins[i].Op == OpLoad && b.Ins[i].Hdr {
				valid[b.Ins[i].A] = true
			}
		}
	}
	return valid
}

// objects gives every object of the data an LLVM global of its own; two symbols may name the same object.
func (g *llgen) objects() {
	at := map[int]string{}
	for s, off := range g.m.DataSym {
		if o, ok := at[off]; !ok || s < o {
			at[off] = s
		}
	}
	for s, off := range g.m.DataSym {
		g.obj[s] = `@"` + at[off] + `"`
	}
}

// addr is the address of a symbol as a constant pointer.
func (g *llgen) addr(sym string, imm int64) string {
	var p string
	if sym == "bss" {
		p = "@bss"
	} else if sym == "$tlsimage" { // main puts the blob there, see tls
		p = "null"
	} else if o, ok := g.obj[sym]; ok {
		p = o
	} else if g.fns[sym] != nil {
		p = llfn(sym)
	} else {
		g.declare(sym)
		p = `@"` + sym + `"`
	}
	if imm != 0 {
		return fmt.Sprintf("getelementptr (i8, ptr %s, i64 %d)", p, imm)
	}
	return p
}

// data writes the objects. Nothing ever writes to them, so they are constants: LLVM knows the length of a literal.
func (g *llgen) data() {
	g.p("@bss = internal global [%d x i64] zeroinitializer, align 16\n", g.m.BSS/8+1)
	rel, relOf := map[int]string{}, map[int]DataRel{}
	for _, r := range g.m.DataRel {
		rel[r.Off], relOf[r.Off] = g.addr(r.Sym, r.Add), r
	}
	if g.m.TLS && g.darwin { // struct TlsLink: dlopen and dlsym of libSystem, as the own build has dyld bind them
		for k, f := range []string{"dlopen", "dlsym"} {
			rel[g.m.DataSym["$tls"]+8+8*k] = "@" + f
			g.decl[f] = "declare ptr @" + f + "(...)"
		}
	}
	starts := map[int]string{}
	for s, off := range g.m.DataSym {
		starts[off] = g.obj[s]
	}
	var offs []int
	for off := range starts {
		offs = append(offs, off)
	}
	sort.Ints(offs)
	d := append([]byte(nil), g.m.Data...)
	for len(d)%8 != 0 {
		d = append(d, 0)
	}
	for k, off := range offs {
		end := len(d)
		if k+1 < len(offs) {
			end = offs[k+1]
		}
		// Only a string literal is a constant: the runtime writes into other objects (tables_init fills in the
		// Table of every TableDecl), which the own build keeps in writable pages too.
		kind := "global"
		if g.hints["const"] && literal(g.m, off, end, d, relOf) {
			kind = "constant"
		}
		var ts, vs []string
		var run []string
		flush := func() {
			if len(run) == 1 {
				ts, vs = append(ts, "i64"), append(vs, run[0])
			} else if run != nil {
				t := fmt.Sprintf("[%d x i64]", len(run))
				ts, vs = append(ts, t), append(vs, t+" ["+strings.Join(run, ", ")+"]")
			}
			run = nil
		}
		for i := off; i < end; i += 8 {
			if s, ok := rel[i]; ok {
				flush()
				ts, vs = append(ts, "ptr"), append(vs, "ptr "+s)
			} else {
				run = append(run, fmt.Sprintf("i64 %d", int64(binary.LittleEndian.Uint64(d[i:]))))
			}
		}
		flush()
		g.p("%s = internal %s <{ %s }> <{ %s }>, align 8\n", starts[off], kind, strings.Join(ts, ", "), strings.Join(vs, ", "))
	}
}

// literal reports whether the object [off, end) is a string literal as strData writes it: the length, a pointer to the
// bytes behind it, the bytes, and nothing else.
func literal(m *Module, off, end int, d []byte, relOf map[int]DataRel) bool {
	if end-off < 16 {
		return false
	}
	n := int(binary.LittleEndian.Uint64(d[off:]))
	r, ok := relOf[off+8]
	if !ok || r.Add != 16 || m.DataSym[r.Sym] != off || n < 0 || n > end-off-16 || end-off-16-n >= 8 {
		return false
	}
	for i := off; i < end; i += 8 {
		if _, other := relOf[i]; other && i != off+8 {
			return false
		}
	}
	return true
}

// declare adds the declaration of a function (or a variable) of the runtime.
func (g *llgen) declare(sym string) (llSig, bool) {
	if g.sigs == nil {
		g.sigs = llSigs()
	}
	s, ok := g.sigs[sym]
	if _, done := g.decl[sym]; done {
		return s, ok
	}
	if !ok {
		g.decl[sym] = fmt.Sprintf(`declare i64 @"%s"(...)`, sym)
		return s, false
	}
	ext := func(t string) string {
		if t == "i1" || t == "i8" || t == "i16" {
			return t + " zeroext"
		}
		return t
	}
	var ps []string
	for _, p := range s.params {
		ps = append(ps, ext(p))
	}
	ret := s.ret
	if x := ext(ret); x != ret {
		ret = "zeroext " + ret
	}
	if sym == "rt_alloc" || sym == "list_new" { // a block that nothing else points to
		ret = g.hint("alloc", "noalias nonnull ") + ret
	}
	attrs := s.attrs
	if !g.hints["attrs"] {
		attrs = ""
		if strings.Contains(s.attrs, "noreturn") {
			attrs = "noreturn"
		}
	}
	if !strings.Contains(attrs, "nounwind") {
		attrs = strings.TrimSpace(attrs + " nounwind") // the runtime has no C++ exceptions; rt_unwind is no unwinding for LLVM
	}
	if strings.Contains(attrs, "noreturn") && !strings.Contains(attrs, "cold") {
		attrs += g.hint("cold", " cold")
	}
	if sym == "rt_try_enter" {
		attrs = "returns_twice nounwind"
	}
	g.decl[sym] = fmt.Sprintf(`declare %s @"%s"(%s) %s`, ret, sym, strings.Join(ps, ", "), attrs)
	return s, true
}

func (g *llgen) function(f *Func, promise *llpromise) {
	g.f, g.valid, g.n, g.ovf, g.rare = f, promise.valid, 0, map[string]bool{}, ""
	g.vol = nil
	attrs := "#0"
	if f.NoRegs {
		g.vol, attrs = tryVolatile(f), "#1"
	}
	var ps []string
	for _, p := range f.Params {
		ps = append(ps, fmt.Sprintf("%s %%a%d", lltype(f.Class[p]), p))
	}
	g.p("\ndefine internal %s %s(%s) %s {\n", lltype(result(f)), llfn(f.Name), strings.Join(ps, ", "), attrs+g.scope(f))
	g.label("entry")
	for r, c := range f.Class {
		g.p("  %%v%d = alloca %s, align 8\n", r, lltype(c))
	}
	if f.FrameWords > 0 {
		g.p("  %%frame = alloca [%d x i64], align 16\n", f.FrameWords)
	}
	g.check = nil
	if os.Getenv("ZEPTO_LL_CHECK") == "1" {
		g.check = newCheck(g, f, promise)
		for r := range f.Class {
			if g.check.flags[Reg(r)] {
				g.p("  %%set%d = alloca i1, align 1\n  store volatile i1 false, ptr %%set%d, align 1\n", r, r)
			}
		}
	}
	param := map[Reg]bool{}
	for _, p := range f.Params {
		param[p] = true
		g.p("  store %s%s %%a%d, ptr %%v%d, align 8\n", g.volatile(p), lltype(f.Class[p]), p, p)
	}
	for r, c := range f.Class {
		if !param[Reg(r)] {
			g.p("  store %s%s %s, ptr %%v%d, align 8\n", g.volatile(Reg(r)), lltype(c), [...]string{"0", "0.0"}[c], r)
		}
	}
	calls := false
	for _, b := range f.Blocks {
		for i := range b.Ins {
			calls = calls || b.Ins[i].Op == OpCall || b.Ins[i].Op == OpCallR
		}
	}
	if calls { // core.c, "stack overflow"
		g.decl["rt_stack_limit"] = "@rt_stack_limit = external hidden global i64, align 8"
		g.decl["llvm.frameaddress"] = "declare ptr @llvm.frameaddress.p0(i32 immarg)"
		g.declare("rt_stack_overflow")
		at := g.tmp("ptrtoint ptr %s to i64", g.tmp("call ptr @llvm.frameaddress.p0(i32 0)"))
		// The limit is not the same for the whole run: every route has a stack and a limit of its own (wait.h).
		low := g.tmp("icmp ult i64 %s, %s", at, g.tmp("load i64, ptr @rt_stack_limit, align 8%s", g.hint("inv", ", !invariant.load !9")))
		g.p("  br i1 %s, label %%low, label %%b%d%s\n", low, f.Blocks[0].ID, g.weights())
		g.rare += "low:\n  call void @rt_stack_overflow() #3" + g.at(nil) + "\n  unreachable\n"
	} else {
		g.p("  br label %%b%d\n", f.Blocks[0].ID)
	}
	g.fused = map[*Ins]*llfuse{}
	if g.hints["fuse"] {
		for _, b := range f.Blocks {
			g.fuse(b)
		}
	}
	for n, b := range f.Blocks {
		g.label(fmt.Sprintf("b%d", b.ID))
		check := g.check
		if check != nil && check.in[n] == nil { // not reached
			check = nil
		}
		if check != nil {
			check.now = check.in[n].copy()
			if n == 0 {
				for _, p := range f.Params {
					if promise.valid[p] {
						check.base(p, f.Name+" b0 (parameter)")
					}
				}
			}
		}
		for k := range b.Ins {
			if g.dead {
				break
			}
			if check != nil {
				check.before(&b.Ins[k], b, k)
			}
			g.ins(&b.Ins[k])
			if check != nil {
				check.after(&b.Ins[k], b, k)
			}
		}
		if !g.dead && n+1 < len(f.Blocks) {
			g.p("  br label %%b%d\n", f.Blocks[n+1].ID)
		} else if !g.dead {
			g.p("  ret %s %s\n", lltype(result(f)), [...]string{"0", "0.0"}[result(f)])
		}
	}
	g.b.WriteString(g.rare)
	g.p("}\n")
}

func (g *llgen) weights() string { return g.hint("cold", ", !prof !0") }

func (g *llgen) volatile(r Reg) string {
	if g.vol[r] {
		return "volatile "
	}
	return ""
}

// tryVolatile is the rule of C for setjmp, for the registers of a function with try: rt_try_enter keeps the stack
// pointer and the callee-saved registers as setjmp does, and the frame stays where it is, so a value that the body
// of a try does not change comes back intact when an error returns to the catch. Only a register that is written in
// a block that the body reaches (the try again too, in a loop) and read in a block that the catch reaches has to be in
// its place in the frame at every call: its loads and stores are volatile. If a try is not of the shape that ngen
// writes (the call, then a branch on its result against 0), every register is.
func tryVolatile(f *Func) map[Reg]bool {
	all := map[Reg]bool{}
	for r := range f.Class {
		all[Reg(r)] = true
	}
	succ := successors(f)
	index := map[*Block]int{}
	for k, b := range f.Blocks {
		index[b] = k
	}
	reach := func(from int) []bool {
		seen := make([]bool, len(f.Blocks))
		todo := []int{from}
		seen[from] = true
		for len(todo) > 0 {
			k := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			for _, s := range succ[k] {
				if !seen[s] {
					seen[s] = true
					todo = append(todo, s)
				}
			}
		}
		return seen
	}
	written, read := make([]map[Reg]bool, len(f.Blocks)), make([]map[Reg]bool, len(f.Blocks))
	for k, b := range f.Blocks {
		written[k], read[k] = map[Reg]bool{}, map[Reg]bool{}
		for i := range b.Ins {
			in := &b.Ins[i]
			if in.Dst != NoReg {
				written[k][in.Dst] = true
			}
			for _, r := range append([]Reg{in.A, in.B, in.C}, in.Args...) {
				if r != NoReg {
					read[k][r] = true
				}
			}
		}
	}
	vol := map[Reg]bool{}
	for _, b := range f.Blocks {
		for i := range b.Ins {
			in := &b.Ins[i]
			if in.Op != OpCall || in.Sym != "rt_try_enter" {
				continue
			}
			if i+1 >= len(b.Ins) {
				return all
			}
			br := &b.Ins[i+1]
			if br.Op != OpBr || br.A != in.Dst || in.Dst == NoReg || br.B != NoReg || br.Imm != 0 || (br.Cond != NE && br.Cond != EQ) {
				return all
			}
			catch, body := br.T, br.E // the message of the error is not 0
			if br.Cond == EQ {
				catch, body = body, catch
			}
			w, r := reach(index[body]), reach(index[catch])
			later := map[Reg]bool{} // read where the catch leads
			for k := range f.Blocks {
				if r[k] {
					for x := range read[k] {
						later[x] = true
					}
				}
			}
			for k := range f.Blocks {
				if w[k] {
					for x := range written[k] {
						vol[x] = vol[x] || later[x]
					}
				}
			}
		}
	}
	return vol
}

// successors are the blocks that each block of f can go to, as function writes them: the targets of its first
// terminator, or the next block where it has none.
func successors(f *Func) [][]int {
	index := map[*Block]int{}
	for k, b := range f.Blocks {
		index[b] = k
	}
	succ := make([][]int, len(f.Blocks))
	for k, b := range f.Blocks {
		end := false
		for i := range b.Ins {
			in := &b.Ins[i]
			switch in.Op {
			case OpJmp:
				succ[k] = append(succ[k], index[in.T])
			case OpBr, OpFBr:
				succ[k] = append(succ[k], index[in.T], index[in.E])
			}
			if in.Op >= OpJmp {
				end = true
				break
			}
		}
		if !end && k+1 < len(f.Blocks) {
			succ[k] = append(succ[k], k+1)
		}
	}
	return succ
}

func (g *llgen) get(r Reg) string {
	return g.tmp("load %s%s, ptr %%v%d, align 8", g.volatile(r), lltype(g.f.Class[r]), r)
}

func (g *llgen) put(r Reg, v string) {
	g.p("  store %s%s %s, ptr %%v%d, align 8\n", g.volatile(r), lltype(g.f.Class[r]), v, r)
}

// convert makes a value of LLVM type from into one of type to; every type here has at most 64 bits.
func (g *llgen) convert(v, from, to string) string {
	switch {
	case from == to:
		return v
	case to == "ptr" && from == "i64":
		return g.tmp("inttoptr i64 %s to ptr", v)
	case from == "ptr" && to == "i64":
		return g.tmp("ptrtoint ptr %s to i64", v)
	case from == "double" || to == "double":
		if from == "double" {
			return g.convert(g.tmp("bitcast double %s to i64", v), "i64", to)
		}
		return g.tmp("bitcast i64 %s to double", g.convert(v, from, "i64"))
	case from == "i64":
		return g.tmp("trunc i64 %s to %s", v, to)
	case to == "i64":
		return g.tmp("zext %s %s to i64", from, v)
	}
	panic("llgen: " + from + " to " + to)
}

// fits reports whether a runtime function can be called through its real type with these arguments.
func (g *llgen) fits(s llSig, i *Ins) bool {
	if len(s.params) != len(i.Args) || i.Dst != NoReg && (s.ret == "void" || (s.ret == "double") != (g.f.Class[i.Dst] == F)) {
		return false
	}
	for k, a := range i.Args {
		if (s.params[k] == "double") != (g.f.Class[a] == F) {
			return false
		}
	}
	return true
}

// call writes a call. nobuiltin (#3) says that a function of the runtime is not the one of the C library with the same
// name: fmod is the % of Zepto, and LLVM would compute the fmod of C when it knows the arguments.
// llfuse is a pair of calls that fuse finds: map_getOr, then map_set of the same map and key. The first one becomes a
// map_find, whose result the second one uses.
type llfuse struct {
	get, set     *Ins
	place, found string // the address of the value, and whether there is one
}

// fuse finds in a block m[k] = m.get(k, d) op x: a call of map_getOr, a call of map_set with the same registers for the
// map and the key, and between them nothing that calls, stores or assigns either register. The two calls become one
// lookup: map_find (map.c) gives the address of the value or 0, sets the last entry of the map as map_getOr does, and
// map_set of a key that is there does nothing but write that value, so writing it through the address is the same. No
// call in between: nothing can change the map, or collect, before the value is written.
func (g *llgen) fuse(b *Block) {
	for k := range b.Ins {
		get := &b.Ins[k]
		if get.Op != OpCall || get.Sym != "map_getOr" || len(get.Args) != 3 || get.Dst == NoReg || g.f.Class[get.Dst] != I || g.f.Class[get.Args[2]] != I {
			continue
		}
		m, key := get.Args[0], get.Args[1]
		for j := k + 1; j < len(b.Ins); j++ {
			in := &b.Ins[j]
			if in.Op == OpCall && in.Sym == "map_set" && len(in.Args) == 3 && in.Args[0] == m && in.Args[1] == key && in.Dst == NoReg && g.f.Class[in.Args[2]] == I {
				f := &llfuse{get: get, set: in}
				g.fused[get], g.fused[in] = f, f
				break
			}
			if in.Op == OpCall || in.Op == OpCallR || in.Op == OpStore || in.Op == OpStoreG || in.Op >= OpJmp || in.Dst == m || in.Dst == key {
				break
			}
		}
	}
}

// fusedCall writes one of the two calls of an llfuse.
func (g *llgen) fusedCall(f *llfuse, i *Ins) {
	k := g.n
	if i == f.get {
		g.declare("map_find")
		m, key, d := g.convert(g.get(i.Args[0]), "i64", "ptr"), g.get(i.Args[1]), g.get(i.Args[2])
		f.place = g.tmp("call ptr @map_find(ptr %s, i64 %s) #3%s", m, key, g.at(i))
		f.found = g.tmp("icmp ne ptr %s, null", f.place)
		from := g.cur
		g.p("  br i1 %s, label %%get%d.old, label %%get%d.new\n", f.found, k, k)
		g.label(fmt.Sprintf("get%d.old", k))
		v := g.tmp("load i64, ptr %s, align 8", f.place)
		g.p("  br label %%get%d.new\n", k)
		g.label(fmt.Sprintf("get%d.new", k))
		g.put(i.Dst, g.tmp("phi i64 [ %s, %%get%d.old ], [ %s, %%%s ]", v, k, d, from))
		return
	}
	v := g.get(i.Args[2])
	g.p("  br i1 %s, label %%set%d.old, label %%set%d.new\n", f.found, k, k)
	g.label(fmt.Sprintf("set%d.old", k))
	g.p("  store i64 %s, ptr %s, align 8%s\n", v, f.place, g.hint("tbaa", ", !tbaa !7"))
	g.p("  br label %%set%d.done\n", k)
	g.label(fmt.Sprintf("set%d.new", k))
	g.declare("map_set")
	g.p("  call void @map_set(ptr %s, i64 %s, i64 %s) #3%s\n", g.convert(g.get(i.Args[0]), "i64", "ptr"), g.get(i.Args[1]), v, g.at(i))
	g.p("  br label %%set%d.done\n", k)
	g.label(fmt.Sprintf("set%d.done", k))
}

func (g *llgen) call(i *Ins) {
	if f := g.fused[i]; f != nil {
		g.fusedCall(f, i)
		return
	}
	if i.Sym == "rt_try_enter" {
		g.declare(i.Sym)
		g.put(i.Dst, g.convert(g.tmp("call ptr @rt_try_enter(ptr %s) #2"+g.at(i), g.convert(g.get(i.Args[0]), "i64", "ptr")), "ptr", "i64"))
		return
	}
	var as []string
	ret := "i64"
	if i.Dst != NoReg {
		ret = lltype(g.f.Class[i.Dst])
	}
	arg := func(a Reg, t string) {
		v := g.convert(g.get(a), lltype(g.f.Class[a]), t)
		if t == "i1" || t == "i8" || t == "i16" {
			t += " zeroext"
		}
		as = append(as, t+" "+v)
	}
	fn, attrs := "", ""
	if i.Op == OpCallR {
		fn = g.convert(g.get(i.A), "i64", "ptr")
	} else if f := g.fns[i.Sym]; f != nil {
		fn, ret = llfn(i.Sym), lltype(result(f))
	} else if _, data := g.obj[i.Sym]; data {
		fn = g.addr(i.Sym, 0)
	} else {
		s, known := g.declare(i.Sym)
		fn = `@"` + i.Sym + `"`
		if known && g.fits(s, i) && g.inlined(i, s) {
			return
		}
		if known && g.fits(s, i) {
			for k, a := range i.Args {
				arg(a, s.params[k])
			}
			if s.ret == "void" {
				g.p("  call void %s(%s) #3%s\n", fn, strings.Join(as, ", "), g.at(i))
				return
			}
			if s.ret == "ptr" && i.Dst != NoReg && g.valid[i.Dst] {
				attrs = g.hint("deref", "nonnull dereferenceable(16) ")
			}
			v := g.tmp("call %s%s %s(%s) #3%s", attrs, s.ret, fn, strings.Join(as, ", "), g.at(i))
			if i.Dst != NoReg {
				g.put(i.Dst, g.convert(v, s.ret, lltype(g.f.Class[i.Dst])))
			}
			return
		}
		g.p("  ; %s: not called through its own type\n", i.Sym)
	}
	for _, a := range i.Args {
		arg(a, lltype(g.f.Class[a]))
	}
	v := g.tmp("call %s %s(%s) #3%s", ret, fn, strings.Join(as, ", "), g.at(i))
	if i.Dst != NoReg {
		g.put(i.Dst, g.convert(v, ret, lltype(g.f.Class[i.Dst])))
	}
}

// inlined writes a call of one of the small functions of core.c that check their arguments and otherwise do what one
// instruction does: the check, and the instruction, here; the function itself only where the check says that it would
// do something else (fail, or compute a case of its own), so that it does that with its own message and lines. A call
// would keep values out of registers and loads in loops (nbody calls fdiv and fsqrt twenty million times).
// It must say exactly what the function does in the cases that it leaves out; release_test/inline.zepto tries them.
func (g *llgen) inlined(i *Ins, s llSig) bool {
	if !g.hints["inline"] || i.Dst == NoReg || len(i.Args) == 0 {
		return false
	}
	var x, y string
	x = g.get(i.Args[0])
	if len(i.Args) > 1 {
		y = g.get(i.Args[1])
	}
	var bad string
	var fast func() string
	switch {
	case i.Sym == "fdiv" && len(i.Args) == 2: // b == 0 fails, else a / b
		bad = g.tmp("fcmp oeq double %s, 0.0", y)
		fast = func() string { return g.tmp("fdiv double %s, %s", x, y) }
	case i.Sym == "fsqrt" && len(i.Args) == 1: // a < 0 fails; NaN and -0 are their own roots
		bad = g.tmp("fcmp olt double %s, 0.0", x)
		fast = func() string {
			g.decl["@llvm.sqrt.f64"] = "declare double @llvm.sqrt.f64(double)"
			return g.tmp("call double @llvm.sqrt.f64(double %s)", x)
		}
	case i.Sym == "floatToInt" && len(i.Args) == 1: // outside of [-2^63, 2^63), or NaN, fails
		in := g.tmp("and i1 %s, %s", g.tmp("fcmp oge double %s, 0xC3E0000000000000", x), g.tmp("fcmp olt double %s, 0x43E0000000000000", x))
		bad = g.tmp("xor i1 %s, true", in)
		fast = func() string { return g.tmp("fptosi double %s to i64", x) }
	case (i.Sym == "idiv" || i.Sym == "imod") && len(i.Args) == 2: // Python's // and %; by 0 and -1 in core.c
		bad = g.tmp("or i1 %s, %s", g.tmp("icmp eq i64 %s, 0", y), g.tmp("icmp eq i64 %s, -1", y))
		fast = func() string {
			r := g.tmp("srem i64 %s, %s", x, y)
			if i.Sym == "imod" { // m != 0 && (m < 0) != (b < 0): m + b
				adj := g.tmp("and i1 %s, %s", g.tmp("icmp ne i64 %s, 0", r), g.tmp("xor i1 %s, %s", g.tmp("icmp slt i64 %s, 0", r), g.tmp("icmp slt i64 %s, 0", y)))
				return g.tmp("select i1 %s, i64 %s, i64 %s", adj, g.tmp("add i64 %s, %s", r, y), r)
			}
			q := g.tmp("sdiv i64 %s, %s", x, y) // a % b != 0 && (a < 0) != (b < 0): q - 1
			adj := g.tmp("and i1 %s, %s", g.tmp("icmp ne i64 %s, 0", r), g.tmp("xor i1 %s, %s", g.tmp("icmp slt i64 %s, 0", x), g.tmp("icmp slt i64 %s, 0", y)))
			return g.tmp("sub i64 %s, %s", q, g.tmp("zext i1 %s to i64", adj))
		}
	case i.Sym == "ishl" && len(i.Args) == 2: // a count below 0 or over 63 or bits that fall out: core.c
		n := g.tmp("and i64 %s, 63", y) // no poison for the comparison when the count is out of range
		v := g.tmp("shl i64 %s, %s", x, n)
		bad = g.tmp("or i1 %s, %s", g.tmp("icmp ugt i64 %s, 63", y), g.tmp("icmp ne i64 %s, %s", g.tmp("ashr i64 %s, %s", v, n), x))
		fast = func() string { return v }
	case i.Sym == "ishr" && len(i.Args) == 2: // a count below 0 or over 63: core.c
		bad = g.tmp("icmp ugt i64 %s, 63", y)
		fast = func() string { return g.tmp("ashr i64 %s, %s", x, g.tmp("and i64 %s, 63", y)) }
	case i.Sym == "listAtCheck" && len(i.Args) == 2: // i < 0 || i >= n fails
		bad = g.tmp("or i1 %s, %s", g.tmp("icmp slt i64 %s, 0", x), g.tmp("icmp sge i64 %s, %s", x, y))
		fast = func() string { return x }
	default:
		return false
	}
	k := g.n
	g.p("  br i1 %s, label %%slow%d, label %%fast%d%s\n", bad, k, k, g.weights())
	g.label(fmt.Sprintf("fast%d", k))
	g.put(i.Dst, fast())
	g.p("  br label %%join%d\n", k)
	var as []string
	for n, a := range []string{x, y}[:len(i.Args)] {
		as = append(as, s.params[n]+" "+a)
	}
	t := lltype(g.f.Class[i.Dst])
	g.rare += fmt.Sprintf("slow%d:\n  %%slow%d.r = call %s @\"%s\"(%s) #3%s\n  store %s%s %%slow%d.r, ptr %%v%d, align 8\n  br label %%join%d\n",
		k, k, t, i.Sym, strings.Join(as, ", "), g.at(i), g.volatile(i.Dst), t, k, i.Dst, k)
	g.label(fmt.Sprintf("join%d", k))
	return true
}

var llbin = map[Op]string{OpAdd: "add", OpSub: "sub", OpMul: "mul", OpAnd: "and", OpOr: "or", OpXor: "xor", OpShl: "shl", OpShr: "lshr", OpSar: "ashr",
	OpFAdd: "fadd", OpFSub: "fsub", OpFMul: "fmul", OpFDiv: "fdiv"}

// minimum and maximum are those of IEEE 754-2019, as the instructions of ARM64: NaN wins, and -0 is less than 0.
var llfun = map[Op]string{OpFMin: "minimum", OpFMax: "maximum", OpFAbs: "fabs", OpFSqrt: "sqrt", OpFFloor: "floor", OpFCeil: "ceil"}

var llcond = [...]string{"eq", "ne", "slt", "sle", "sgt", "sge", "ult", "uge"}
var llfcond = [...]string{"oeq", "une", "olt", "ole", "ogt", "oge"}

func (g *llgen) ins(i *Ins) {
	b := func() string { // B, or Imm in its place
		if i.B != NoReg {
			return g.get(i.B)
		}
		return fmt.Sprint(i.Imm)
	}
	cond := func() string {
		if i.Op == OpFSet || i.Op == OpFBr {
			x := g.get(i.A)
			return g.tmp("fcmp %s double %s, %s", llfcond[i.Cond], x, g.get(i.B))
		}
		x := g.get(i.A)
		return g.tmp("icmp %s i64 %s, %s", llcond[i.Cond], x, b())
	}
	intrinsic := func(name, t string, n int) string {
		full := "@llvm." + name
		g.decl[full] = fmt.Sprintf("declare %s %s(%s)", t, full, strings.TrimSuffix(strings.Repeat("double, ", n), ", "))
		return full
	}
	checked := func(name, x, y string) {
		full := "@llvm." + name + ".with.overflow.i64"
		g.decl[full] = "declare { i64, i1 } " + full + "(i64, i64)"
		r := g.tmp("call { i64, i1 } %s(i64 %s, i64 %s)", full, x, y)
		v := g.tmp("extractvalue { i64, i1 } %s, 0", r)
		o := g.tmp("extractvalue { i64, i1 } %s, 1", r)
		to := fmt.Sprintf("ovf.%d.%d", i.File, i.Line) // one block for every place, so that the error names it
		if !g.ovf[to] {
			g.ovf[to] = true
			g.declare("overflow")
			g.rare += to + ":\n  call void @overflow() #3" + g.at(i) + "\n  unreachable\n"
		}
		g.p("  br i1 %s, label %%%s, label %%ok%d%s\n", o, to, g.n, g.weights())
		g.label(fmt.Sprintf("ok%d", g.n))
		g.put(i.Dst, v)
	}
	mem := func() string { // the address of a load or store: always inside the block that A points into
		p := g.tmp("inttoptr i64 %s to ptr", g.get(i.A))
		in := g.hint("inbounds", "inbounds ")
		if i.B != NoReg {
			t := "i64"
			if i.Size == 1 {
				t = "i8"
			}
			return g.tmp("getelementptr %s%s, ptr %s, i64 %s", in, t, p, g.get(i.B))
		} else if i.Imm != 0 {
			return g.tmp("getelementptr %si8, ptr %s, i64 %d", in, p, i.Imm)
		}
		return p
	}
	memory := g.hint("tbaa", ", !tbaa !7")
	switch i.Op {
	case OpNop:
	case OpConst:
		g.put(i.Dst, fmt.Sprint(i.Imm))
	case OpFConst:
		g.put(i.Dst, fmt.Sprintf("0x%016X", uint64(i.Imm)))
	case OpAddr:
		g.put(i.Dst, g.tmp("ptrtoint ptr %s to i64", g.addr(i.Sym, i.Imm)))
	case OpMov:
		g.put(i.Dst, g.get(i.A))
	case OpAdd, OpSub, OpMul, OpAnd, OpOr, OpXor:
		x := g.get(i.A)
		g.put(i.Dst, g.tmp("%s i64 %s, %s", llbin[i.Op], x, b()))
	case OpShl, OpShr, OpSar: // the processor uses the low six bits of the count
		x, n := g.get(i.A), fmt.Sprint(i.Imm&63)
		if i.B != NoReg {
			n = g.tmp("and i64 %s, 63", g.get(i.B))
		}
		g.put(i.Dst, g.tmp("%s i64 %s, %s", llbin[i.Op], x, n))
	case OpSDiv: // 0 for a division by 0, and the smallest integer divided by -1 is itself
		x := g.get(i.A)
		if i.B == NoReg && i.Imm != 0 && i.Imm != -1 {
			g.put(i.Dst, g.tmp("sdiv i64 %s, %d", x, i.Imm))
			return
		}
		y := b()
		zero, minus := g.tmp("icmp eq i64 %s, 0", y), g.tmp("icmp eq i64 %s, -1", y)
		bad := g.tmp("or i1 %s, %s", zero, minus)
		q := g.tmp("sdiv i64 %s, %s", x, g.tmp("select i1 %s, i64 1, i64 %s", bad, y))
		q = g.tmp("select i1 %s, i64 %s, i64 %s", minus, g.tmp("sub i64 0, %s", x), q)
		g.put(i.Dst, g.tmp("select i1 %s, i64 0, i64 %s", zero, q))
	case OpAddV, OpSubV, OpMulV:
		x := g.get(i.A)
		checked(map[Op]string{OpAddV: "sadd", OpSubV: "ssub", OpMulV: "smul"}[i.Op], x, b())
	case OpNegV:
		checked("ssub", "0", g.get(i.A))
	case OpNeg:
		g.put(i.Dst, g.tmp("sub i64 0, %s", g.get(i.A)))
	case OpNot:
		g.put(i.Dst, g.tmp("xor i64 %s, -1", g.get(i.A)))
	case OpMin, OpMax:
		x, y := g.get(i.A), b()
		c := g.tmp("icmp %s i64 %s, %s", map[Op]string{OpMin: "slt", OpMax: "sgt"}[i.Op], x, y)
		g.put(i.Dst, g.tmp("select i1 %s, i64 %s, i64 %s", c, x, y))
	case OpSet, OpFSet:
		g.put(i.Dst, g.tmp("zext i1 %s to i64", cond()))
	case OpFAdd, OpFSub, OpFMul, OpFDiv:
		x := g.get(i.A)
		g.put(i.Dst, g.tmp("%s double %s, %s", llbin[i.Op], x, g.get(i.B)))
	case OpFMin, OpFMax:
		x := g.get(i.A)
		g.put(i.Dst, g.tmp("call double %s(double %s, double %s)", intrinsic(llfun[i.Op]+".f64", "double", 2), x, g.get(i.B)))
	case OpFAbs, OpFSqrt, OpFFloor, OpFCeil:
		g.put(i.Dst, g.tmp("call double %s(double %s)", intrinsic(llfun[i.Op]+".f64", "double", 1), g.get(i.A)))
	case OpFNeg:
		g.put(i.Dst, g.tmp("fneg double %s", g.get(i.A)))
	case OpFMAdd, OpFMSub, OpFNMSub, OpFNMAdd:
		x, y, z := g.get(i.A), g.get(i.B), g.get(i.C)
		if i.Op == OpFMSub || i.Op == OpFNMAdd {
			x = g.tmp("fneg double %s", x)
		}
		if i.Op == OpFNMSub || i.Op == OpFNMAdd {
			z = g.tmp("fneg double %s", z)
		}
		g.put(i.Dst, g.tmp("call double %s(double %s, double %s, double %s)", intrinsic("fma.f64", "double", 3), x, y, z))
	case OpIToF:
		g.put(i.Dst, g.tmp("sitofp i64 %s to double", g.get(i.A)))
	case OpFToI: // saturating, as the instruction of ARM64: never undefined, whoever checks the range
		g.put(i.Dst, g.tmp("call i64 %s(double %s)", intrinsic("fptosi.sat.i64.f64", "i64", 1), g.get(i.A)))
	case OpFBits:
		g.put(i.Dst, g.tmp("bitcast double %s to i64", g.get(i.A)))
	case OpBitsF:
		g.put(i.Dst, g.tmp("bitcast i64 %s to double", g.get(i.A)))
	case OpLoad:
		p, c := mem(), g.f.Class[i.Dst]
		switch {
		case i.Size == 1:
			g.put(i.Dst, g.tmp("zext i8 %s to i64", g.tmp("load i8, ptr %s, align 1%s", p, memory)))
		case i.Hdr && i.Imm == 0: // a length is never negative and far below 2^60
			g.put(i.Dst, g.tmp("load i64, ptr %s, align 8%s%s", p, g.hint("tbaa", ", !tbaa !5"), g.hint("range", ", !range !8")))
		case i.Hdr: // the data pointer
			g.put(i.Dst, g.convert(g.tmp("load ptr, ptr %s, align 8%s", p, g.hint("tbaa", ", !tbaa !5")), "ptr", "i64"))
		case c == I && g.valid[i.Dst]: // a list or string out of a list or an object
			g.put(i.Dst, g.convert(g.tmp("load ptr, ptr %s, align 8%s%s", p, memory, g.hint("deref", ", !nonnull !9, !dereferenceable !10, !align !11")), "ptr", "i64"))
		default:
			g.put(i.Dst, g.tmp("load %s, ptr %s, align 8%s", lltype(c), p, memory))
		}
	case OpStore:
		p, c := mem(), lltype(g.f.Class[i.C])
		v := g.get(i.C)
		if i.Size == 1 {
			g.p("  store i8 %s, ptr %s, align 1%s\n", g.tmp("trunc i64 %s to i8", v), p, memory)
		} else {
			g.p("  store %s %s, ptr %s, align 8%s\n", c, v, p, memory)
		}
	case OpLoadG:
		g.put(i.Dst, g.tmp("load %s, ptr %s, align 8%s", lltype(g.f.Class[i.Dst]), g.addr(i.Sym, i.Imm), g.global(i)))
	case OpStoreG:
		g.p("  store %s %s, ptr %s, align 8%s\n", lltype(g.f.Class[i.A]), g.get(i.A), g.addr(i.Sym, i.Imm), g.global(i))
	case OpBound:
		x, y := g.get(i.A), b()
		c := g.tmp("icmp ult i64 %s, %s", x, y)
		n := g.n
		g.p("  br i1 %s, label %%in%d, label %%out%d%s\n", c, n, n, g.hint("cold", ", !prof !12"))
		g.declare("badIndex")
		g.rare += fmt.Sprintf("out%d:\n  call void @badIndex(i64 %s, i64 %s) #3%s\n  unreachable\n", n, x, y, g.at(i))
		g.label(fmt.Sprintf("in%d", n))
	case OpCall, OpCallR:
		g.call(i)
	case OpFrame:
		g.put(i.Dst, g.tmp("ptrtoint ptr %s to i64", g.tmp("getelementptr i64, ptr %%frame, i64 %d", i.Imm)))
	case OpJmp:
		g.p("  br label %%b%d\n", i.T.ID)
	case OpBr, OpFBr:
		g.p("  br i1 %s, label %%b%d, label %%b%d\n", cond(), i.T.ID, i.E.ID)
	case OpRet:
		t := result(g.f)
		if i.A == NoReg {
			g.p("  ret %s %s\n", lltype(t), [...]string{"0", "0.0"}[t])
		} else {
			g.p("  ret %s %s\n", lltype(t), g.get(i.A))
		}
	case OpDead:
		g.p("  unreachable\n")
	default:
		panic("llgen: " + opNames[i.Op])
	}
	g.dead = i.Op >= OpJmp
}

// global marks an access to bss; other symbols (there are none today) get no mark.
func (g *llgen) global(i *Ins) string {
	if i.Sym != "bss" {
		return ""
	}
	return g.hint("tbaa", ", !tbaa !6")
}

// main fills in the ProgInfo of core.c. The collector gets the whole writable data of the executable, which holds the
// globals of the program and the static variables of the runtime: the linker defines the names of its ends.
func (g *llgen) main(darwin bool) {
	from, to, os := `@"\01segment$start$__DATA"`, `@"\01segment$end$__DATA"`, 1
	if !darwin {
		from, to, os = "@__data_start", "@_end", 0
	}
	for _, s := range []string{from, to} {
		g.decl[s] = s + " = external global i8"
	}
	g.decl["rt_start"] = "declare void @rt_start(i64, ptr, ptr, ptr) noreturn nounwind"
	g.p(`
define i32 @main(i32 %%argc, ptr %%argv, ptr %%envp) #0 {
  %%info = alloca { ptr, ptr, ptr, ptr, ptr, ptr, i64, ptr, ptr }, align 8
  %%n = sext i32 %%argc to i64
`)
	fields := []string{"ptr " + llfn(g.m.Main), "ptr " + llfn(g.m.Init), "ptr @bss", fmt.Sprintf("ptr getelementptr (i8, ptr @bss, i64 %d)", g.m.BSS),
		"ptr " + from, "ptr " + to, fmt.Sprintf("i64 %d", os), "ptr null", "ptr null"}
	if g.places.on { // the table that lltable.go adds after linking
		text, lines := `@"\01segment$start$__TEXT"`, `@"\01section$start$__ZLINES$__lines"`
		if !darwin { // the linker defines the first, ll.sh the second
			text, lines = "@__ehdr_start", "@zepto_lines"
		}
		for _, s := range []string{text, lines} {
			g.decl[s] = s + " = external global i8"
		}
		fields[7], fields[8] = "ptr "+text, "ptr "+lines
	}
	for k, v := range fields {
		g.p("  %%p%d = getelementptr inbounds i8, ptr %%info, i64 %d\n  store %s, ptr %%p%d, align 8\n", k, 8*k, v, k)
	}
	if g.m.TLS {
		g.tls()
	}
	g.p("  call void @rt_start(i64 %%n, ptr %%argv, ptr %%envp, ptr %%info)\n  unreachable\n}\n")
}

// tls puts the TLS blob of fetch into memory, as the own linker does when it maps the file (release_test/tlsmap.c),
// and its address into the TlsLink "$tls", before rt_start. The blob is code for ARM64: ll.sh builds such a program
// for x86-64 not at all.
func (g *llgen) tls() {
	t, err := loadTLS()
	if err != nil {
		panic("llgen: " + err.Error())
	}
	bytes := func(name string, b []byte) {
		var s strings.Builder
		for _, c := range b {
			if c >= 0x20 && c < 0x7f && c != '"' && c != '\\' {
				s.WriteByte(c)
			} else {
				fmt.Fprintf(&s, "\\%02X", c)
			}
		}
		g.decl[name] = fmt.Sprintf("@%s = internal constant [%d x i8] c\"%s\", align 16", name, len(b), s.String())
	}
	bytes("ztls.text", t.text)
	bytes("ztls.data", t.data)
	linux := 1
	if g.darwin {
		linux = 0
	}
	g.decl["zrel_tls_map"] = "declare ptr @zrel_tls_map(ptr, i64, ptr, i64, i64, i64, i64) nounwind"
	g.p("  %%tls = call ptr @zrel_tls_map(ptr @ztls.text, i64 %d, ptr @ztls.data, i64 %d, i64 %d, i64 %d, i64 %d)\n", len(t.text), t.dataAt, len(t.data), t.memEnd, linux)
	g.p("  store ptr %%tls, ptr %s, align 8\n", g.obj["$tls"])
}
