package native

import "fmt"

// Code generation for ARM64 (AArch64), the same for Linux and macOS.
//
// Registers: x0-x7 and d0-d7 carry the first 8 arguments of each kind (the others go on the stack,
// see stackArgs) and results, and x1-x7 and d1-d7 also hold values that
// no call touches; x8, x9, x16, x17 and d29-d31 are scratch for single instructions; x10-x15 and
// d16-d28 hold values that no call interrupts; x19-x28 and d8-d15 hold values that live across
// calls. x18 is never touched (macOS reserves it).

var arm64Pools = regPools{
	saved:   [2][]int{{28, 27, 26, 25, 24, 23, 22, 21, 20, 19}, {15, 14, 13, 12, 11, 10, 9, 8}},
	scratch: [2][]int{{15, 14, 13, 12, 11, 10}, {28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16}},
	args:    [2][]int{{7, 6, 5, 4, 3, 2, 1}, {7, 6, 5, 4, 3, 2, 1}},
}

const (
	sp  = 31
	xzr = 31
)

// Rel is a place in the code that needs the address of a symbol.
type Rel struct {
	At   int // word index in the function
	Kind int
	Sym  string
	Add  int64
}

const (
	RelCall  = iota // bl: 26-bit word offset
	RelPage         // adrp
	RelLo12         // add: low 12 bits
	RelLo12S        // ldr/str of 8 bytes: low 12 bits divided by 8
)

type boundStub struct {
	at   int // the b.hs to patch
	a, b int // registers with the index and the length; b < 0 means the constant imm
	imm  int64
	pos  [2]int32 // line, file
}

// LineAt is the place in the program of a call: At is the word after it (the return address) in
// the function's code.
type LineAt struct {
	At         int
	Line, File int32
}

type a64 struct {
	f       *Func
	w       []uint32
	home    []int32
	nslots  int
	out     int // words at the bottom of the frame for the arguments of calls that go on the stack
	frame   int
	saved   []int // callee-saved registers to keep: 0..31 ints, 32..63 floats
	blockAt []int
	jumps   []jump
	rels    []Rel
	ovf     []ovfAt
	bounds  []boundStub
	lines   []LineAt
}

type ovfAt struct {
	at  int
	pos [2]int32
}

// where records the place of the call just written.
func (c *a64) where(pos [2]int32) {
	if pos[0] > 0 {
		c.lines = append(c.lines, LineAt{len(c.w), pos[0], pos[1]})
	}
}

type jump struct {
	at int
	to *Block
}

func (c *a64) emit(w uint32) { c.w = append(c.w, w) }

var a64cond = [...]uint32{EQ: 0, NE: 1, LT: 11, LE: 13, GT: 12, GE: 10, ULT: 3, UGE: 2}

// For floats the conditions must be false when an operand is NaN (except !=).
var a64fcond = [...]uint32{EQ: 0, NE: 1, LT: 4, LE: 9, GT: 12, GE: 10}

func (c *a64) movImm(rd int, v int64) {
	u := uint64(v)
	if v < 0 && v >= -65536 {
		c.emit(0x92800000 | uint32(^u&0xffff)<<5 | uint32(rd)) // movn
		return
	}
	first := true
	for hw := 0; hw < 4; hw++ {
		part := uint32(u >> (16 * hw) & 0xffff)
		if part == 0 && !(hw == 3 && first) {
			continue
		}
		if first {
			c.emit(0xD2800000 | uint32(hw)<<21 | part<<5 | uint32(rd)) // movz
			first = false
		} else {
			c.emit(0xF2800000 | uint32(hw)<<21 | part<<5 | uint32(rd)) // movk
		}
	}
}

func (c *a64) mov(rd, rm int) {
	if rd != rm {
		c.emit(0xAA0003E0 | uint32(rm)<<16 | uint32(rd))
	}
}

func (c *a64) fmov(rd, rn int) {
	if rd != rn {
		c.emit(0x1E604000 | uint32(rn)<<5 | uint32(rd))
	}
}

// addImm is rd = rn + v for any v (rn and rd may be sp); it may use x9.
func (c *a64) addImm(rd, rn int, v int64) {
	op := uint32(0x91000000)
	if v < 0 {
		op, v = 0xD1000000, -v
	}
	switch {
	case v < 4096:
		c.emit(op | uint32(v)<<10 | uint32(rn)<<5 | uint32(rd))
	case v < 1<<24:
		c.emit(op | 1<<22 | uint32(v>>12)<<10 | uint32(rn)<<5 | uint32(rd))
		if v&0xfff != 0 {
			c.emit(op | uint32(v&0xfff)<<10 | uint32(rd)<<5 | uint32(rd))
		}
	default:
		panic("native: frame too large")
	}
}

// mem loads or stores 8 bytes (or one byte) at base + off. op is the opcode of the scaled unsigned form.
func (c *a64) mem(op uint32, rt, base int, off int64, size int64) {
	if off >= 0 && off%size == 0 && off/size < 4096 {
		c.emit(op | uint32(off/size)<<10 | uint32(base)<<5 | uint32(rt))
		return
	}
	c.addImm(9, base, off)
	c.emit(op | 9<<5 | uint32(rt))
}

const (
	ldrX  = 0xF9400000
	strX  = 0xF9000000
	ldrD  = 0xFD400000
	strD  = 0xFD000000
	ldrB  = 0x39400000
	strB  = 0x39000000
	ldrXr = 0xF8606800 // [base, index]; | 0x1000 scales the index by 8
	strXr = 0xF8206800
	ldrDr = 0xFC606800
	strDr = 0xFC206800
	ldrBr = 0x38606800
	strBr = 0x38206800
)

func (c *a64) slot(h int32) int64 { return int64(c.out+int(^h)) * 8 }

// ru returns the machine register that holds r, loading it into the scratch register s if r lives in the frame.
func (c *a64) ru(r Reg, s int) int {
	h := c.home[r]
	if h >= 0 {
		return int(h)
	}
	if c.f.Class[r] == F {
		c.mem(ldrD, s, sp, c.slot(h), 8)
	} else {
		c.mem(ldrX, s, sp, c.slot(h), 8)
	}
	return s
}

// rd returns the register to compute r into; wd must follow.
func (c *a64) rd(r Reg, s int) int {
	if h := c.home[r]; h >= 0 {
		return int(h)
	}
	return s
}

func (c *a64) wd(r Reg, reg int) {
	h := c.home[r]
	if h >= 0 {
		return
	}
	if c.f.Class[r] == F {
		c.mem(strD, reg, sp, c.slot(h), 8)
	} else {
		c.mem(strX, reg, sp, c.slot(h), 8)
	}
}

func (c *a64) rel(kind int, sym string, add int64) {
	c.rels = append(c.rels, Rel{len(c.w), kind, sym, add})
}

func (c *a64) call(sym string) {
	c.rel(RelCall, sym, 0)
	c.emit(0x94000000)
}

// cmp compares register a with register b or, if b < 0, with imm.
func (c *a64) cmp(a, b int, imm int64) {
	switch {
	case b >= 0:
		c.emit(0xEB00001F | uint32(b)<<16 | uint32(a)<<5)
	case imm >= 0 && imm < 4096:
		c.emit(0xF100001F | uint32(imm)<<10 | uint32(a)<<5)
	case imm < 0 && imm > -4096:
		c.emit(0xB100001F | uint32(-imm)<<10 | uint32(a)<<5) // cmn
	default:
		c.movImm(9, imm)
		c.emit(0xEB00001F | 9<<16 | uint32(a)<<5)
	}
}

func (c *a64) jumpTo(op uint32, to *Block) {
	c.jumps = append(c.jumps, jump{len(c.w), to})
	c.emit(op)
}

// branch ends a block: go to t if the flags say cond (an ARM condition code), else to e.
func (c *a64) branch(cond uint32, t, e *Block, next *Block) {
	if t == next {
		c.jumpTo(0x54000000|cond^1, e)
		return
	}
	c.jumpTo(0x54000000|cond, t)
	if e != next {
		c.jumpTo(0x14000000, e)
	}
}

func compileARM64(f *Func) ([]uint32, []Rel, []LineAt) {
	c := &a64{f: f}
	var used [2]map[int]bool
	c.home, c.nslots, used = allocate(f, arm64Pools)
	for _, r := range arm64Pools.saved[I] {
		if used[I][r] {
			c.saved = append(c.saved, r)
		}
	}
	for _, r := range arm64Pools.saved[F] {
		if used[F][r] {
			c.saved = append(c.saved, 32+r)
		}
	}
	calls := false
	for _, b := range f.Blocks {
		for i := range b.Ins {
			if ins := &b.Ins[i]; ins.Op == OpCall || ins.Op == OpCallR {
				calls = true
				if n := len(stackArgs(f, ins.Args)); n > c.out {
					c.out = n
				}
			}
		}
	}
	c.frame = (c.out + c.nslots + f.FrameWords + len(c.saved) + 1) &^ 1 * 8
	saveAt := int64(c.out+c.nslots+f.FrameWords) * 8
	// Prologue.
	c.emit(0xA9BF7BFD) // stp x29, x30, [sp, #-16]!
	c.emit(0x910003FD) // mov x29, sp
	// A function that calls something checks the stack (core.c, "stack overflow"): below
	// rt_stack_limit it calls rt_stack_overflow, which does not come back.
	overflowAt := -1
	if calls || c.frame >= 4096 {
		c.rel(RelPage, "rt_stack_limit", 0)
		c.emit(0x90000000 | 16) // adrp x16
		c.rel(RelLo12S, "rt_stack_limit", 0)
		c.emit(ldrX | 16<<5 | 16) // ldr x16, [x16]
		c.emit(0xEB3063FF)        // cmp sp, x16
		overflowAt = len(c.w)
		c.emit(0x54000003) // b.lo
	}
	if c.frame > 0 {
		c.addImm(sp, sp, -int64(c.frame))
	}
	for i, r := range c.saved {
		if r < 32 {
			c.mem(strX, r, sp, saveAt+int64(i)*8, 8)
		} else {
			c.mem(strD, r-32, sp, saveAt+int64(i)*8, 8)
		}
	}
	// Parameters: the first 8 of each class come in x0-x7 and d0-d7, the others on the stack of the
	// caller, 8 bytes each in the order of the parameters, from the caller's sp (here x29 + 16) up.
	// The homes of parameters are never argument registers (see allocate), so no move overwrites another.
	onStack := map[int]int{}
	for k, at := range stackArgs(f, f.Params) {
		onStack[at] = k
	}
	ni, nf := 0, 0
	for at, p := range f.Params {
		h := c.home[p]
		if k, ok := onStack[at]; ok {
			off := 16 + int64(k)*8
			switch {
			case f.Class[p] == F && h >= 0:
				c.mem(ldrD, int(h), 29, off, 8)
			case f.Class[p] == F:
				c.mem(ldrD, 29, 29, off, 8) // d29: a scratch register
				c.wd(p, 29)
			case h >= 0:
				c.mem(ldrX, int(h), 29, off, 8)
			default:
				c.mem(ldrX, 8, 29, off, 8)
				c.wd(p, 8)
			}
			continue
		}
		if f.Class[p] == F {
			if h >= 0 {
				c.fmov(int(h), nf)
			} else {
				c.wd(p, nf)
			}
			nf++
		} else {
			if h >= 0 {
				c.mov(int(h), ni)
			} else {
				c.wd(p, ni)
			}
			ni++
		}
	}
	c.blockAt = make([]int, len(f.Blocks))
	for bi, b := range f.Blocks {
		c.blockAt[b.ID] = len(c.w)
		var next *Block
		if bi+1 < len(f.Blocks) {
			next = f.Blocks[bi+1]
		}
		for i := range b.Ins {
			c.ins(&b.Ins[i], next, saveAt)
		}
		if !b.Done() {
			panic(fmt.Sprintf("native: block b%d of %s has no end", b.ID, f.Name))
		}
	}
	// Out-of-line failures.
	if overflowAt >= 0 {
		c.w[overflowAt] |= uint32(len(c.w)-overflowAt) & 0x7ffff << 5
		c.call("rt_stack_overflow")
	}
	stubs := map[[2]int32]int{} // one call of overflow for every place, so that the error names it
	for _, o := range c.ovf {
		at, ok := stubs[o.pos]
		if !ok {
			at = len(c.w)
			stubs[o.pos] = at
			c.call("overflow")
			c.where(o.pos)
		}
		c.w[o.at] |= uint32(at-o.at) & 0x7ffff << 5
	}
	for _, s := range c.bounds {
		at := len(c.w)
		c.w[s.at] |= uint32(at-s.at) & 0x7ffff << 5
		c.mov(0, s.a) // first: the index may live in x1
		if s.b >= 0 {
			c.mov(1, s.b)
		} else {
			c.movImm(1, s.imm)
		}
		c.call("badIndex")
		c.where(s.pos)
	}
	for _, j := range c.jumps {
		if j.to.ID < 0 {
			panic("native: jump to a block that is not in " + f.Name)
		}
		d := c.blockAt[j.to.ID] - j.at
		switch c.w[j.at] >> 24 {
		case 0x14, 0x15, 0x16, 0x17: // b
			c.w[j.at] |= uint32(d) & 0x3ffffff
		default: // b.cond, cbz, cbnz
			if d >= 1<<18 || d < -(1<<18) {
				panic("native: function too large for a conditional branch")
			}
			c.w[j.at] |= uint32(d) & 0x7ffff << 5
		}
	}
	return c.w, c.rels, c.lines
}

// stackArgs gives the places in args (or parameters) of the values that go on the stack: those after
// the eighth integer or the eighth float, as AAPCS64 passes them (every value here is 8 bytes).
func stackArgs(f *Func, args []Reg) []int {
	var at []int
	ni, nf := 0, 0
	for k, r := range args {
		if f.Class[r] == F {
			if nf++; nf > 8 {
				at = append(at, k)
			}
		} else if ni++; ni > 8 {
			at = append(at, k)
		}
	}
	return at
}

func (c *a64) epilogue(saveAt int64) {
	for i, r := range c.saved {
		if r < 32 {
			c.mem(ldrX, r, sp, saveAt+int64(i)*8, 8)
		} else {
			c.mem(ldrD, r-32, sp, saveAt+int64(i)*8, 8)
		}
	}
	if c.frame > 0 {
		c.addImm(sp, sp, int64(c.frame))
	}
	c.emit(0xA8C17BFD) // ldp x29, x30, [sp], #16
	c.emit(0xD65F03C0) // ret
}

var a64bin = map[Op]uint32{OpAdd: 0x8B000000, OpSub: 0xCB000000, OpAnd: 0x8A000000, OpOr: 0xAA000000, OpXor: 0xCA000000,
	OpMul: 0x9B007C00, OpSDiv: 0x9AC00C00, OpShl: 0x9AC02000, OpShr: 0x9AC02400, OpSar: 0x9AC02800, OpAddV: 0xAB000000, OpSubV: 0xEB000000}

var a64fbin = map[Op]uint32{OpFAdd: 0x1E602800, OpFSub: 0x1E603800, OpFMul: 0x1E600800, OpFDiv: 0x1E601800, OpFMin: 0x1E605800, OpFMax: 0x1E604800}

var a64fun = map[Op]uint32{OpFNeg: 0x1E614000, OpFAbs: 0x1E60C000, OpFSqrt: 0x1E61C000, OpFFloor: 0x1E654000, OpFCeil: 0x1E64C000}

var a64fma = map[Op]uint32{OpFMAdd: 0x1F400000, OpFMSub: 0x1F408000, OpFNMSub: 0x1F608000, OpFNMAdd: 0x1F600000}

func (c *a64) ins(i *Ins, next *Block, saveAt int64) {
	switch i.Op {
	case OpNop:
	case OpConst:
		d := c.rd(i.Dst, 8)
		c.movImm(d, i.Imm)
		c.wd(i.Dst, d)
	case OpFConst:
		d := c.rd(i.Dst, 29)
		if i.Imm == 0 {
			c.emit(0x9E6703E0 | uint32(d)) // fmov d, xzr
		} else {
			c.movImm(8, i.Imm)
			c.emit(0x9E670000 | 8<<5 | uint32(d))
		}
		c.wd(i.Dst, d)
	case OpAddr:
		d := c.rd(i.Dst, 8)
		c.rel(RelPage, i.Sym, i.Imm)
		c.emit(0x90000000 | uint32(d))
		c.rel(RelLo12, i.Sym, i.Imm)
		c.emit(0x91000000 | uint32(d)<<5 | uint32(d))
		c.wd(i.Dst, d)
	case OpMov:
		if c.f.Class[i.Dst] == F {
			d := c.rd(i.Dst, 29)
			a := c.ru(i.A, d)
			c.fmov(d, a)
			c.wd(i.Dst, d)
		} else {
			d := c.rd(i.Dst, 8)
			a := c.ru(i.A, d)
			c.mov(d, a)
			c.wd(i.Dst, d)
		}
	case OpAdd, OpSub, OpAddV, OpSubV:
		a := c.ru(i.A, 16)
		d := c.rd(i.Dst, 8)
		v := i.Imm
		if i.B == NoReg && v > -4096 && v < 4096 {
			op := map[Op]uint32{OpAdd: 0x91000000, OpSub: 0xD1000000, OpAddV: 0xB1000000, OpSubV: 0xF1000000}[i.Op]
			if v < 0 {
				op ^= 0x40000000 // add <-> sub
				v = -v
			}
			c.emit(op | uint32(v)<<10 | uint32(a)<<5 | uint32(d))
		} else {
			b := 17
			if i.B != NoReg {
				b = c.ru(i.B, 17)
			} else {
				c.movImm(17, v)
			}
			c.emit(a64bin[i.Op] | uint32(b)<<16 | uint32(a)<<5 | uint32(d))
		}
		if i.Op == OpAddV || i.Op == OpSubV {
			c.ovf = append(c.ovf, ovfAt{len(c.w), [2]int32{i.Line, i.File}})
			c.emit(0x54000006) // b.vs
		}
		c.wd(i.Dst, d)
	case OpMul, OpAnd, OpOr, OpXor, OpSDiv, OpShl, OpShr, OpSar:
		a := c.ru(i.A, 16)
		d := c.rd(i.Dst, 8)
		if i.B == NoReg && (i.Op == OpShl || i.Op == OpShr || i.Op == OpSar) {
			s := uint32(i.Imm) & 63
			switch i.Op {
			case OpShl:
				c.emit(0xD3400000 | (64-s)&63<<16 | (63-s)<<10 | uint32(a)<<5 | uint32(d))
			case OpShr:
				c.emit(0xD3400000 | s<<16 | 63<<10 | uint32(a)<<5 | uint32(d))
			default:
				c.emit(0x93400000 | s<<16 | 63<<10 | uint32(a)<<5 | uint32(d))
			}
		} else {
			b := 17
			if i.B != NoReg {
				b = c.ru(i.B, 17)
			} else {
				c.movImm(17, i.Imm)
			}
			c.emit(a64bin[i.Op] | uint32(b)<<16 | uint32(a)<<5 | uint32(d))
		}
		c.wd(i.Dst, d)
	case OpMulV:
		a := c.ru(i.A, 16)
		b := 17
		if i.B != NoReg {
			b = c.ru(i.B, 17)
		} else {
			c.movImm(17, i.Imm)
		}
		c.emit(0x9B007C00 | uint32(b)<<16 | uint32(a)<<5 | 8) // mul x8, a, b
		c.emit(0x9B407C00 | uint32(b)<<16 | uint32(a)<<5 | 9) // smulh x9, a, b
		c.emit(0xEB80FD3F | 8<<16)                            // cmp x9, x8, asr #63
		c.ovf = append(c.ovf, ovfAt{len(c.w), [2]int32{i.Line, i.File}})
		c.emit(0x54000001) // b.ne
		if h := c.home[i.Dst]; h >= 0 {
			c.mov(int(h), 8)
		} else {
			c.wd(i.Dst, 8)
		}
	case OpMin, OpMax:
		a, b := c.ru(i.A, 16), c.ru(i.B, 17)
		d := c.rd(i.Dst, 8)
		c.cmp(a, b, 0)
		cond := a64cond[LT]
		if i.Op == OpMax {
			cond = a64cond[GT]
		}
		c.emit(0x9A800000 | uint32(b)<<16 | cond<<12 | uint32(a)<<5 | uint32(d)) // csel d, a, b, cond
		c.wd(i.Dst, d)
	case OpNeg, OpNegV, OpNot:
		a := c.ru(i.A, 16)
		d := c.rd(i.Dst, 8)
		switch i.Op {
		case OpNeg:
			c.emit(0xCB0003E0 | uint32(a)<<16 | uint32(d))
		case OpNegV:
			c.emit(0xEB0003E0 | uint32(a)<<16 | uint32(d))
			c.ovf = append(c.ovf, ovfAt{len(c.w), [2]int32{i.Line, i.File}})
			c.emit(0x54000006)
		default:
			c.emit(0xAA2003E0 | uint32(a)<<16 | uint32(d)) // mvn
		}
		c.wd(i.Dst, d)
	case OpSet, OpBr:
		a := c.ru(i.A, 16)
		b := -1
		if i.B != NoReg {
			b = c.ru(i.B, 17)
		}
		if i.Op == OpBr && b < 0 && i.Imm == 0 && (i.Cond == EQ || i.Cond == NE) {
			t, e, op := i.T, i.E, uint32(0xB4000000) // cbz
			if i.Cond == NE {
				op = 0xB5000000
			}
			if t == next {
				t, e, op = e, t, op^0x01000000
			}
			c.jumpTo(op|uint32(a), t)
			if e != next {
				c.jumpTo(0x14000000, e)
			}
			return
		}
		c.cmp(a, b, i.Imm)
		if i.Op == OpBr {
			c.branch(a64cond[i.Cond], i.T, i.E, next)
			return
		}
		d := c.rd(i.Dst, 8)
		c.emit(0x9A9F07E0 | (a64cond[i.Cond]^1)<<12 | uint32(d)) // cset
		c.wd(i.Dst, d)
	case OpFSet, OpFBr:
		a, b := c.ru(i.A, 29), c.ru(i.B, 30)
		c.emit(0x1E602000 | uint32(b)<<16 | uint32(a)<<5) // fcmp
		if i.Op == OpFBr {
			// The opposite of a float condition is not expressible by flipping the code when NaN is
			// involved, so the branch is never inverted: go to T on the condition, else to E.
			c.jumpTo(0x54000000|a64fcond[i.Cond], i.T)
			if i.E != next {
				c.jumpTo(0x14000000, i.E)
			}
			return
		}
		d := c.rd(i.Dst, 8)
		c.emit(0x9A9F07E0 | (a64fcond[i.Cond]^1)<<12 | uint32(d))
		c.wd(i.Dst, d)
	case OpFAdd, OpFSub, OpFMul, OpFDiv, OpFMin, OpFMax:
		a, b := c.ru(i.A, 29), c.ru(i.B, 30)
		d := c.rd(i.Dst, 31)
		c.emit(a64fbin[i.Op] | uint32(b)<<16 | uint32(a)<<5 | uint32(d))
		c.wd(i.Dst, d)
	case OpFNeg, OpFAbs, OpFSqrt, OpFFloor, OpFCeil:
		a := c.ru(i.A, 29)
		d := c.rd(i.Dst, 31)
		c.emit(a64fun[i.Op] | uint32(a)<<5 | uint32(d))
		c.wd(i.Dst, d)
	case OpFMAdd, OpFMSub, OpFNMSub, OpFNMAdd:
		a, b, x := c.ru(i.A, 29), c.ru(i.B, 30), c.ru(i.C, 31)
		d := c.rd(i.Dst, 31)
		c.emit(a64fma[i.Op] | uint32(b)<<16 | uint32(x)<<10 | uint32(a)<<5 | uint32(d))
		c.wd(i.Dst, d)
	case OpIToF:
		a := c.ru(i.A, 16)
		d := c.rd(i.Dst, 31)
		c.emit(0x9E620000 | uint32(a)<<5 | uint32(d))
		c.wd(i.Dst, d)
	case OpFToI, OpFBits:
		a := c.ru(i.A, 29)
		d := c.rd(i.Dst, 8)
		if i.Op == OpFToI {
			c.emit(0x9E780000 | uint32(a)<<5 | uint32(d)) // fcvtzs
		} else {
			c.emit(0x9E660000 | uint32(a)<<5 | uint32(d)) // fmov x, d
		}
		c.wd(i.Dst, d)
	case OpBitsF:
		a := c.ru(i.A, 16)
		d := c.rd(i.Dst, 31)
		c.emit(0x9E670000 | uint32(a)<<5 | uint32(d)) // fmov d, x
		c.wd(i.Dst, d)
	case OpLoad, OpStore:
		base := c.ru(i.A, 16)
		v := i.Dst
		if i.Op == OpStore {
			v = i.C
		}
		float := c.f.Class[v] == F
		var rt int
		if i.Op == OpStore {
			if float {
				rt = c.ru(v, 29)
			} else {
				rt = c.ru(v, 8)
			}
		} else if float {
			rt = c.rd(v, 29)
		} else {
			rt = c.rd(v, 8)
		}
		var imm, reg uint32
		switch {
		case i.Op == OpLoad && float:
			imm, reg = ldrD, ldrDr
		case i.Op == OpLoad && i.Size == 1:
			imm, reg = ldrB, ldrBr
		case i.Op == OpLoad:
			imm, reg = ldrX, ldrXr
		case float:
			imm, reg = strD, strDr
		case i.Size == 1:
			imm, reg = strB, strBr
		default:
			imm, reg = strX, strXr
		}
		if i.B != NoReg {
			idx := c.ru(i.B, 17)
			if i.Size != 1 {
				reg |= 0x1000
			}
			c.emit(reg | uint32(idx)<<16 | uint32(base)<<5 | uint32(rt))
		} else {
			size := int64(8)
			if i.Size == 1 {
				size = 1
			}
			c.mem(imm, rt, base, i.Imm, size)
		}
		if i.Op == OpLoad {
			c.wd(v, rt)
		}
	case OpLoadG, OpStoreG:
		v := i.Dst
		if i.Op == OpStoreG {
			v = i.A
		}
		float := c.f.Class[v] == F
		var rt int
		op := uint32(ldrX)
		switch {
		case i.Op == OpStoreG && float:
			rt, op = c.ru(v, 29), strD
		case i.Op == OpStoreG:
			rt, op = c.ru(v, 8), strX
		case float:
			rt, op = c.rd(v, 29), ldrD
		default:
			rt = c.rd(v, 8)
		}
		c.rel(RelPage, i.Sym, i.Imm)
		c.emit(0x90000000 | 16)
		c.rel(RelLo12S, i.Sym, i.Imm)
		c.emit(op | 16<<5 | uint32(rt))
		if i.Op == OpLoadG {
			c.wd(v, rt)
		}
	case OpBound:
		a := c.ru(i.A, 16)
		b := -1
		if i.B != NoReg {
			b = c.ru(i.B, 17)
		}
		if b < 0 && (i.Imm < 0 || i.Imm >= 4096) {
			c.movImm(17, i.Imm)
			b = 17
		}
		c.cmp(a, b, i.Imm)
		c.bounds = append(c.bounds, boundStub{len(c.w), a, b, i.Imm, [2]int32{i.Line, i.File}})
		c.emit(0x54000002) // b.hs
	case OpCall, OpCallR:
		// Arguments past the eighth of a class go to the bottom of the frame (see the parameters in
		// compileARM64); their sources are never argument registers, so the order of the moves is free.
		onStack := map[int]int{}
		for k, at := range stackArgs(c.f, i.Args) {
			onStack[at] = k
		}
		ni, nf := 0, 0
		for at, r := range i.Args {
			h := c.home[r]
			if k, ok := onStack[at]; ok {
				if c.f.Class[r] == F {
					c.mem(strD, c.ru(r, 29), sp, int64(k)*8, 8)
				} else {
					c.mem(strX, c.ru(r, 8), sp, int64(k)*8, 8)
				}
				continue
			}
			if c.f.Class[r] == F {
				if h >= 0 {
					c.fmov(nf, int(h))
				} else {
					c.mem(ldrD, nf, sp, c.slot(h), 8)
				}
				nf++
			} else {
				if h >= 0 {
					c.mov(ni, int(h))
				} else {
					c.mem(ldrX, ni, sp, c.slot(h), 8)
				}
				ni++
			}
		}
		if i.Op == OpCall {
			c.call(i.Sym)
		} else {
			t := c.ru(i.A, 16)
			c.emit(0xD63F0000 | uint32(t)<<5) // blr
		}
		c.where([2]int32{i.Line, i.File})
		if i.Dst != NoReg {
			if h := c.home[i.Dst]; c.f.Class[i.Dst] == F {
				if h >= 0 {
					c.fmov(int(h), 0)
				} else {
					c.wd(i.Dst, 0)
				}
			} else if h >= 0 {
				c.mov(int(h), 0)
			} else {
				c.wd(i.Dst, 0)
			}
		}
	case OpFrame:
		d := c.rd(i.Dst, 8)
		c.addImm(d, sp, (int64(c.out+c.nslots)+i.Imm)*8)
		c.wd(i.Dst, d)
	case OpJmp:
		if i.T != next {
			c.jumpTo(0x14000000, i.T)
		}
	case OpRet:
		if i.A != NoReg {
			if c.f.Class[i.A] == F {
				c.fmov(0, c.ru(i.A, 0))
			} else {
				c.mov(0, c.ru(i.A, 0))
			}
		}
		c.epilogue(saveAt)
	case OpDead:
		c.emit(0xD4200020) // brk #1
	default:
		panic(fmt.Sprintf("native: no code for %s", opNames[i.Op]))
	}
}
