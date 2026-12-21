// Package native turns the intermediate representation of a Zepto program into machine code and
// writes the executable file itself: no assembler, no linker and no Go toolchain is involved.
//
// The representation is linear three-address code over virtual registers, in basic blocks. It is not
// SSA: a register may be assigned many times, which keeps the translation from the syntax tree simple;
// the register allocator works on live intervals and does not need single assignment.
package native

import (
	"fmt"
	"strings"
)

// Class says where a value lives: in an integer register (ints, bools, pointers) or a float register.
type Class uint8

const (
	I Class = iota
	F
)

// Reg is a virtual register of a function.
type Reg int32

const NoReg Reg = -1

type Op uint8

const (
	OpNop    Op = iota
	OpConst     // Dst = Imm
	OpFConst    // Dst = the float with the bits Imm
	OpAddr      // Dst = address of Sym + Imm
	OpMov       // Dst = A
	// Integer arithmetic: Dst = A op B, or A op Imm when B is NoReg.
	OpAdd
	OpSub
	OpMul
	OpAnd
	OpOr
	OpXor
	OpShl
	OpShr
	OpSar
	OpSDiv
	OpAddV // the V forms fail with "integer overflow"
	OpSubV
	OpMulV
	OpNeg // Dst = op A
	OpNot
	OpNegV
	OpMin  // Dst = the smaller of the integers A and B
	OpMax  // Dst = the larger
	OpSet  // Dst = 1 if A Cond B (or Imm) else 0
	OpFSet // the same for floats; Dst is an integer register
	// Float arithmetic.
	OpFAdd
	OpFSub
	OpFMul
	OpFDiv
	OpFMin
	OpFMax
	OpFNeg
	OpFAbs
	OpFSqrt
	OpFFloor
	OpFCeil
	OpFMAdd  // Dst = C + A*B, rounded once
	OpFMSub  // Dst = C - A*B
	OpFNMSub // Dst = A*B - C
	OpFNMAdd // Dst = -C - A*B
	OpIToF   // Dst (float) = A (int)
	OpFToI   // Dst (int) = A (float) truncated; the caller has checked the range
	OpFBits  // Dst (int) = the bits of A (float)
	OpBitsF  // Dst (float) = the float with the bits A
	// Memory. The address is A + Imm, or A + B*Size when B is a register. Size is 8 or 1 (a byte, zero-extended).
	OpLoad   // Dst = memory
	OpStore  // memory = C
	OpLoadG  // Dst = the word at Sym + Imm
	OpStoreG // the word at Sym + Imm = A
	OpBound  // fail with "index out of range" unless A < B (or Imm) as unsigned numbers
	OpCall   // Dst = Sym(Args...); Dst may be NoReg
	OpCallR  // Dst = (*A)(Args...)
	OpFrame  // Dst = address of word Imm of the function's frame area
	// Terminators.
	OpJmp  // go to T
	OpBr   // if A Cond B (or Imm) go to T, else to E
	OpFBr  // the same for floats
	OpRet  // return A, or nothing when A is NoReg
	OpDead // not reached: the call before it does not return
)

type Cond uint8

const (
	EQ Cond = iota
	NE
	LT
	LE
	GT
	GE
	ULT
	UGE
)

var condNames = [...]string{"==", "!=", "<", "<=", ">", ">=", "<u", ">=u"}

// Not returns the opposite condition. For floats it is used only to swap branch targets, never to
// rewrite a comparison, because not (a < b) is not a >= b when one of them is NaN.
func (c Cond) Not() Cond { return [...]Cond{NE, EQ, GE, GT, LE, LT, UGE, ULT}[c] }

type Ins struct {
	Op           Op
	Cond         Cond
	Size         uint8
	Dst, A, B, C Reg
	Imm          int64
	Sym          string
	Args         []Reg
	T, E         *Block
	// OpLoad of a list's or string's length or data pointer, see Optimize. OpMov of an optional that was found not to be
	// none: the copy is never none, its source may be on another path, so the one must not stand for the other.
	Hdr bool
	// The place in the program that a runtime error here reports (calls, checks): a line and the
	// number of the file in Module.Files; Line is 0 where there is none.
	Line, File int32
}

type Block struct {
	ID  int
	Ins []Ins
}

// Done reports whether the block already ends in a terminator.
func (b *Block) Done() bool {
	if len(b.Ins) == 0 {
		return false
	}
	return b.Ins[len(b.Ins)-1].Op >= OpJmp
}

type Func struct {
	Name       string
	Params     []Reg
	Blocks     []*Block
	Class      []Class // of every virtual register
	FrameWords int     // words of memory in the stack frame, addressed with OpFrame
	NoRegs     bool    // keep every value in the frame: needed when an error can come back into the function (try)
	Where      string  // the name a runtime error reports for the function ("at file:line in Where"), or "" for none
}

func (f *Func) NewReg(c Class) Reg {
	f.Class = append(f.Class, c)
	return Reg(len(f.Class) - 1)
}

// NewBlock makes a block that is not part of the function until Place puts it after the others.
func (f *Func) NewBlock() *Block { return &Block{ID: -1} }

func (f *Func) Place(b *Block) {
	if b.ID < 0 {
		b.ID = len(f.Blocks)
		f.Blocks = append(f.Blocks, b)
	}
}

// DataRel says that the 8 bytes at Off in the data hold the address of Sym + Add.
type DataRel struct {
	Off int
	Sym string
	Add int64
}

// Module is a whole program.
type Module struct {
	Funcs   []*Func
	Data    []byte         // constants: string literals, type descriptions
	DataSym map[string]int // name -> offset in Data
	DataRel []DataRel
	TLS     bool // the program uses fetch: the TLS blob goes into the file, and the data "$tls" names it
	BSS     int  // bytes of zeroed memory for global variables, addressed as "bss" + offset
	Main    string
	Init    string
	Files   []string // the names of the files of the program, as the lines of runtime errors give them
}

// AddData appends an object to the data, aligned to 8 bytes, and returns its symbol.
func (m *Module) AddData(b []byte) string {
	for len(m.Data)%8 != 0 {
		m.Data = append(m.Data, 0)
	}
	if m.DataSym == nil {
		m.DataSym = map[string]int{}
	}
	name := fmt.Sprintf("d.%d", len(m.DataSym))
	m.DataSym[name] = len(m.Data)
	m.Data = append(m.Data, b...)
	return name
}

func (i *Ins) uses(f func(Reg)) {
	for _, r := range [...]Reg{i.A, i.B, i.C} {
		if r != NoReg {
			f(r)
		}
	}
	for _, r := range i.Args {
		f(r)
	}
}

var opNames = map[Op]string{OpNop: "nop", OpConst: "const", OpFConst: "fconst", OpAddr: "addr", OpMov: "mov", OpAdd: "add", OpSub: "sub", OpMul: "mul",
	OpAnd: "and", OpOr: "or", OpXor: "xor", OpShl: "shl", OpShr: "shr", OpSar: "sar", OpSDiv: "sdiv", OpAddV: "addv", OpSubV: "subv", OpMulV: "mulv",
	OpNeg: "neg", OpNot: "not", OpNegV: "negv", OpMin: "min", OpMax: "max", OpSet: "set", OpFSet: "fset", OpFAdd: "fadd", OpFSub: "fsub", OpFMul: "fmul", OpFDiv: "fdiv",
	OpFMin: "fmin", OpFMax: "fmax", OpFNeg: "fneg", OpFAbs: "fabs", OpFSqrt: "fsqrt", OpFFloor: "ffloor", OpFCeil: "fceil", OpFMAdd: "fmadd",
	OpFMSub: "fmsub", OpFNMSub: "fnmsub", OpFNMAdd: "fnmadd", OpIToF: "itof", OpFToI: "ftoi", OpFBits: "fbits", OpBitsF: "bitsf", OpLoad: "load", OpStore: "store", OpLoadG: "loadg",
	OpStoreG: "storeg", OpBound: "bound", OpCall: "call", OpCallR: "callr", OpFrame: "frame", OpJmp: "jmp", OpBr: "br", OpFBr: "fbr", OpRet: "ret", OpDead: "dead"}

// String writes the function as text, for debugging (ZEPTO_NATIVE_IR=1).
func (f *Func) String() string {
	var s strings.Builder
	r := func(x Reg) string {
		if x == NoReg {
			return "_"
		}
		return fmt.Sprintf("%c%d", "vf"[f.Class[x]], x)
	}
	fmt.Fprintf(&s, "func %s(", f.Name)
	for i, p := range f.Params {
		if i > 0 {
			s.WriteString(", ")
		}
		s.WriteString(r(p))
	}
	s.WriteString(")\n")
	for _, b := range f.Blocks {
		fmt.Fprintf(&s, "b%d:\n", b.ID)
		for _, i := range b.Ins {
			fmt.Fprintf(&s, "    %s", opNames[i.Op])
			if i.Dst != NoReg {
				fmt.Fprintf(&s, " %s =", r(i.Dst))
			}
			for _, x := range [...]Reg{i.A, i.B, i.C} {
				if x != NoReg {
					s.WriteString(" " + r(x))
				}
			}
			for _, x := range i.Args {
				s.WriteString(" " + r(x))
			}
			if i.Op == OpSet || i.Op == OpFSet || i.Op == OpBr || i.Op == OpFBr {
				s.WriteString(" " + condNames[i.Cond])
			}
			if i.Imm != 0 || i.Op == OpConst {
				fmt.Fprintf(&s, " #%d", i.Imm)
			}
			if i.Sym != "" {
				s.WriteString(" " + i.Sym)
			}
			if i.Size != 0 {
				fmt.Fprintf(&s, " size %d", i.Size)
			}
			if i.Hdr {
				s.WriteString(" hdr")
			}
			if i.T != nil {
				fmt.Fprintf(&s, " -> b%d", i.T.ID)
			}
			if i.E != nil {
				fmt.Fprintf(&s, " else b%d", i.E.ID)
			}
			s.WriteString("\n")
		}
	}
	return s.String()
}

// UseTLS makes the data "$tls" (struct TlsLink in rt/tls.h: the address of the blob, dlopen, dlsym).
func (m *Module) UseTLS() {
	if m.TLS {
		return
	}
	m.TLS = true
	if m.DataSym == nil {
		m.DataSym = map[string]int{}
	}
	m.DataSym["$tls"] = m.DataSym[m.AddData(make([]byte, 24))]
	m.DataRel = append(m.DataRel, DataRel{Off: m.DataSym["$tls"], Sym: "$tlsimage"})
}
