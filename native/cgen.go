package native

import (
	"encoding/binary"
	"fmt"
	"sort"
	"strings"
)

// C writes the module as a C program that an optimizing compiler (clang, gcc) builds together with the runtime in
// native/rt: the release build. It says exactly what the machine code of Build does, instruction by instruction, so
// both builds behave the same; what is gained is optimization and every processor that the C compiler knows.
func C(m *Module) string {
	g := &cgen{m: m, fns: map[string]bool{}, ext: map[string]bool{}}
	for _, f := range m.Funcs {
		g.fns[f.Name] = true
	}
	for _, f := range m.Funcs {
		Optimize(f) // it knows what the C compiler cannot: that the header of a list stays while only its elements change
		g.function(f)
	}
	body := g.b.String()
	g.b.Reset()
	g.b.WriteString(cHead)
	var ext []string
	for s := range g.ext {
		ext = append(ext, s)
	}
	sort.Strings(ext)
	for _, s := range ext {
		g.b.WriteString(s)
	}
	for _, f := range m.Funcs {
		g.p("static %s;\n", g.head(f))
	}
	g.data()
	g.b.WriteString(body)
	g.p(cMain, cname(m.Main), cname(m.Init))
	return g.b.String()
}

const cHead = `// Written by zepto build --release.
#include <stdint.h>
typedef int64_t i64;
typedef uint64_t u64;
#define rare(x) __builtin_expect(!!(x), 0)
#ifdef __APPLE__
#define SYM(s) "_" s
#else
#define SYM(s) s
#endif
__attribute__((noreturn)) void overflow(void);
__attribute__((noreturn)) void rt_stack_overflow(void);
__attribute__((noreturn)) void badIndex(i64 i, i64 n);
__attribute__((returns_twice)) i64 rt_try_enter(i64 frame);
extern u64 rt_stack_limit;
static inline i64 sdiv(i64 a, i64 b) { return b == 0 ? 0 : b == -1 ? (i64)(0 - (u64)a) : a / b; }
static inline double bitsf(i64 w) { double f; __builtin_memcpy(&f, &w, 8); return f; }
static inline i64 fbits(double f) { i64 w; __builtin_memcpy(&w, &f, 8); return w; }
static inline double f_min(double a, double b) { return a != a || b != b ? a + b : a < b ? a : b < a ? b : bitsf(fbits(a) | fbits(b)); }
static inline double f_max(double a, double b) { return a != a || b != b ? a + b : a > b ? a : b > a ? b : bitsf(fbits(a) & fbits(b)); }
`

const cMain = `
typedef struct { void (*main)(void); void (*init)(void); u64 *globals, *globals_end; char *rtdata, *rtdata_end; i64 os; char *text, *lines; } ProgInfo;
void rt_start(i64 argc, char **argv, char **envp, ProgInfo *info);
#ifdef __APPLE__ // names that the linker defines; get_etext() and get_end() do not know where the program was loaded
extern char __data_start[] __asm("segment$start$__DATA"), _end[] __asm("segment$end$__DATA");
#else
extern char __data_start[], _end[];
#endif
int main(int argc, char **argv, char **envp) {
    static ProgInfo info;
    info.main = (void (*)(void))%s, info.init = (void (*)(void))%s;
    info.globals = bss, info.globals_end = bss + sizeof bss / 8;
    info.rtdata = __data_start, info.rtdata_end = _end;
#ifdef __APPLE__
    info.os = 1;
#endif
    rt_start(argc, argv, envp, &info);
}
`

type cgen struct {
	m   *Module
	b   strings.Builder
	fns map[string]bool
	ext map[string]bool
}

func (g *cgen) p(f string, a ...any) { fmt.Fprintf(&g.b, f, a...) }

// cname makes a C name of any function name: z_ and the name, with what C does not allow as _xx.
func cname(s string) string {
	var b strings.Builder
	b.WriteString("z_")
	for i := 0; i < len(s); i++ {
		if c := s[i]; c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' {
			b.WriteByte(c)
		} else {
			fmt.Fprintf(&b, "_%02x", c)
		}
	}
	return b.String()
}

func (g *cgen) head(f *Func) string {
	var ps []string
	for _, p := range f.Params {
		ps = append(ps, ctype(f.Class[p])+" a"+fmt.Sprint(p))
	}
	if ps == nil {
		ps = []string{"void"}
	}
	return ctype(result(f)) + " " + cname(f.Name) + "(" + strings.Join(ps, ", ") + ")"
}

// result is the class of what a function returns.
func result(f *Func) Class {
	for _, b := range f.Blocks {
		for _, i := range b.Ins {
			if i.Op == OpRet && i.A != NoReg {
				return f.Class[i.A]
			}
		}
	}
	return I
}

func ctype(c Class) string { return [...]string{"i64", "double"}[c] }

// addr is the address of a symbol as an integer.
func (g *cgen) addr(sym string, imm int64) string {
	base := ""
	if sym == "bss" {
		base = "(i64)bss"
	} else if off, ok := g.m.DataSym[sym]; ok {
		base, imm = "(i64)data", imm+int64(off)
	} else if g.fns[sym] {
		base = "(i64)" + cname(sym)
	} else {
		g.ext["extern i64 at_"+sym+"(void) __asm__(SYM(\""+sym+"\"));\n"] = true
		base = "(i64)at_" + sym
	}
	if imm != 0 {
		return fmt.Sprintf("(%s + %d)", base, imm)
	}
	return "(" + base + ")"
}

func (g *cgen) data() {
	g.p("static u64 bss[%d];\n", g.m.BSS/8+1)
	rel := map[int]string{}
	g.p("static u64 data[];\n")
	for _, r := range g.m.DataRel {
		rel[r.Off] = g.addr(r.Sym, r.Add)
	}
	d := append([]byte(nil), g.m.Data...)
	for len(d)%8 != 0 || len(d) == 0 {
		d = append(d, 0)
	}
	g.p("static u64 data[%d] = {", len(d)/8)
	for i := 0; i < len(d); i += 8 {
		if i%64 == 0 {
			g.p("\n")
		}
		if s, ok := rel[i]; ok {
			g.p("(u64)%s, ", s)
		} else {
			g.p("%#xu, ", binary.LittleEndian.Uint64(d[i:]))
		}
	}
	g.p("\n};\n")
}

func (g *cgen) function(f *Func) {
	calls := false
	for _, b := range f.Blocks {
		for _, i := range b.Ins {
			calls = calls || i.Op == OpCall || i.Op == OpCallR
		}
	}
	g.p("\nstatic %s {\n", g.head(f))
	keep := ""
	if f.NoRegs { // an error can come back into it (setjmp)
		keep = "volatile "
	}
	for r, c := range f.Class {
		g.p("    %s%s v%d = 0;\n", keep, ctype(c), r)
	}
	if f.FrameWords > 0 {
		g.p("    %si64 frame[%d] __attribute__((aligned(16)));\n", keep, f.FrameWords)
	}
	for _, p := range f.Params {
		g.p("    v%d = a%d;\n", p, p)
	}
	if calls {
		g.p("    if (rare((u64)__builtin_frame_address(0) < rt_stack_limit)) rt_stack_overflow();\n")
	}
	for n, b := range f.Blocks {
		g.p("b%d:;\n", b.ID)
		for k := range b.Ins {
			g.ins(f, &b.Ins[k])
		}
		if !b.Done() && n == len(f.Blocks)-1 {
			g.p("    return 0;\n")
		}
	}
	g.p("}\n")
}

func (g *cgen) ins(f *Func, i *Ins) {
	v := func(r Reg) string { return fmt.Sprintf("v%d", r) }
	b := func() string { // B, or Imm in its place
		if i.B != NoReg {
			return v(i.B)
		}
		if i.Imm == -1<<63 {
			return "INT64_MIN"
		}
		return fmt.Sprintf("INT64_C(%d)", i.Imm)
	}
	set := func(format string, a ...any) { g.p("    v%d = %s;\n", i.Dst, fmt.Sprintf(format, a...)) }
	u := func(op string) { set("(i64)((u64)%s %s (u64)%s)", v(i.A), op, b()) }
	cond := func() string {
		x, y := v(i.A), b()
		c := condNames[i.Cond]
		if strings.HasSuffix(c, "u") {
			return fmt.Sprintf("(u64)%s %s (u64)%s", x, c[:len(c)-1], y)
		}
		if i.Op == OpFSet || i.Op == OpFBr {
			y = v(i.B)
		}
		return x + " " + c + " " + y
	}
	mem := func() string {
		at := v(i.A)
		if i.B != NoReg {
			at = fmt.Sprintf("%s + %s * %d", at, v(i.B), i.Size)
		} else if i.Imm != 0 {
			at = fmt.Sprintf("%s + %d", at, i.Imm)
		}
		t := "i64"
		if i.Size == 1 {
			t = "uint8_t"
		} else if i.Op == OpLoad && f.Class[i.Dst] == F || i.Op == OpStore && f.Class[i.C] == F {
			t = "double"
		}
		return "*(" + t + " *)(" + at + ")"
	}
	checked := func(name string, x, y string) {
		g.p("    { i64 t; if (rare(__builtin_%s_overflow(%s, %s, &t))) overflow(); v%d = t; }\n", name, x, y, i.Dst)
	}
	switch i.Op {
	case OpNop:
	case OpConst:
		set("%s", b())
	case OpFConst:
		set("bitsf((i64)%#xu)", uint64(i.Imm))
	case OpAddr:
		set("%s", g.addr(i.Sym, i.Imm))
	case OpMov:
		set("%s", v(i.A))
	case OpAdd:
		u("+")
	case OpSub:
		u("-")
	case OpMul:
		u("*")
	case OpAnd:
		u("&")
	case OpOr:
		u("|")
	case OpXor:
		u("^")
	case OpShl:
		set("(i64)((u64)%s << (%s & 63))", v(i.A), b())
	case OpShr:
		set("(i64)((u64)%s >> (%s & 63))", v(i.A), b())
	case OpSar:
		set("%s >> (%s & 63)", v(i.A), b())
	case OpSDiv:
		set("sdiv(%s, %s)", v(i.A), b())
	case OpAddV:
		checked("add", v(i.A), b())
	case OpSubV:
		checked("sub", v(i.A), b())
	case OpMulV:
		checked("mul", v(i.A), b())
	case OpNegV:
		checked("sub", "(i64)0", v(i.A))
	case OpNeg:
		set("(i64)(0 - (u64)%s)", v(i.A))
	case OpNot:
		set("~%s", v(i.A))
	case OpMin:
		set("%s < %s ? %s : %s", v(i.A), b(), v(i.A), b())
	case OpMax:
		set("%s > %s ? %s : %s", v(i.A), b(), v(i.A), b())
	case OpSet, OpFSet:
		set("%s", cond())
	case OpFAdd:
		set("%s + %s", v(i.A), v(i.B))
	case OpFSub:
		set("%s - %s", v(i.A), v(i.B))
	case OpFMul:
		set("%s * %s", v(i.A), v(i.B))
	case OpFDiv:
		set("%s / %s", v(i.A), v(i.B))
	case OpFMin:
		set("f_min(%s, %s)", v(i.A), v(i.B))
	case OpFMax:
		set("f_max(%s, %s)", v(i.A), v(i.B))
	case OpFNeg:
		set("-%s", v(i.A))
	case OpFAbs:
		set("__builtin_fabs(%s)", v(i.A))
	case OpFSqrt:
		set("__builtin_sqrt(%s)", v(i.A))
	case OpFFloor:
		set("__builtin_floor(%s)", v(i.A))
	case OpFCeil:
		set("__builtin_ceil(%s)", v(i.A))
	case OpFMAdd:
		set("__builtin_fma(%s, %s, %s)", v(i.A), v(i.B), v(i.C))
	case OpFMSub:
		set("__builtin_fma(-%s, %s, %s)", v(i.A), v(i.B), v(i.C))
	case OpFNMSub:
		set("__builtin_fma(%s, %s, -%s)", v(i.A), v(i.B), v(i.C))
	case OpFNMAdd:
		set("__builtin_fma(-%s, %s, -%s)", v(i.A), v(i.B), v(i.C))
	case OpIToF:
		set("(double)%s", v(i.A))
	case OpFToI:
		set("(i64)%s", v(i.A))
	case OpFBits:
		set("fbits(%s)", v(i.A))
	case OpBitsF:
		set("bitsf(%s)", v(i.A))
	case OpLoad:
		set("%s", mem())
	case OpStore:
		g.p("    %s = %s;\n", mem(), v(i.C))
	case OpLoadG:
		t := ctype(f.Class[i.Dst])
		set("*(%s *)%s", t, g.addr(i.Sym, i.Imm))
	case OpStoreG:
		g.p("    *(%s *)%s = %s;\n", ctype(f.Class[i.A]), g.addr(i.Sym, i.Imm), v(i.A))
	case OpBound:
		g.p("    if (rare((u64)%s >= (u64)%s)) badIndex(%s, %s);\n", v(i.A), b(), v(i.A), b())
	case OpCall, OpCallR:
		fn := v(i.A)
		if i.Op == OpCall && g.fns[i.Sym] {
			fn = g.addr(i.Sym, 0)
		}
		var ts, as []string
		for _, a := range i.Args {
			ts, as = append(ts, ctype(f.Class[a])), append(as, v(a))
		}
		if ts == nil {
			ts = []string{"void"}
		}
		ret := "i64"
		if i.Dst != NoReg {
			ret = ctype(f.Class[i.Dst])
			g.p("    v%d = ", i.Dst)
		} else {
			g.p("    ")
		}
		if i.Sym == "rt_try_enter" {
			g.p("rt_try_enter(%s);\n", as[0])
			return
		}
		if _, data := g.m.DataSym[i.Sym]; i.Op == OpCall && !g.fns[i.Sym] && !data { // of the runtime: a declaration for every way to call it
			sig := ret[:1]
			for _, t := range ts {
				sig += t[:1]
			}
			name := "rt_" + sig + "_" + i.Sym
			g.ext[fmt.Sprintf("extern %s %s(%s) __asm__(SYM(\"%s\"));\n", ret, name, strings.Join(ts, ", "), i.Sym)] = true
			g.p("%s(%s);\n", name, strings.Join(as, ", "))
			return
		}
		g.p("((%s (*)(%s))%s)(%s);\n", ret, strings.Join(ts, ", "), fn, strings.Join(as, ", "))
	case OpFrame:
		set("(i64)(frame + %d)", i.Imm)
	case OpJmp:
		g.p("    goto b%d;\n", i.T.ID)
	case OpBr, OpFBr:
		g.p("    if (%s) goto b%d; else goto b%d;\n", cond(), i.T.ID, i.E.ID)
	case OpRet:
		if i.A == NoReg {
			g.p("    return 0;\n")
		} else {
			g.p("    return %s;\n", v(i.A))
		}
	case OpDead:
		g.p("    __builtin_unreachable();\n")
	default:
		panic("cgen: " + opNames[i.Op])
	}
}
