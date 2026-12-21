package main

// The native backend: the checked program becomes the intermediate representation of package
// native, which writes machine code and the executable itself (`zepto build --native`, or
// ZEPTO_NATIVE=1). The Go toolchain is not needed to compile a program this way.
//
// This file mirrors gen.go: what gen.go writes as Go, it writes as three-address code, and calls
// the C runtime in native/rt, whose functions carry the names of those in runtime/rt.go. What is not
// translated yet is refused with "native: X is not supported yet" instead of being compiled wrongly.

import (
	"encoding/binary"
	"fmt"
	"math"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"

	"github.com/zeptolang/zepto/native"
)

type notYet struct{ what string }

func unsupported(format string, a ...any) { panic(notYet{fmt.Sprintf(format, a...)}) }

// nativeFlag takes --native out of the arguments of build, run, check and test; ZEPTO_NATIVE=1 means the same.
func nativeFlag(args []string) ([]string, bool) {
	if len(args) == 0 || args[0] != "build" && args[0] != "run" && args[0] != "check" && args[0] != "test" {
		return args, false
	}
	on := os.Getenv("ZEPTO_NATIVE") != "" && os.Getenv("ZEPTO_NATIVE") != "0"
	var rest []string
	file := false
	for i, a := range args {
		if a == "--native" && !(args[0] == "run" && file) {
			on = true
			continue
		}
		if i > 0 && !strings.HasPrefix(a, "-") {
			file = true
		}
		rest = append(rest, a)
	}
	return rest, on
}

// nativeMain is `zepto build|run|check|test --native ...`. It returns the exit status.
func nativeMain(args []string) int {
	if len(args) > 0 && args[0] == "test" {
		return nativeTestMain(args)
	}
	if len(args) < 2 {
		fmt.Fprint(os.Stderr, usage)
		return 2
	}
	cmd, file, out := args[0], "", ""
	var rest []string
	for i := 1; i < len(args); i++ {
		if cmd == "run" && file != "" {
			rest = args[i:]
			break
		}
		if args[i] == "-o" && i+1 < len(args) {
			i++
			out = args[i]
		} else if file == "" {
			file = args[i]
		}
	}
	if cmd != "build" && cmd != "run" && cmd != "check" {
		fmt.Fprintln(os.Stderr, "zepto: --native works with build, run and check")
		return 2
	}
	files, isDir := load(file)
	var hint func(string) string
	if !isDir {
		hint = elsewhere(cmd, file)
	}
	bin, errors := nativeCompile(files, isDir, hint)
	if errors != "" {
		fmt.Fprint(os.Stderr, errors)
		if strings.HasPrefix(errors, "native: ") {
			return 4
		}
		return 1
	}
	switch cmd {
	case "check":
		return 0
	case "build":
		if out == "" && isDir {
			abs, _ := filepath.Abs(file)
			out = filepath.Join(file, filepath.Base(abs))
		} else if out == "" {
			out = strings.TrimSuffix(file, filepath.Ext(file))
		}
		if err := os.WriteFile(out, bin, 0o755); err != nil {
			fatal(err)
		}
		return 0
	}
	dir, err := os.MkdirTemp("", "zepto-run-")
	if err != nil {
		fatal(err)
	}
	prog := filepath.Join(dir, "prog")
	if err := os.WriteFile(prog, bin, 0o755); err != nil {
		fatal(err)
	}
	p := exec.Command(prog, rest...)
	p.Stdin, p.Stdout, p.Stderr = os.Stdin, os.Stdout, os.Stderr
	err = p.Run()
	os.RemoveAll(dir)
	if e, ok := err.(*exec.ExitError); ok {
		return e.ExitCode()
	} else if err != nil {
		fatal(err)
	}
	return 0
}

// nativeCompile translates a program to an executable file, or returns the errors: those of the
// checker, or one line "native: ... is not supported yet".
func nativeCompile(files []*Source, dir bool, hint func(name string) string) (bin []byte, errors string) {
	var prog *Program
	var d *Diags
	for absent := map[string]bool{}; ; { // as compile in main.go: again while the checker finds more globals that may be none
		n := len(absent)
		if prog, d = nativeCheck(files, dir, hint, absent); len(absent) == n {
			break
		}
	}
	if len(d.list) > 0 {
		return nil, d.Render(files)
	}
	prog.Tests = nil
	optimize(prog)
	defer func() {
		if r := recover(); r != nil {
			if n, ok := r.(notYet); ok {
				bin, errors = nil, "native: "+n.what+" is not supported yet\n"
			} else if os.Getenv("ZEPTO_NATIVE_PANIC") != "" { // to see where the generator went wrong
				panic(r)
			} else { // a mistake of the generator is a refusal too, never a crash
				bin, errors = nil, fmt.Sprintf("native: internal error: %v\n", r)
			}
		}
	}()
	m := nativeLower(prog)
	native.Opt = os.Getenv("ZEPTO_NATIVE_OPT") != "0"
	if os.Getenv("ZEPTO_NATIVE_IR") != "" {
		native.Debug = func(text string) { fmt.Fprint(os.Stderr, text) }
	}
	if out := os.Getenv("ZEPTO_C"); out != "" { // the release build, for now only as a trial
		if err := os.WriteFile(out, []byte(native.C(m)), 0o644); err != nil {
			return nil, err.Error() + "\n"
		}
	}
	if out := os.Getenv("ZEPTO_LL"); out != "" { // the same trial straight to LLVM IR
		if err := os.WriteFile(out, []byte(native.LL(m, strings.HasPrefix(nativeTarget(), "darwin/"))), 0o644); err != nil {
			return nil, err.Error() + "\n"
		}
	}
	bin, err := native.Build(m, nativeTarget())
	if err != nil {
		return nil, err.Error() + "\n"
	}
	return bin, ""
}

// nativeCheck is the front of compileOnce in main.go: parsing, the built-in texts and the checker.
func nativeCheck(files []*Source, dir bool, hint func(name string) string, absent map[string]bool) (*Program, *Diags) {
	d := &Diags{}
	prog := &Program{Files: files, Dir: dir, hint: hint}
	for i, f := range files {
		one, errs := parseFile(f.Text, i)
		d.list = append(d.list, errs...)
		prog.add(one)
	}
	if len(d.list) > 0 {
		return prog, d
	}
	prelude(prog)
	if len(prog.Routes) > 0 || prog.uses("Response", "Request") {
		addPrelude(prog, webPrelude)
	}
	servicePrelude(prog)
	if prog.uses("parse_date", "Date") {
		addPrelude(prog, datePrelude)
	}
	check(prog, d, absent)
	return prog, d
}

// nativeTarget is the system to write the executable for: the one the compiler runs on, or
// ZEPTO_TARGET ("linux/arm64", "darwin/arm64"), so that one machine can build for the other.
func nativeTarget() string {
	if t := os.Getenv("ZEPTO_TARGET"); t != "" {
		return t
	}
	return runtime.GOOS + "/" + runtime.GOARCH
}

type nval struct {
	r native.Reg // NoReg when there is no value
	t *Type
}

type nloop struct {
	brk, cont *native.Block
	tries     int // try depth where the loop started
}

type ngen struct {
	prog    *Program
	m       *native.Module
	tg      *gen // only to ask built-ins for their code templates
	globals map[*Sym]int64
	has     map[*Sym]int64 // globals that may be used before their first value (prog.early): a word that says it is there
	fnames  map[*FnDecl]string
	strs    map[string]string
	// the function being translated
	f     *native.Func
	b     *native.Block
	vars  map[*Sym]native.Reg
	isVar map[native.Reg]bool
	raw   map[*Raw]nval
	loops []*nloop
	tries []int64 // frame offsets of the try statements around the current place
	ret   *Type
	// function values
	variants map[string]*Variant // variants without values, by the Go name the checker gave them
	captured map[*Sym]bool       // variables that a function value uses: they live in cells on the heap
	cell     map[*Sym]bool       // in the current function, the register of the variable holds its cell
	lambdas  int
	// JSON and rules
	jsonParse bool              // the program calls parse_json: descriptions of structs name the defaults of fields
	deep      map[string]string // the functions of deepRules, by type string
	later     []func()          // functions to write after those of the program
	// tables and schema (native/rt/table.h)
	tableSyms   map[*StructDecl]string // TableDecl data symbols
	schemaSeen  map[string]bool        // named types already recorded in schemaTypes
	schemaTypes []schemaTypeDef        // TypeDecl entries for ProgramDecl
	// the place that runtime errors report, as gen.go's g.at sets it; none in prelude functions
	pos   Pos
	quiet bool
}

type schemaTypeDef struct{ name, text string }

func nativeLower(p *Program) *native.Module {
	g := &ngen{prog: p, m: &native.Module{Main: "f_main", Init: "init_globals"}, globals: map[*Sym]int64{}, has: map[*Sym]int64{}, fnames: map[*FnDecl]string{}, strs: map[string]string{}, variants: map[string]*Variant{}, deep: map[string]string{}, tableSyms: map[*StructDecl]string{}, schemaSeen: map[string]bool{}}
	g.tg = &gen{prog: p, tuples: map[int]bool{}, helper: map[string]bool{}, imported: map[string]string{}}
	if len(p.Imports) > 0 {
		unsupported("`import go`")
	}
	for _, s := range p.Structs {
		for _, m := range s.Methods {
			g.fnames[m] = methodGo(m)
		}
	}
	for _, e := range p.Enums {
		for _, m := range e.Methods {
			g.fnames[m] = methodGo(m)
		}
		for _, v := range e.Variants {
			if len(v.Fields) == 0 {
				g.variants[variantGo(v)] = v
			}
		}
	}
	var global func(q *LetPat)
	global = func(q *LetPat) {
		if q.Subs == nil && q.Name != "_" {
			g.globals[q.sym] = int64(g.m.BSS)
			g.m.BSS += 8
			if p.early[q.sym] {
				g.has[q.sym] = int64(g.m.BSS)
				g.m.BSS += 8
			}
		}
		for _, s := range q.Subs {
			global(s)
		}
	}
	for _, l := range p.Lets {
		global(l.Pat)
	}
	hasMain := false
	for _, f := range p.Fns {
		g.fnames[f] = "f_" + f.Name
		hasMain = hasMain || f.Name == "main"
	}
	if !hasMain {
		unsupported("a program without `fn main()`")
	}
	g.jsonParse = callsBuiltin(p, "parse_json") || len(p.Routes) > 0 || p.tables() || len(p.Migrates) > 0
	hasSchema := p.tables() || len(p.Migrates) > 0 || len(p.Drops) > 0
	if hasSchema {
		g.reserveTables()
	}
	g.captured = map[*Sym]bool{}
	for _, l := range p.Lets {
		for s := range g.capturedIn(l.X) {
			g.captured[s] = true
		}
	}
	for _, f := range p.Files {
		g.m.Files = append(g.m.Files, f.Name)
	}
	g.start("init_globals", nil, tyVoid)
	g.f.Where = "initGlobals"
	if hasSchema && !p.testing {
		ip := native.NewIns(native.OpAddr)
		ip.Dst, ip.Sym = g.f.NewReg(native.I), "program_tables"
		g.emit(ip)
		g.rt("tables_init", nil, ip.Dst)
	}
	for _, l := range p.Lets {
		g.at(l.pos)
		g.assignPat(l.Pat, g.expr(l.X), true)
		eachName(l.Pat, func(s *Sym) {
			if off, ok := g.has[s]; ok {
				g.storeGlobal(off, g.konst(1))
			}
		})
	}
	g.at(Pos{})
	g.finish()
	for _, f := range p.Fns {
		g.function(g.fnames[f], f)
	}
	for _, s := range p.Structs {
		for _, m := range s.Methods {
			g.function(g.fnames[m], m)
		}
	}
	for _, e := range p.Enums {
		for _, m := range e.Methods {
			g.function(g.fnames[m], m)
		}
	}
	routes := g.routes()
	g.m.DataSym["routes"] = g.m.DataSym[routes] // what serve() passes to web_serve
	everys := g.everys()
	g.m.DataSym["everys"] = g.m.DataSym[everys]
	if hasSchema {
		pt := g.tables()
		g.m.DataSym["program_tables"] = g.m.DataSym[pt]
	}
	if p.testing {
		g.lowerTests(hasSchema)
	}
	for len(g.later) > 0 {
		f := g.later[0]
		g.later = g.later[1:]
		f()
	}
	return g.m
}

// callsBuiltin reports whether the program calls the built-in function of this name.
func callsBuiltin(p *Program, name string) bool {
	found := false
	look := func(v any) {
		visit(v, func(n any) bool {
			if c, ok := n.(*Call); ok {
				if id, ok := c.Fn.(*Ident); ok && id.Sym == nil && id.Name == name {
					found = true
				}
			}
			return !found
		})
	}
	for _, f := range p.Fns {
		look(f.Body)
	}
	visitMethods(p, func(f *FnDecl) { look(f.Body) })
	for _, l := range p.Lets {
		look(l.X)
	}
	for _, r := range p.Routes {
		look(r.Body)
	}
	for _, t := range p.Tests {
		look(t.Body)
	}
	for _, d := range p.Everys {
		look(d.X)
		look(d.Body)
	}
	for _, s := range p.Structs {
		for _, f := range s.Fields {
			if f.Def != nil {
				look(f.Def)
			}
		}
	}
	return found
}

// --- emitting ---

// enter continues in block b, which comes next in the code.
func (g *ngen) enter(b *native.Block) {
	g.f.Place(b)
	g.b = b
}

func (g *ngen) emit(i native.Ins) {
	if g.b.Done() {
		g.enter(g.f.NewBlock()) // code after return or break: kept, never reached
	}
	if !g.quiet && g.pos.Line > 0 {
		i.Line, i.File = int32(g.pos.Line), int32(g.pos.File)
	}
	g.b.Ins = append(g.b.Ins, i)
}

// at is gen.go's g.at: what is emitted from here on belongs to the line of p.
func (g *ngen) at(p Pos) { g.pos = p }

// where is the name rt.go's trace gives a function of the Go build: f_name, m_Type_name and
// initGlobals with their prefix cut off; a function value has the name of the function it is in.
func where(goName string) string {
	if i := strings.IndexByte(goName, '_'); i >= 0 && i < 3 {
		return goName[i+1:]
	}
	return goName
}

func cls(t *Type) native.Class {
	if prune(t).K == kFloat {
		return native.F
	}
	return native.I
}

func (g *ngen) reg(t *Type) native.Reg { return g.f.NewReg(cls(t)) }

func (g *ngen) op(op native.Op, c native.Class, a, b native.Reg) native.Reg {
	i := native.NewIns(op)
	i.Dst, i.A, i.B = g.f.NewReg(c), a, b
	g.emit(i)
	return i.Dst
}

func (g *ngen) opi(op native.Op, a native.Reg, imm int64) native.Reg {
	i := native.NewIns(op)
	i.Dst, i.A, i.Imm = g.f.NewReg(native.I), a, imm
	g.emit(i)
	return i.Dst
}

func (g *ngen) konst(v int64) native.Reg {
	i := native.NewIns(native.OpConst)
	i.Dst, i.Imm = g.f.NewReg(native.I), v
	g.emit(i)
	return i.Dst
}

func (g *ngen) fconst(v float64) native.Reg {
	i := native.NewIns(native.OpFConst)
	i.Dst, i.Imm = g.f.NewReg(native.F), int64(math.Float64bits(v))
	g.emit(i)
	return i.Dst
}

func (g *ngen) mov(dst, src native.Reg) {
	if dst == src {
		return
	}
	i := native.NewIns(native.OpMov)
	i.Dst, i.A = dst, src
	g.emit(i)
}

func (g *ngen) set(c native.Cond, float bool, a, b native.Reg) native.Reg {
	i := native.NewIns(native.OpSet)
	if float {
		i.Op = native.OpFSet
	}
	i.Dst, i.A, i.B, i.Cond = g.f.NewReg(native.I), a, b, c
	g.emit(i)
	return i.Dst
}

// call calls a function of the runtime or of the program. ret is nil when the result is not wanted.
func (g *ngen) call(sym string, ret *Type, args ...native.Reg) native.Reg {
	i := native.NewIns(native.OpCall)
	i.Sym, i.Args = sym, args
	if ret != nil && prune(ret).K != kVoid && prune(ret).K != kNever {
		i.Dst = g.reg(ret)
	}
	g.emit(i)
	return i.Dst
}

// rt calls a runtime function and refuses the program if the runtime does not have it yet.
func (g *ngen) rt(name string, ret *Type, args ...native.Reg) native.Reg {
	sym := strings.ReplaceAll(name, ".", "_")
	if !native.HasRuntime(sym) {
		unsupported("`%s`", name)
	}
	return g.call(sym, ret, args...)
}

func (g *ngen) dead() {
	g.emit(native.NewIns(native.OpDead))
}

func (g *ngen) jmp(to *native.Block) {
	if g.b.Done() {
		return
	}
	i := native.NewIns(native.OpJmp)
	i.T = to
	g.emit(i)
}

// br ends the block: to t if a is not zero, else to e.
func (g *ngen) br(a native.Reg, t, e *native.Block) {
	i := native.NewIns(native.OpBr)
	i.A, i.Cond, i.T, i.E = a, native.NE, t, e
	g.emit(i)
}

func (g *ngen) brc(c native.Cond, a, b native.Reg, imm int64, t, e *native.Block) {
	i := native.NewIns(native.OpBr)
	i.A, i.B, i.Imm, i.Cond, i.T, i.E = a, b, imm, c, t, e
	g.emit(i)
}

// str returns the address of a string constant: a Str header followed by the bytes.
func (g *ngen) str(s string) native.Reg {
	i := native.NewIns(native.OpAddr)
	i.Dst, i.Sym = g.f.NewReg(native.I), g.strData(s)
	g.emit(i)
	return i.Dst
}

// strData returns the symbol of a string constant.
func (g *ngen) strData(s string) string {
	sym, ok := g.strs[s]
	if !ok {
		b := make([]byte, 16, 16+len(s))
		binary.LittleEndian.PutUint64(b, uint64(len(s)))
		b = append(b, s...)
		sym = g.m.AddData(b)
		g.m.DataRel = append(g.m.DataRel, native.DataRel{Off: g.m.DataSym[sym] + 8, Sym: sym, Add: 16})
		g.strs[s] = sym
	}
	return sym
}

// --- functions and statements ---

func (g *ngen) start(name string, params []*Param, ret *Type) {
	g.f = &native.Func{Name: name}
	g.m.Funcs = append(g.m.Funcs, g.f)
	g.enter(g.f.NewBlock())
	g.vars, g.isVar, g.raw, g.cell = map[*Sym]native.Reg{}, map[native.Reg]bool{}, map[*Raw]nval{}, map[*Sym]bool{}
	g.loops, g.tries, g.ret = nil, nil, prune(ret)
	for _, q := range params {
		r := g.reg(q.t)
		g.f.Params = append(g.f.Params, r)
		g.vars[q.sym], g.isVar[r] = r, true
	}
}

// boxParams moves the parameters that a function value uses into cells.
func (g *ngen) boxParams(syms []*Sym) {
	for _, s := range syms {
		if g.captured[s] {
			r := g.vars[s]
			delete(g.vars, s)
			g.declare(s, s.t, r)
		}
	}
}

// declare makes a variable and gives it its first value (NoReg: none yet).
func (g *ngen) declare(sym *Sym, t *Type, v native.Reg) {
	if g.captured[sym] {
		c := g.rt("rt_alloc", tyInt, g.konst(8), g.konst(0))
		g.vars[sym], g.cell[sym] = c, true
		if v != native.NoReg {
			g.store(c, 0, v)
		}
		return
	}
	r, ok := g.vars[sym]
	if !ok {
		r = g.reg(t)
		g.vars[sym], g.isVar[r] = r, true
	}
	if v != native.NoReg {
		g.mov(r, v)
	}
}

// setVar assigns to a local variable.
func (g *ngen) setVar(sym *Sym, v native.Reg) {
	if g.cell[sym] {
		g.store(g.vars[sym], 0, v)
		return
	}
	g.mov(g.vars[sym], v)
}

func (g *ngen) finish() {
	if g.b.Done() {
		return
	}
	if g.ret.K == kVoid {
		g.emit(native.NewIns(native.OpRet))
		return
	}
	g.rt("rt_unreachable", nil)
	g.dead()
}

func (g *ngen) function(name string, f *FnDecl) {
	params := f.Params
	if f.Self {
		params = append([]*Param{{Name: "self", sym: f.sym, t: f.owner}}, params...)
	}
	g.captured = g.capturedIn(f.Body)
	g.start(name, params, f.t.Ret)
	g.quiet = f.Prelude // its lines are not lines of the program
	if !f.Prelude {
		g.f.Where = where(name)
	}
	g.at(f.Pos)
	defer func() { g.quiet, g.pos = false, Pos{} }()
	g.noRegsIfTry(f.Body)
	var syms []*Sym
	for _, q := range params {
		syms = append(syms, q.sym)
	}
	g.boxParams(syms)
	g.block(f.Body, native.NoReg)
	g.finish()
}

// block translates the statements; a value block stores its last expression in target.
func (g *ngen) block(b *Block, target native.Reg) {
	outer := g.pos
	defer g.at(outer) // what follows the block belongs to the statement around it
	for i, s := range b.Stmts {
		if b.val && i == len(b.Stmts)-1 {
			g.at(s.SP())
			v := g.expr(s.(*ExprStmt).X)
			if v.r != native.NoReg && target != native.NoReg {
				g.mov(target, v.r)
			}
			return
		}
		g.stmt(s)
	}
}

func (g *ngen) stmt(s Stmt) {
	g.at(s.SP())
	switch s := s.(type) {
	case *LetStmt:
		g.assignPat(s.Pat, g.expr(s.X), true)
	case *AssignStmt:
		g.assign(s)
	case *ExprStmt:
		g.expr(s.X)
	case *WhileStmt:
		head, body, after := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
		g.jmp(head)
		g.enter(head)
		g.br(g.expr(s.Cond).r, body, after)
		g.enter(body)
		g.loops = append(g.loops, &nloop{after, head, len(g.tries)})
		g.block(s.Body, native.NoReg)
		g.loops = g.loops[:len(g.loops)-1]
		g.jmp(head)
		g.enter(after)
	case *ForStmt:
		g.loop(s.In, s.Pat, func() { g.block(s.Body, native.NoReg) })
	case *ReturnStmt:
		var v nval
		if s.X != nil {
			v = g.expr(s.X)
		}
		if len(g.tries) > 0 {
			g.leaveTries(0)
		}
		i := native.NewIns(native.OpRet)
		if g.ret.K != kVoid && v.r != native.NoReg {
			i.A = v.r
		} else if g.ret.K != kVoid { // return fail(...)
			g.rt("rt_unreachable", nil)
			i.Op = native.OpDead
		}
		g.emit(i)
	case *BreakStmt, *ContinueStmt:
		l := g.loops[len(g.loops)-1]
		if len(g.tries) > l.tries {
			g.leaveTries(l.tries)
		}
		if _, ok := s.(*BreakStmt); ok {
			g.jmp(l.brk)
		} else {
			g.jmp(l.cont)
		}
		g.enter(g.f.NewBlock())
	case *TryStmt:
		g.try(s)
	case *BlockStmt:
		g.block(s.B, native.NoReg)
	case *FnStmt:
		g.fnStmt(s.F)
	case *AssertStmt:
		if s.own {
			g.stmt(s.Call)
		} else {
			g.nativeAssert(s)
		}
	default:
		unsupported("%T", s)
	}
}

const tryFrameWords = 22

// leaveTries ends the try statements deeper than depth, before a jump out of them.
func (g *ngen) leaveTries(depth int) {
	i := native.NewIns(native.OpFrame)
	i.Dst, i.Imm = g.f.NewReg(native.I), g.tries[depth]
	g.emit(i)
	g.rt("rt_try_leave", nil, i.Dst)
}

func (g *ngen) try(s *TryStmt) {
	var savedChanging native.Reg
	if g.prog.tables() {
		savedChanging = g.rt("tables_changing", tyInt)
	}
	at := int64(g.f.FrameWords)
	g.f.FrameWords += tryFrameWords
	i := native.NewIns(native.OpFrame)
	i.Dst, i.Imm = g.f.NewReg(native.I), at
	g.emit(i)
	msg := g.rt("rt_try_enter", tyStr, i.Dst)
	body, catch, after := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
	g.br(msg, catch, body)
	g.enter(body)
	g.tries = append(g.tries, at)
	g.block(s.Body, native.NoReg)
	if !g.b.Done() {
		g.leaveTries(len(g.tries) - 1)
	}
	g.tries = g.tries[:len(g.tries)-1]
	g.jmp(after)
	g.enter(catch)
	if g.prog.tables() {
		g.rt("table_give_up", nil, savedChanging)
	}
	if s.sym != nil {
		g.declare(s.sym, tyStr, msg)
	}
	g.block(s.Catch, native.NoReg)
	g.jmp(after)
	g.enter(after)
}

// loop translates a loop over e that binds pat for each element.
func (g *ngen) loop(e Expr, pat *LetPat, body func()) {
	c, _ := e.(*Call)
	if c == nil || !c.rng {
		g.loopData(e, pat, body)
		return
	}
	a := g.operands(c.argv...)
	var lo, hi, step native.Reg
	stepConst, isConst := int64(1), true
	switch len(a) {
	case 1:
		lo, hi = g.konst(0), a[0].r
	case 2:
		lo, hi = a[0].r, a[1].r
	default:
		lo, hi, step = a[0].r, a[1].r, a[2].r
		l, ok := c.argv[2].(*IntLit)
		if isConst = ok && l.V.IsInt64() && l.V.Sign() != 0; isConst {
			stepConst = l.V.Int64()
		}
	}
	i, end := g.f.NewReg(native.I), g.f.NewReg(native.I)
	g.mov(i, lo)
	head, bodyB, next, after := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
	// A step of 1 or -1 stops at hi before i could pass the largest or the smallest int. Any other
	// step counts the numbers first, as rangeOf in the Go runtime (native/rt/list.c, rangeCount): the
	// range then ends next to the largest and the smallest int too.
	counted := !isConst || stepConst != 1 && stepConst != -1
	if counted {
		if isConst {
			step = g.konst(stepConst)
		}
		g.mov(end, g.rt("rangeCount", tyInt, lo, hi, step))
		st := g.f.NewReg(native.I)
		g.mov(st, step)
		step = st
	} else {
		g.mov(end, hi)
	}
	g.jmp(head)
	g.enter(head)
	switch {
	case counted:
		g.brc(native.NE, end, native.NoReg, 0, bodyB, after)
	case stepConst > 0:
		g.brc(native.LT, i, end, 0, bodyB, after)
	default:
		g.brc(native.GT, i, end, 0, bodyB, after)
	}
	g.enter(bodyB)
	g.assignPat(pat, nval{i, tyInt}, true)
	g.loops = append(g.loops, &nloop{after, next, len(g.tries)})
	body()
	g.loops = g.loops[:len(g.loops)-1]
	g.jmp(next)
	g.enter(next)
	ins := native.NewIns(native.OpAdd) // wraps like Go's i += step, past the last number only
	ins.Dst, ins.A = i, i
	if counted {
		ins.B = step
		g.emit(ins)
		dec := native.NewIns(native.OpAdd)
		dec.Dst, dec.A, dec.Imm = end, end, -1
		g.emit(dec)
	} else {
		ins.Imm = stepConst
		g.emit(ins)
	}
	g.jmp(head)
	g.enter(after)
}

// assignPat stores a value in the names of a pattern, declaring them if asked.
func (g *ngen) assignPat(p *LetPat, v nval, declare bool) {
	if p.Subs != nil {
		g.unpack(p, v, declare)
		return
	}
	if p.Name == "_" {
		return
	}
	if off, ok := g.globals[p.sym]; ok {
		if v.r != native.NoReg {
			g.storeGlobal(off, v.r)
		}
		return
	}
	if declare {
		g.declare(p.sym, p.t, v.r) // v.r is NoReg for let x = fail(...)
	} else if v.r != native.NoReg {
		g.setVar(p.sym, v.r)
	}
}

// hasValue checks the use of a global that a first value above it may reach through a function value
// (prog.early; hasValue in the Go runtime).
func (g *ngen) hasValue(s *Sym) {
	off, ok := g.has[s]
	if !ok {
		return
	}
	i := native.NewIns(native.OpLoadG)
	i.Dst, i.Sym, i.Imm = g.f.NewReg(native.I), "bss", off
	g.emit(i)
	no, yes := g.f.NewBlock(), g.f.NewBlock()
	g.brc(native.EQ, i.Dst, native.NoReg, 0, no, yes)
	g.enter(no)
	g.rt("fail", nil, g.str("the global `"+s.Name+"` is used before it has its first value"))
	g.dead()
	g.enter(yes)
}

func (g *ngen) storeGlobal(off int64, v native.Reg) {
	i := native.NewIns(native.OpStoreG)
	i.A, i.Sym, i.Imm = v, "bss", off
	g.emit(i)
}

func (g *ngen) assign(s *AssignStmt) {
	if s.Op == "=" && endsIn(s.X) { // x, y = fail(...): only the value runs, as in gen.assign
		g.expr(bare(s.X))
		return
	}
	if len(s.Targets) != 1 {
		g.assignMany(s)
		return
	}
	id, ok := s.Targets[0].(*Ident)
	if !ok {
		g.assignPlace(s)
		return
	}
	if s.Op != "=" {
		raw := s.bin.L
		for {
			if cv, ok := raw.(*Conv); ok {
				raw = cv.X
				continue
			}
			break
		}
		r, ok := raw.(*Raw)
		if !ok { // int * list puts the list first
			if r, ok = s.bin.R.(*Raw); !ok {
				unsupported("this assignment with an operator")
			}
		}
		cur := g.expr(id)
		if k := prune(r.t).K; s.Op == "+" && k == kList { // xs += ys changes the list itself
			g.rt("list_extend", nil, cur.r, g.expr(s.bin.R).r)
			return
		} else if s.Op == "|" && k == kSet {
			g.rt("map_update", nil, cur.r, g.expr(s.bin.R).r)
			return
		}
		if g.isVar[cur.r] { // the old value, even if the right side changes the variable
			t := g.reg(cur.t)
			g.mov(t, cur.r)
			cur.r = t
		}
		g.raw[r] = nval{cur.r, r.t}
		if ot := prune(id.Type()); ot.K == kOpt { // x += 1 for an optional x: the value inside, and an optional again
			g.raw[r] = g.unwrap(nval{cur.r, ot})
			if v := g.expr(s.X); v.r != native.NoReg {
				g.place(id).set(nval{g.wrapOpt(v), ot})
			}
			return
		}
	}
	v := g.expr(s.X)
	if id.Sym == nil { // _
		return
	}
	if v.r == native.NoReg {
		return
	}
	if off, ok := g.globals[id.Sym]; ok {
		g.hasValue(id.Sym) // as gen.place: also a global that is assigned
		g.storeGlobal(off, v.r)
		return
	}
	g.setVar(id.Sym, v.r)
}

// --- expressions ---

// operands evaluates expressions in order. A variable read by an earlier operand is copied if a
// later operand could assign it.
func (g *ngen) operands(xs ...Expr) []nval {
	out := make([]nval, len(xs))
	for i, x := range xs {
		out[i] = g.expr(x)
		if out[i].r == native.NoReg && prune(x.Type()).K == kNever { // print(fail("x")): what follows never runs
			out[i] = nval{g.konst(0), tyInt}
		}
		if i+1 < len(xs) && g.isVar[out[i].r] && assigns(xs[i+1:]) {
			t := g.reg(out[i].t)
			g.mov(t, out[i].r)
			out[i].r = t
		}
	}
	return out
}

// assigns reports whether evaluating one of the expressions may assign a local variable.
func assigns(xs []Expr) bool {
	found := false
	for _, x := range xs {
		visit(x, func(n any) bool {
			switch n.(type) {
			case *AssignStmt, *LetStmt, *ForStmt:
				found = true
			}
			return !found
		})
	}
	return found
}

// goConst reports whether the value of a float expression is known when the program is compiled,
// and what it is. gen.go writes an expression of literals whose value constFloat computes to inf,
// NaN or -0.0 as a call that gives exactly that value (math.Inf, math.Copysign); other expressions
// of literals, conversions of int literals (float(5)) and math.Pi become Go constant expressions,
// which Go folds itself: rounded like float64 at every step, and without a negative zero. An operation
// that constFloat does not compute (on float(7) or pi) is written as fneg, fadd, fsub or fmul of the
// Go runtime and done when the program runs, as here.
func goConst(e Expr) (float64, bool) {
	v, k := goConstKind(e)
	return v, k != notConst
}

const (
	notConst  = iota
	goFolded  // a Go constant expression
	goExactly // a value that gen.go writes as a call, or an operation on such values
)

func goConstKind(e Expr) (float64, int) {
	fix := func(v float64) float64 { // Go's constants have no negative zero
		if v == 0 {
			return 0
		}
		return v
	}
	isFloat := e.Type() != nil && prune(e.Type()).K == kFloat
	switch e.(type) {
	case *FloatLit, *Unary, *Binary:
		if v, ok := constFloat(e); ok && isFloat && (math.IsInf(v, 0) || math.IsNaN(v) || v == 0 && math.Signbit(v)) {
			return v, goExactly
		}
	}
	switch e := e.(type) {
	case *FloatLit:
		v, err := strconv.ParseFloat(strings.ReplaceAll(e.Text, "_", ""), 64)
		if err != nil {
			return 0, notConst
		}
		return fix(v), goFolded
	case *Ident:
		if e.code == "math.Pi" {
			return math.Pi, goFolded
		}
	case *Conv:
		if l, ok := e.X.(*IntLit); ok && e.Kind == "float" && prune(l.t).K == kInt {
			f, _ := new(big.Float).SetInt(l.V).Float64()
			return f, goFolded
		}
	case *Call: // float(5) is float64(5) in Go, float(x) of a float x is x
		if id, ok := e.Fn.(*Ident); ok && id.Sym == nil && id.Name == "float" && len(e.argv) == 1 && isFloat {
			switch x := e.argv[0]; prune(x.Type()).K {
			case kInt:
				if l, ok := x.(*IntLit); ok {
					f, _ := new(big.Float).SetInt(l.V).Float64()
					return f, goFolded
				}
			case kFloat:
				return goConstKind(x)
			}
		}
	case *Unary:
		if _, ok := constFloat(e); !ok { // -float(0), -pi: gen.go writes fneg(...), computed when the program runs
			return 0, notConst
		}
		if e.Op == "-" && isFloat {
			if v, k := goConstKind(e.X); k == goFolded {
				return fix(-v), goFolded
			} else if k == goExactly {
				return -v, goExactly
			}
		}
	case *Binary:
		if !isFloat || prune(e.L.Type()).K != kFloat || e.Op != "+" && e.Op != "-" && e.Op != "*" {
			return 0, notConst
		}
		if _, ok := constFloat(e); !ok { // 1e308 * float(7), pi * 2.0: fmul(...) and the like in gen.go, IEEE arithmetic when it runs
			return 0, notConst
		}
		l, kl := goConstKind(e.L)
		r, kr := goConstKind(e.R)
		if kl == notConst || kr == notConst {
			return 0, notConst
		}
		var v float64
		switch e.Op {
		case "+":
			v = l + r
		case "-":
			v = l - r
		default:
			v = l * r
		}
		if kl == goFolded && kr == goFolded {
			return fix(v), goFolded
		}
		return v, goExactly // computed when the program runs, from values that are known
	}
	return 0, notConst
}

func (g *ngen) expr(e Expr) nval {
	t := prune(e.Type())
	if t.K == kFloat {
		if v, ok := goConst(e); ok {
			return nval{g.fconst(v), t}
		}
	}
	switch e := e.(type) {
	case *Raw:
		return g.raw[e]
	case *IntLit:
		if t.K == kBig {
			return nval{g.rt("bigLit", tyBig, g.str(e.V.String())), t}
		}
		return nval{g.konst(e.V.Int64()), t}
	case *FloatLit:
		unsupported("the number %s", e.Text)
	case *StrLit:
		return nval{g.str(e.V), t}
	case *BoolLit:
		if e.V {
			return nval{g.konst(1), t}
		}
		return nval{g.konst(0), t}
	case *Ident:
		switch {
		case e.alt != nil:
			return g.expr(e.alt)
		case e.code == "math.Inf(1)":
			return nval{g.fconst(math.Inf(1)), t}
		case g.variants[e.code] != nil:
			return nval{g.variant(g.variants[e.code]), t}
		case g.tableIdent(e) != nil:
			return nval{g.rt("table_list", t, g.tableAddr(g.tableIdent(e))), t}
		case e.code != "":
			unsupported("`%s`", e.Name)
		}
		vt := t
		if e.Unwrap {
			vt = prune(e.Sym.t)
		}
		var v nval
		if off, ok := g.globals[e.Sym]; ok {
			g.hasValue(e.Sym)
			i := native.NewIns(native.OpLoadG)
			i.Dst, i.Sym, i.Imm = g.reg(vt), "bss", off
			g.emit(i)
			v = nval{i.Dst, vt}
		} else if r, ok := g.vars[e.Sym]; ok && g.cell[e.Sym] {
			v = g.load(r, 0, vt)
		} else if ok {
			v = nval{r, vt}
		} else if name, top := g.fnames[e.Sym.fn]; e.Sym.fn != nil && top {
			v = nval{g.fnValue(e.Sym.fn, name), vt} // a function of the program as a value
		} else {
			unsupported("the name `%s` here", e.Name)
		}
		if e.Unwrap {
			return g.unwrap(v)
		}
		return v
	case *Unary:
		x := g.expr(e.X)
		xt := prune(e.X.Type())
		switch {
		case e.Op == "not":
			return nval{g.opi(native.OpXor, x.r, 1), t}
		case xt.K == kBig && e.Op == "~":
			return nval{g.rt("bigNot", t, x.r), t}
		case xt.K == kBig:
			return nval{g.rt("bigNeg", t, x.r), t}
		case e.Op == "~":
			return nval{g.op(native.OpNot, native.I, x.r, native.NoReg), t}
		case xt.K == kInt:
			return nval{g.op(native.OpNegV, native.I, x.r, native.NoReg), t}
		}
		return nval{g.op(native.OpFNeg, native.F, x.r, native.NoReg), t}
	case *Binary:
		return g.binary(e)
	case *Logic:
		res := g.f.NewReg(native.I)
		l := g.expr(e.L)
		g.mov(res, l.r)
		more, done := g.f.NewBlock(), g.f.NewBlock()
		if e.Op == "and" {
			g.br(res, more, done)
		} else {
			g.br(res, done, more)
		}
		g.enter(more)
		if r := g.expr(e.R); r.r != native.NoReg {
			g.mov(res, r.r)
		}
		g.jmp(done)
		g.enter(done)
		return nval{res, t}
	case *Compare:
		return g.compare(e)
	case *Call:
		return g.callExpr(e)
	case *If:
		res := native.NoReg
		if t.K != kVoid && t.K != kNever {
			res = g.reg(t)
		}
		then, els, done := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
		g.br(g.expr(e.Cond).r, then, els)
		g.enter(then)
		g.block(e.Then, res)
		g.jmp(done)
		g.enter(els)
		if e.Else != nil {
			g.block(e.Else, res)
		}
		g.jmp(done)
		g.enter(done)
		return nval{res, t}
	case *Conv:
		if e.Kind == "never" { // fail(...) or exit(...) where a value of any type stands: it never gets there
			g.expr(e.X)
			if cls(t) == native.F {
				return nval{g.fconst(0), t}
			}
			return nval{g.konst(0), t}
		}
		x := g.expr(e.X)
		switch e.Kind {
		case "float":
			return nval{g.op(native.OpIToF, native.F, x.r, native.NoReg), t}
		case "big":
			return nval{g.rt("bigOf", t, x.r), t}
		case "bigfloat":
			return nval{g.rt("bigToFloat", t, x.r), t}
		}
		return g.convData(e, x)
	}
	return g.exprData(e)
}

func nativeWhat(e Expr) string {
	switch e.(type) {
	case *ListLit, *Index, *Slice, *Comp:
		return "lists"
	case *MapLit:
		return "maps"
	case *SetLit:
		return "sets"
	case *TupleLit:
		return "tuples"
	case *FStr:
		return "f-strings"
	case *Lambda:
		return "function values"
	case *Match:
		return "`match`"
	case *Field:
		return "fields"
	case *Coalesce, *Unwrap, *NoneLit:
		return "optional values"
	}
	return fmt.Sprintf("%T", e)
}

func (g *ngen) binary(e *Binary) nval {
	t := prune(e.Type())
	lt := prune(e.L.Type())
	a := g.operands(e.L, e.R)
	l, r := a[0].r, a[1].r
	switch lt.K {
	case kInt:
		switch e.Op {
		case "+":
			return nval{g.op(native.OpAddV, native.I, l, r), t}
		case "-":
			return nval{g.op(native.OpSubV, native.I, l, r), t}
		case "*":
			return nval{g.op(native.OpMulV, native.I, l, r), t}
		case "&":
			return nval{g.op(native.OpAnd, native.I, l, r), t}
		case "|":
			return nval{g.op(native.OpOr, native.I, l, r), t}
		case "^":
			return nval{g.op(native.OpXor, native.I, l, r), t}
		case "//", "%":
			if d, ok := e.R.(*IntLit); ok && d.V.Sign() > 0 && d.V.IsInt64() { // as idivPos and imodPos
				c := d.V.Int64()
				q := g.opi(native.OpSDiv, l, c)
				rem := g.op(native.OpSub, native.I, l, g.opi(native.OpMul, q, c))
				sign := g.opi(native.OpSar, rem, 63) // -1 if the remainder is negative
				if e.Op == "//" {
					return nval{g.op(native.OpAdd, native.I, q, sign), t}
				}
				return nval{g.op(native.OpAdd, native.I, rem, g.opi(native.OpAnd, sign, c)), t}
			}
			return nval{g.rt(map[string]string{"//": "idiv", "%": "imod"}[e.Op], t, l, r), t}
		case "**":
			return nval{g.rt("ipow", t, l, r), t}
		case "<<":
			return nval{g.rt("ishl", t, l, r), t}
		case ">>":
			return nval{g.rt("ishr", t, l, r), t}
		}
	case kBig:
		fn := map[string]string{"+": "bigAdd", "-": "bigSub", "*": "bigMul", "//": "bigDiv", "%": "bigMod", "**": "bigPow", "<<": "bigShl", ">>": "bigShr", "&": "bigAnd", "|": "bigOr", "^": "bigXor"}[e.Op]
		return nval{g.rt(fn, t, l, r), t}
	case kFloat:
		switch e.Op {
		case "+":
			return nval{g.op(native.OpFAdd, native.F, l, r), t}
		case "-":
			return nval{g.op(native.OpFSub, native.F, l, r), t}
		case "*":
			return nval{g.op(native.OpFMul, native.F, l, r), t}
		}
		return nval{g.rt(map[string]string{"/": "fdiv", "//": "ffloorDiv", "%": "fmod", "**": "fpow"}[e.Op], t, l, r), t}
	case kBool: // & and | compute both sides, as the Go build's both() and either()
		op := map[string]native.Op{"&": native.OpAnd, "|": native.OpOr, "^": native.OpXor}[e.Op]
		return nval{g.op(op, native.I, l, r), t}
	case kStr:
		if e.Op == "+" {
			return nval{g.rt("strCat", t, l, r), t}
		}
		return nval{g.rt("strRepeat", t, l, r), t}
	case kList:
		if e.Op == "+" {
			return nval{g.rt("listConcat", t, l, r), t}
		}
		return nval{g.rt("listRepeat", t, l, r), t}
	case kSet:
		return nval{g.rt(map[string]string{"|": "set_union", "&": "set_intersection", "-": "set_difference", "^": "set_symmetric"}[e.Op], t, l, r), t}
	}
	unsupported("`%s` on %s", e.Op, lt)
	panic("unreachable")
}

var condOf = map[string]native.Cond{"==": native.EQ, "!=": native.NE, "<": native.LT, "<=": native.LE, ">": native.GT, ">=": native.GE}

// compare translates a chain a < b < c as Python does: c is evaluated only if a < b holds.
func (g *ngen) compare(e *Compare) nval {
	if len(e.Ops) == 1 {
		if c, ok := condOf[e.Ops[0]]; ok && e.ts[0] != nil && prune(e.ts[0]).K == kStr && oneByteExpr(e.Xs[0]) && oneByteExpr(e.Xs[1]) {
			l := g.byteOf(e.Xs[0]) // s[i] == "a" compares bytes, without making strings
			if g.isVar[l] && assigns(e.Xs[1:]) {
				t := g.f.NewReg(native.I)
				g.mov(t, l)
				l = t
			}
			return nval{g.set(c, false, l, g.byteOf(e.Xs[1])), tyBool}
		}
		a := g.operands(e.Xs...)
		return nval{g.compare1(e, 0, e.Ops[0], a[0], a[1]), tyBool}
	}
	hold := func(v nval, rest []Expr) nval {
		if g.isVar[v.r] && assigns(rest) {
			t := g.reg(v.t)
			g.mov(t, v.r)
			v.r = t
		}
		return v
	}
	res := g.f.NewReg(native.I)
	done := g.f.NewBlock()
	prev := hold(g.expr(e.Xs[0]), e.Xs[1:])
	for i, op := range e.Ops {
		cur := hold(g.expr(e.Xs[i+1]), e.Xs[i+2:])
		g.mov(res, g.compare1(e, i, op, prev, cur))
		if i+1 < len(e.Ops) {
			next := g.f.NewBlock()
			g.br(res, next, done)
			g.enter(next)
		}
		prev = cur
	}
	g.jmp(done)
	g.enter(done)
	return nval{res, tyBool}
}

func (g *ngen) compare1(e *Compare, i int, op string, l, r nval) native.Reg {
	if op == "in" || op == "not in" {
		return g.inData(e, i, op, l, r)
	}
	if isNone(e.Xs[i]) || isNone(e.Xs[i+1]) { // x == none asks whether there is a value
		x, xv := e.Xs[i], l
		if isNone(x) {
			x, xv = e.Xs[i+1], r
		}
		yes := int64(0)
		if op == "==" {
			yes = 1
		}
		if isNone(x) {
			return g.konst(yes)
		}
		if prune(x.Type()).K != kOpt {
			return g.konst(1 - yes)
		}
		ins := native.NewIns(native.OpSet)
		ins.Dst, ins.A, ins.Cond = g.f.NewReg(native.I), xv.r, native.NE
		if op == "==" {
			ins.Cond = native.EQ
		}
		g.emit(ins)
		return ins.Dst
	}
	t := prune(e.ts[i])
	c := condOf[op]
	switch t.K {
	case kInt, kBool:
		return g.set(c, false, l.r, r.r)
	case kFloat:
		return g.set(c, true, l.r, r.r)
	case kStr:
		if op == "==" || op == "!=" {
			eq := g.rt("strEq", tyBool, l.r, r.r)
			if op == "!=" {
				return g.opi(native.OpXor, eq, 1)
			}
			return eq
		}
		return g.set(c, false, g.rt("strCmp", tyInt, l.r, r.r), g.konst(0))
	case kBig:
		return g.set(c, false, g.rt("cmpBig", tyInt, l.r, r.r), g.konst(0))
	}
	if op == "==" || op == "!=" {
		if direct(t) && t.K != kTuple { // the same object, or the same enum value
			return g.set(c, false, l.r, r.r)
		}
		eq := g.rt("rt_eq", tyBool, g.desc(t), g.word(l), g.word(r))
		if op == "!=" {
			return g.opi(native.OpXor, eq, 1)
		}
		return eq
	}
	return g.set(c, false, g.rt("rt_cmp", tyInt, g.desc(t), g.word(l), g.word(r)), g.konst(0))
}

// --- calls ---

func (g *ngen) callExpr(e *Call) nval {
	if e.rowField != nil {
		return g.inRowCall(e)
	}
	t := prune(e.Type())
	args := func() []native.Reg {
		a := g.operands(e.argv...)
		regs := make([]native.Reg, len(a))
		for i := range a {
			regs[i] = a[i].r
		}
		return regs
	}
	if e.method != nil { // a method of the program; the receiver is the first argument
		return nval{g.call(g.fnames[e.method], e.method.t.Ret, args()...), t}
	}
	if e.isLen && len(e.argv) == 1 {
		if s := g.tableIdent(e.argv[0]); s != nil {
			return nval{g.rt("table_count", tyInt, g.tableAddr(s), g.konst(0), g.konst(0)), tyInt}
		}
	}
	if len(e.argv) > 0 && e.argv[0] == e.Fn { // a function value
		a := g.operands(e.argv...)
		return g.callValue(a[0].r, a[1:], t)
	}
	id, _ := e.Fn.(*Ident)
	if id != nil && id.Sym == nil && id.Name == "parse_json" { // also into a struct: not its constructor
		g.jsonType(t, map[string]bool{}) // native/rt/json.c reads JSON by the description of the type
		x := g.expr(e.argv[0])
		return g.unword(g.rt("json_parse", tyInt, x.r, g.desc(t)), t)
	}
	if id != nil && id.Sym == nil && id.Name == "serve" { // serve_(port, data, max_body, host) and the routes + everys
		a := g.operands(e.argv...)
		ir := native.NewIns(native.OpAddr)
		ir.Dst, ir.Sym = g.f.NewReg(native.I), "routes"
		g.emit(ir)
		ie := native.NewIns(native.OpAddr)
		ie.Dst, ie.Sym = g.f.NewReg(native.I), "everys"
		g.emit(ie)
		g.rt("web_serve", nil, a[0].r, a[1].r, a[2].r, a[3].r, ir.Dst, ie.Dst)
		return nval{native.NoReg, tyVoid}
	}
	if id != nil && id.Sym == nil && id.Name == "__fetch" { // native/rt/fetch.h; the result is a Response as it stands
		a := g.operands(e.argv...)
		g.m.UseTLS()
		i := native.NewIns(native.OpAddr)
		i.Dst, i.Sym = g.f.NewReg(native.I), "$tls"
		g.emit(i)
		g.rt("rt_tls_link", nil, i.Dst)
		return nval{g.rt("fetch_", t, a[0].r, a[1].r, a[2].r, a[3].r, a[4].r), t}
	}
	if id != nil && id.Sym == nil && id.Name == "call" {
		return g.callRoute(e)
	}
	if id != nil && id.Sym == nil && id.Name == "send" {
		data := g.expr(e.argv[0])
		dt := prune(e.argv[0].Type())
		dataReg := data.r
		if dt.K != kStr && dt.K != kHtml {
			dataReg = g.rt("json_write", tyStr, g.desc(dt), g.word(data), g.konst(0))
		} else if g.isVar[dataReg] {
			tmp := g.f.NewReg(native.I)
			g.mov(tmp, dataReg)
			dataReg = tmp
		}
		ev := g.expr(e.argv[1])
		g.rt("send_", nil, dataReg, ev.r)
		return nval{native.NoReg, tyVoid}
	}
	if id != nil && id.Sym == nil && id.Name == "to_json" {
		a := g.operands(e.argv...)
		indent := g.konst(0)
		if len(a) > 1 {
			indent = a[1].r
		}
		return nval{g.rt("json_write", tyStr, g.desc(e.argv[0].Type()), g.word(a[0]), indent), t}
	}
	switch {
	case id != nil && id.Sym != nil && id.Sym.fn != nil:
		if name, top := g.fnames[id.Sym.fn]; top {
			return nval{g.call(name, id.Sym.fn.t.Ret, args()...), t}
		}
		a := g.operands(e.argv...) // a function declared inside a function
		return g.callValue(g.expr(id).r, a, t)
	case id != nil && id.Sym == nil && isBuiltin(id.Name) && g.variantOf(e) == nil && !(t.K == kStruct && t.Struct.Name == id.Name):
		// (max(points, key=...) is a struct too, but not made by a constructor)
		switch id.Name {
		case "print", "eprint":
			return g.print(e, id.Name)
		case "str":
			a := g.expr(e.argv[0])
			return nval{g.toStr(a), t}
		case "list", "set":
			if len(e.argv) == 0 {
				return g.emptyOf(t)
			}
		}
		return g.template(e, id.Name)
	}
	if v := g.variantOf(e); v != nil { // Circle(2.0) or Shape.Circle(2.0)
		a := args()
		p := g.rt("rt_alloc", t, g.konst(int64(8*(1+len(a)))), g.konst(0))
		g.store(p, 0, g.konst(int64(variantIndex(v))))
		for i, r := range a {
			g.store(p, int64(8*(i+1)), r)
		}
		return nval{p, t}
	}
	if _, isField := e.Fn.(*Field); !isField && t.K == kStruct { // Point(1, 2)
		a := args()
		all := true
		for _, f := range t.Struct.Fields {
			all = all && scalar(f.t)
		}
		n := int64(8 * len(a))
		if n == 0 {
			n = 8
		}
		p := g.rt("rt_alloc", t, g.konst(n), g.konst(kindOf(all)))
		for i, r := range a {
			g.store(p, int64(8*i), r)
		}
		return nval{p, t}
	}
	if f, ok := e.Fn.(*Field); ok {
		if id, ok := f.X.(*Ident); ok && id.Sym == nil {
			if s := g.tableByName(id.Name); s != nil {
				return g.tableCall(e, f, s)
			}
		}
		if xt := f.X.Type(); xt != nil {
			if s := tableOf(xt); s != nil && f.Name == "delete" {
				r := g.expr(e.argv[0]).r
				g.rt("table_delete", nil, g.tableAddr(s), r)
				return nval{native.NoReg, tyVoid}
			}
			if prune(xt).K == kPartial { // body.has(...), body.apply(...)
				return g.partialCall(e, f)
			}
		}
		return g.template(e, f.Name)
	}
	unsupported("this call")
	panic("unreachable")
}

// toStr converts a value to text the way print does (gen.str).
func (g *ngen) toStr(v nval) native.Reg {
	switch prune(v.t).K {
	case kStr, kHtml:
		return v.r
	case kInt:
		return g.rt("showInt", tyStr, v.r)
	case kFloat:
		return g.rt("showFloat", tyStr, v.r)
	case kBool:
		return g.rt("showBool", tyStr, v.r)
	case kBig:
		return g.rt("showBig", tyStr, v.r)
	}
	if t := prune(v.t); t.K == kOpt && t.elem().K == kStr {
		return g.rt("rt_show_optstr", tyStr, v.r)
	} else if t.K == kStruct || t.K == kEnum {
		for _, m := range methodsOf(t) { // fn str(self) -> str decides how a value is printed
			if m.Name == "str" && m.Self && len(m.Params) == 0 && prune(m.t.Ret).K == kStr {
				return g.call(g.fnames[m], tyStr, v.r)
			}
		}
	}
	return g.rt("rt_show", tyStr, g.desc(v.t), g.word(v))
}

func (g *ngen) print(e *Call, name string) nval {
	n := len(e.argv) - 2
	// the arguments, then sep and end in the order they are written: builtins.go puts end before sep in argv then
	a := g.operands(e.argv...)
	if len(e.Named) > 0 && e.Named[0].Name == "end" {
		a[n], a[n+1] = a[n+1], a[n]
	}
	for i := 0; i < n; i++ { // texts are made before anything is written, as in the Go runtime
		if k := prune(a[i].t).K; name == "eprint" || k != kStr && k != kInt && k != kFloat && k != kBool {
			a[i] = nval{g.toStr(a[i]), tyStr}
		}
	}
	if name == "eprint" {
		for i := 0; i < n; i++ {
			if i > 0 {
				g.rt("rt_err_str", nil, a[n].r)
			}
			g.rt("rt_err_str", nil, a[i].r)
		}
		g.rt("rt_err_str", nil, a[n+1].r)
		return nval{native.NoReg, tyVoid}
	}
	for i := 0; i < n; i++ {
		if i > 0 {
			g.rt("rt_out_str", nil, a[n].r)
		}
		fn := map[Kind]string{kStr: "rt_out_str", kInt: "rt_out_int", kFloat: "rt_out_float", kBool: "rt_out_bool"}[prune(a[i].t).K]
		g.rt(fn, nil, a[i].r)
	}
	g.rt("rt_out_str", nil, a[n+1].r)
	return nval{native.NoReg, tyVoid}
}

// A built-in is defined by the Go code it becomes (builtins.go). The template names the function of
// the runtime, so it is parsed and translated instead of describing every built-in a second time.
type tnode struct {
	kind string // "arg", "call", "op", "int", "float", "str", "sel"
	name string
	i    int
	args []*tnode
}

func (g *ngen) template(e *Call, name string) nval {
	return g.templateWith(e, e.emit, g.operands(e.argv...), name)
}

func (g *ngen) templateWith(e *Call, emitFn func(g *gen, a []string) string, a []nval, name string) (v nval) {
	ph := make([]string, len(e.argv))
	for i := range ph {
		ph[i] = "$" + strconv.Itoa(i)
	}
	code := func() (s string) {
		defer func() {
			if r := recover(); r != nil {
				if _, ok := r.(notYet); ok {
					panic(r)
				}
				unsupported("`%s`", name)
			}
		}()
		if emitFn == nil {
			unsupported("`%s`", name)
		}
		return emitFn(g.tg, ph)
	}()
	p := &tparser{s: code}
	n := p.expr()
	if p.bad || p.i != len(p.s) {
		unsupported("`%s`", name)
	}
	t := prune(e.Type())
	v = g.tnode(n, a, name, t)
	v.t = t
	if t.K == kNever {
		g.dead()
		v.r = native.NoReg
	}
	return v
}

type tparser struct {
	s   string
	i   int
	bad bool
}

func (p *tparser) skip() {
	for p.i < len(p.s) && p.s[p.i] == ' ' {
		p.i++
	}
}

func (p *tparser) expr() *tnode {
	l := p.term()
	for {
		p.skip()
		var op string
		for _, o := range []string{"!=", "==", ">=", "<=", "+", "-", "*", "/", ">", "<"} {
			if strings.HasPrefix(p.s[p.i:], o) {
				op = o
				break
			}
		}
		if op == "" || p.bad {
			return l
		}
		p.i += len(op)
		l = &tnode{kind: "op", name: op, args: []*tnode{l, p.term()}}
	}
}

func (p *tparser) term() *tnode {
	p.skip()
	if p.i >= len(p.s) {
		p.bad = true
		return &tnode{}
	}
	var n *tnode
	c := p.s[p.i]
	switch {
	case c == '$':
		j := p.i + 1
		for j < len(p.s) && p.s[j] >= '0' && p.s[j] <= '9' {
			j++
		}
		k, _ := strconv.Atoi(p.s[p.i+1 : j])
		n, p.i = &tnode{kind: "arg", i: k}, j
	case c == '(':
		p.i++
		n = p.expr()
		p.skip()
		if p.i >= len(p.s) || p.s[p.i] != ')' {
			p.bad = true
			return n
		}
		p.i++
	case c == '"':
		j := p.i + 1
		for j < len(p.s) && p.s[j] != '"' {
			if p.s[j] == '\\' {
				j++
			}
			j++
		}
		if j >= len(p.s) {
			p.bad = true
			return &tnode{}
		}
		s, err := strconv.Unquote(p.s[p.i : j+1])
		p.bad = p.bad || err != nil
		n, p.i = &tnode{kind: "str", name: s}, j+1
	case c >= '0' && c <= '9':
		j := p.i
		for j < len(p.s) && (p.s[j] >= '0' && p.s[j] <= '9' || p.s[j] == '.') {
			j++
		}
		n = &tnode{kind: "int", name: p.s[p.i:j]}
		if strings.Contains(n.name, ".") {
			n.kind = "float"
		}
		p.i = j
	case c == '-' && p.i+1 < len(p.s) && p.s[p.i+1] >= '0' && p.s[p.i+1] <= '9':
		j := p.i + 1
		for j < len(p.s) && p.s[j] >= '0' && p.s[j] <= '9' {
			j++
		}
		n, p.i = &tnode{kind: "int", name: p.s[p.i:j]}, j
	case isIdent(c):
		j := p.i
		for depth := 0; j < len(p.s) && (isIdent(p.s[j]) || p.s[j] == '.' && j+1 < len(p.s) && isIdent(p.s[j+1]) || p.s[j] == '[' || depth > 0); j++ {
			switch p.s[j] { // eqv[int], cmpTup2[int, string]: the type arguments belong to the name
			case '[':
				depth++
			case ']':
				depth--
			}
		}
		n, p.i = &tnode{kind: "name", name: p.s[p.i:j]}, j
		if p.i < len(p.s) && p.s[p.i] == '(' {
			n.kind = "call"
			n.args = p.args()
		}
	default:
		p.bad = true
		return &tnode{}
	}
	for p.i < len(p.s) && p.s[p.i] == '.' && !p.bad { // $0.len(), $0.ok
		j := p.i + 1
		for j < len(p.s) && isIdent(p.s[j]) {
			j++
		}
		sel := &tnode{kind: "sel", name: p.s[p.i+1 : j], args: []*tnode{n}}
		p.i = j
		if p.i < len(p.s) && p.s[p.i] == '(' {
			sel.kind = "method"
			sel.args = append(sel.args, p.args()...)
		}
		n = sel
	}
	return n
}

func (p *tparser) args() []*tnode {
	p.i++ // (
	var out []*tnode
	for {
		p.skip()
		if p.i < len(p.s) && p.s[p.i] == ')' {
			p.i++
			return out
		}
		out = append(out, p.expr())
		p.skip()
		if p.i < len(p.s) && p.s[p.i] == ',' {
			p.i++
		} else if p.i >= len(p.s) || p.s[p.i] != ')' || p.bad {
			p.bad = true
			return out
		}
	}
}

// floatResult lists the runtime functions that return a float.
var floatResult = map[string]bool{"fsqrt": true, "roundTo": true, "float64": true, "bigToFloat": true, "strToFloat": true, "sumFloat": true, "sumFloatFrom": true, "fdiv": true, "mathResult": true}

func (g *ngen) tnode(n *tnode, a []nval, name string, want *Type) nval {
	switch n.kind {
	case "arg":
		return a[n.i]
	case "int":
		v, _ := strconv.ParseInt(n.name, 10, 64)
		return nval{g.konst(v), tyInt}
	case "float":
		v, _ := strconv.ParseFloat(n.name, 64)
		return nval{g.fconst(v), tyFloat}
	case "str":
		return nval{g.str(n.name), tyStr}
	case "op":
		l, r := g.tnode(n.args[0], a, name, nil), g.tnode(n.args[1], a, name, nil)
		if n.args[1].kind == "int" && prune(l.t).K == kFloat { // ($0 != 0) on a float
			r = nval{g.fconst(0), tyFloat}
		}
		float := prune(l.t).K == kFloat
		if c, ok := condOf[n.name]; ok {
			if prune(l.t).K == kStr && n.args[1].kind == "str" && n.args[1].name == "" { // ($0 != "")
				return nval{g.set(c, false, g.load(l.r, 0, tyInt).r, g.konst(0)), tyBool}
			}
			if k := prune(l.t).K; k != kInt && k != kFloat && k != kBool {
				unsupported("`%s`", name)
			}
			return nval{g.set(c, float, l.r, r.r), tyBool}
		}
		if !float {
			unsupported("`%s`", name)
		}
		op := map[string]native.Op{"+": native.OpFAdd, "-": native.OpFSub, "*": native.OpFMul, "/": native.OpFDiv}[n.name]
		return nval{g.op(op, native.F, l.r, r.r), tyFloat}
	case "method", "sel":
		return g.tmethod(n, a, name)
	case "call":
		if v, ok := g.tcall(n, a, name); ok {
			return v
		}
		var args []nval
		for _, x := range n.args {
			args = append(args, g.tnode(x, a, name, nil))
		}
		regs := make([]native.Reg, len(args))
		for i := range args {
			regs[i] = args[i].r
		}
		one := func(op native.Op, c native.Class, t *Type) nval { return nval{g.op(op, c, regs[0], native.NoReg), t} }
		switch n.name {
		case "float64":
			if prune(args[0].t).K == kFloat {
				return args[0]
			}
			return one(native.OpIToF, native.F, tyFloat)
		case "boolInt":
			return nval{regs[0], tyInt}
		case "int": // int(123): ord("{") of a literal, which builtins.go computes
			if len(n.args) == 1 && n.args[0].kind == "int" {
				return nval{regs[0], tyInt}
			}
		case "math.Abs":
			return one(native.OpFAbs, native.F, tyFloat)
		case "math.Floor":
			return one(native.OpFFloor, native.F, tyFloat)
		case "math.Ceil":
			return one(native.OpFCeil, native.F, tyFloat)
		case "min", "max":
			return g.minmax(n.name, args)
		}
		ret := tyInt
		switch {
		case floatResult[n.name] || strings.HasPrefix(n.name, "math."):
			ret = tyFloat
		case want != nil:
			ret = want
		}
		return nval{g.rt(n.name, ret, regs...), ret}
	}
	unsupported("`%s`", name)
	panic("unreachable")
}

// minmax is Go's built-in min and max of two or more ints, floats or strings.
func (g *ngen) minmax(name string, args []nval) nval {
	t := prune(args[0].t)
	res := g.reg(t)
	g.mov(res, args[0].r)
	for _, x := range args[1:] {
		switch t.K {
		case kFloat:
			op := native.NewIns(native.OpFMin)
			if name == "max" {
				op.Op = native.OpFMax
			}
			op.Dst, op.A, op.B = res, res, x.r
			g.emit(op)
		case kInt:
			op := native.NewIns(native.OpMin)
			if name == "max" {
				op.Op = native.OpMax
			}
			op.Dst, op.A, op.B = res, x.r, res
			g.emit(op)
		case kStr:
			take, done := g.f.NewBlock(), g.f.NewBlock()
			c := native.LT
			if name == "max" {
				c = native.GT
			}
			g.brc(c, g.rt("strCmp", tyInt, x.r, res), native.NoReg, 0, take, done)
			g.enter(take)
			g.mov(res, x.r)
			g.jmp(done)
			g.enter(done)
		default:
			unsupported("`%s` of %s", name, t)
		}
	}
	return nval{res, t}
}
