package main

// Native `zepto test --native`: compiles test blocks and `call(...)` directly to native arm64
// machine code without invoking the Go toolchain, matching Go 0.2.6 `zepto test` output,
// isolation, timeout handling, and exit codes.

import (
	"encoding/binary"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/zeptolang/zepto/native"
)

// nativeTestMain is `zepto test --native [PATH] [FILTER]`. It mirrors `zepto test` in main.go.
func nativeTestMain(args []string) int {
	if len(args) > 3 {
		fmt.Fprint(os.Stderr, usage)
		return 2
	}
	file, rest := ".", args[1:]
	if _, err := os.Stat(args[len(args)-1]); len(args) == 3 || len(args) == 2 && err == nil {
		file, rest = args[1], args[2:]
	} else if a := args[len(args)-1]; len(args) == 2 && (strings.ContainsAny(a, `/\`) || strings.HasSuffix(a, ".zepto")) {
		fatal(fmt.Errorf("no such file or folder: %s", a))
	} else if len(args) == 2 {
		os.Setenv("ZEPTO_TEST_NOTE", fmt.Sprintf(" (and %q is no file or folder)", a))
	}
	files, isDir := load(file)
	var hint func(string) string
	if !isDir {
		hint = elsewhere("test", file)
	}
	bin, errors := buildNativeTest(files, isDir, hint)
	if errors != "" {
		fmt.Fprint(os.Stderr, errors)
		if strings.HasPrefix(errors, "native: ") {
			return 4
		}
		return 1
	}
	dir, err := os.MkdirTemp("", "zepto-test-")
	if err != nil {
		fatal(err)
	}
	prog := filepath.Join(dir, "prog")
	if err := os.WriteFile(prog, bin, 0o755); err != nil {
		os.RemoveAll(dir)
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

// buildNativeTest compiles a Zepto program with its `test "..." { ... }` blocks into a native
// test executable, or returns checker / native errors.
func buildNativeTest(files []*Source, dir bool, hint func(name string) string) (bin []byte, errors string) {
	var prog *Program
	var d *Diags
	for absent := map[string]bool{}; ; {
		n := len(absent)
		if prog, d = nativeCheck(files, dir, hint, absent); len(absent) == n {
			break
		}
	}
	if len(d.list) > 0 {
		return nil, d.Render(files)
	}
	prog.testing = true
	optimize(prog)
	defer func() {
		if r := recover(); r != nil {
			if n, ok := r.(notYet); ok {
				bin, errors = nil, "native: "+n.what+" is not supported yet\n"
			} else if os.Getenv("ZEPTO_NATIVE_PANIC") != "" {
				panic(r)
			} else {
				bin, errors = nil, fmt.Sprintf("native: internal error: %v\n", r)
			}
		}
	}()
	m := nativeLower(prog)
	native.Opt = os.Getenv("ZEPTO_NATIVE_OPT") != "0"
	if os.Getenv("ZEPTO_NATIVE_IR") != "" {
		native.Debug = func(text string) { fmt.Fprint(os.Stderr, text) }
	}
	bin, err := native.Build(m, nativeTarget())
	if err != nil {
		return nil, err.Error() + "\n"
	}
	return bin, ""
}

// lowerTests compiles every `test` block, emits the Tests descriptor table, and points the module
// entry at test_main -> rt_run_tests(&tests) with a no-op startup init so init_globals runs fresh
// inside each test's TryFrame.
func (g *ngen) lowerTests(hasSchema bool) {
	ts := g.prog.Tests
	// struct Tests { i64 n; i64 hooks; void (*init)(void); TestDef t[n]; }
	// struct TestDef { Str *name; Str *at; void (*run)(void); }
	b := make([]byte, 24+24*len(ts))
	binary.LittleEndian.PutUint64(b[0:], uint64(len(ts)))
	if runtimeTests() {
		binary.LittleEndian.PutUint64(b[8:], 1)
	}
	sym := g.m.AddData(b)
	base := g.m.DataSym[sym]
	g.m.DataRel = append(g.m.DataRel, native.DataRel{Off: base + 16, Sym: "init_globals"})
	for i, t := range ts {
		name := fmt.Sprintf("test_%d", i)
		g.function(name, t.fn)
		atStr := fmt.Sprintf("%s:%d", g.prog.Files[t.Pos.File].Name, t.Pos.Line)
		at := base + 24 + 24*i
		g.m.DataRel = append(g.m.DataRel,
			native.DataRel{Off: at, Sym: g.strSym(t.Name)},
			native.DataRel{Off: at + 8, Sym: g.strSym(atStr)},
			native.DataRel{Off: at + 16, Sym: name},
		)
	}
	g.captured = map[*Sym]bool{}
	g.start("test_noop_init", nil, tyVoid)
	g.quiet = true
	if hasSchema {
		ip := native.NewIns(native.OpAddr)
		ip.Dst, ip.Sym = g.f.NewReg(native.I), "program_tables"
		g.emit(ip)
		g.rt("tables_init", nil, ip.Dst)
	}
	g.finish()
	g.quiet = false
	g.m.Init = "test_noop_init"

	g.captured = map[*Sym]bool{}
	g.start("test_main", nil, tyVoid)
	g.quiet = true
	it := native.NewIns(native.OpAddr)
	it.Dst, it.Sym = g.f.NewReg(native.I), sym
	g.emit(it)
	g.rt("rt_run_tests", nil, it.Dst)
	g.dead()
	g.finish()
	g.quiet = false
	g.m.Main = "test_main"
}

// nativeAssert lowers `assert x` / `assert x, msg` calling rt_assert_fail (which sets
// rt_fail_assert and applies nearDifference for long comparisons, matching runtime/test.go).
func (g *ngen) nativeAssert(s *AssertStmt) {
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
	if _, lit := s.Msg.(*StrLit); s.Msg != nil && !lit {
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
	g.rt("rt_assert_fail", nil, g.str(s.Text), msg, g.konst(flag), shown[0], shown[1], g.konst(structs))
	g.dead()
	g.enter(ok)
}

// callRoute lowers `call(method, path, body=none, token="", headers={})` -> Response.
func (g *ngen) callRoute(e *Call) nval {
	t := prune(e.Type()) // Response struct
	a := g.operands(e.argv...)
	var bodyExpr Expr
	if len(e.Args) >= 3 {
		bodyExpr = e.Args[2]
	} else if n := e.named("body"); n != nil {
		bodyExpr = n.X
	}
	var bodyReg, kindReg native.Reg
	if bodyExpr == nil || isNone(bodyExpr) {
		bodyReg, kindReg = g.str(""), g.str("")
	} else {
		bt := prune(e.argv[2].Type())
		switch {
		case bt.K == kStr:
			bodyReg, kindReg = a[2].r, g.str("text/plain; charset=utf-8")
		case bt.K == kOpt && prune(bt.Args[0]).K == kStr:
			bodyReg, kindReg = g.f.NewReg(native.I), g.f.NewReg(native.I)
			some, noneB, done := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
			g.br(a[2].r, some, noneB)
			g.enter(some)
			g.mov(bodyReg, a[2].r)
			g.mov(kindReg, g.str("text/plain; charset=utf-8"))
			g.jmp(done)
			g.enter(noneB)
			g.mov(bodyReg, g.str(""))
			g.mov(kindReg, g.str(""))
			g.jmp(done)
			g.enter(done)
		default:
			bodyReg = g.rt("json_write", tyStr, g.desc(bt), g.word(a[2]), g.konst(0))
			kindReg = g.str("application/json")
		}
	}
	ir := native.NewIns(native.OpAddr)
	ir.Dst, ir.Sym = g.f.NewReg(native.I), "routes"
	g.emit(ir)
	ans := g.rt("web_call", tyInt, a[0].r, a[1].r, bodyReg, kindReg, a[3].r, a[4].r, ir.Dst, g.desc(tyStr))
	// Build Response { body, status, type, headers } from Answer { status(0), kind(8), body(16), headers(24) }.
	p := g.rt("rt_alloc", t, g.konst(32), g.konst(0))
	g.store(p, int64(8*fieldIndex(t.Struct, "status")), g.load(ans, 0, tyInt).r)
	g.store(p, int64(8*fieldIndex(t.Struct, "type")), g.load(ans, 8, tyStr).r)
	g.store(p, int64(8*fieldIndex(t.Struct, "body")), g.load(ans, 16, tyStr).r)
	g.store(p, int64(8*fieldIndex(t.Struct, "headers")), g.load(ans, 24, tyInt).r)
	return nval{p, t}
}
