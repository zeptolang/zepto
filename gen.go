package main

import (
	"fmt"
	"maps"
	"math"
	"math/big"
	"os"
	"reflect"
	"slices"
	"strconv"
	"strings"
)

var bigZero = big.NewInt(0)

// runtimeTests: the program is built for the tests of the runtime, which may kill it at a named point,
// make fsync fail or shorten the time of a test by environment variables (testHooks). Any other
// program ignores those variables.
func runtimeTests() bool {
	return os.Getenv("ZEPTO_RUNTIME_TESTS") != "" || os.Getenv("ZEPTO_RACE") != ""
}

func intLit(n int64) Expr { return &IntLit{node{t: tyInt}, big.NewInt(n)} }

func variantStruct(v *Variant) string { return "V_" + v.enum.Name + "_" + v.Name }

// gen turns the checked program into Go. Expressions become Go expressions; whatever needs
// statements (if, match, comprehensions) is written before the statement that uses it.
type gen struct {
	prog      *Program
	lines     []string
	n         int
	pos       Pos // the Zepto line of the code being written; none for what the compiler adds
	quiet     bool
	tuples    map[int]bool
	helper    map[string]bool   // enum and struct helpers already written or queued
	deep      map[string]string // the functions of deepRules, by Go type
	queue     []func()
	loops     []*loopCtx
	fns       []*fnGen
	imported  map[string]string // Go packages, by path
	callbacks bool
}

type loopCtx struct {
	id        int
	brk, cont bool
	post      string // what `continue` must run
	tries     int    // try depth where the loop started
}

type fnGen struct {
	ret   *Type
	tries int
}

func generate(p *Program) string {
	g := &gen{prog: p, tuples: map[int]bool{}, helper: map[string]bool{}, imported: map[string]string{}, callbacks: p.callbacks}
	for _, s := range p.Structs {
		g.emit("type S_%s struct {", s.Name)
		for _, f := range s.Fields {
			g.emit("F_%s %s", f.Name, g.typ(f.t))
		}
		g.emit("}")
	}
	for _, e := range p.Enums {
		g.emit("type E_%s interface{ is_%s() }", e.Name, e.Name)
		for _, v := range e.Variants {
			g.emit("type %s struct {", variantStruct(v))
			for i, f := range v.Fields {
				g.emit("F%d %s", i, g.typ(f.t))
			}
			if len(v.Fields) == 0 {
				g.emit("_ byte")
			}
			g.emit("}")
			g.emit("func (*%s) is_%s() {}", variantStruct(v), e.Name)
			if len(v.Fields) == 0 {
				g.emit("var %s E_%s = &%s{}", variantGo(v), e.Name, variantStruct(v))
			}
		}
	}
	for _, s := range p.Structs {
		if s.Table {
			g.tableDecl(s)
		}
	}
	if len(p.Routes) > 0 || len(p.Everys) > 0 {
		g.routes(p.Routes)
	}
	g.schema(p)
	for _, l := range p.Lets {
		g.globals(l.Pat)
	}
	g.emit("func initGlobals() {")
	for _, l := range p.Lets { // a test starts with fresh globals
		eachName(l.Pat, func(s *Sym) {
			if p.early[s] {
				g.emit("has_%s = false", s.Go)
			}
		})
	}
	for _, l := range p.Lets {
		g.at(l.pos)
		if v := g.run(bare(l.X)); endsIn(l.X) {
			g.emit("%s", v)
		} else {
			g.assignPat(l.Pat, v, false)
		}
		eachName(l.Pat, func(s *Sym) {
			if p.early[s] {
				g.emit("has_%s = true", s.Go)
			}
		})
	}
	g.emit("}")
	g.at(Pos{})
	for _, f := range p.Fns {
		g.function("f_"+f.Name, f)
	}
	for _, s := range p.Structs {
		for _, m := range s.Methods {
			g.function(methodGo(m), m)
		}
	}
	for _, e := range p.Enums {
		for _, m := range e.Methods {
			g.function(methodGo(m), m)
		}
	}
	if p.testing { // `zepto test` runs these instead of main
		var list []string
		for i, t := range p.Tests {
			g.function(fmt.Sprintf("test_%d", i), t.fn)
			list = append(list, fmt.Sprintf("{%q, %q, test_%d}", t.Name, fmt.Sprintf("%s:%d", p.Files[t.Pos.File].Name, t.Pos.Line), i))
		}
		g.emit("func init() { inTest, zeptoTests = true, []zeptoTest{%s} }", strings.Join(list, ", "))
	}
	for len(g.queue) > 0 {
		f := g.queue[0]
		g.queue = g.queue[1:]
		f()
	}
	for n := 2; n <= 8; n++ {
		if g.tuples[n] || n == 2 || n == 3 {
			g.tuple(n)
		}
	}
	head := "package main\n\nimport \"math\"\n"
	for _, path := range slices.Sorted(maps.Keys(g.imported)) {
		head += "import " + g.imported[path] + " " + strconv.Quote(path) + "\n"
	}
	head += fmt.Sprintf("\nvar _ = math.Pi\n\nconst goCallsBack = %v\n\nconst testHooks = %v\n\n", p.callbacks, runtimeTests())
	return head + lineComments(strings.Join(g.lines, "\n"), strings.Count(head, "\n")) + "\n"
}

func (g *gen) emit(format string, args ...any) {
	if len(args) > 0 {
		format = fmt.Sprintf(format, args...)
	}
	g.lines = append(g.lines, format)
}

func (g *gen) tmp() string { g.n++; return fmt.Sprintf("t%d", g.n) }

// at makes Go report what is written from here on as the Zepto line at p; without a line, as generated code.
func (g *gen) at(p Pos) {
	if g.quiet || p == g.pos {
		return
	}
	g.pos = p
	if p.Line > 0 {
		g.lines = append(g.lines, fmt.Sprintf("//line %s:%d", g.prog.Files[p.File].Name, p.Line))
	} else {
		g.lines = append(g.lines, lineOff)
	}
}

const lineOff = "//line off"

// lineComments finishes the //line comments. Go counts on from such a comment, but all the code that was
// written for a Zepto line belongs to that line: the comment is repeated before every line of it.
// Code that the compiler added gets back its place in the generated file, which has `before` lines above.
func lineComments(code string, before int) string {
	var out []string
	cur, zepto := "", false
	for _, l := range strings.Split(code, "\n") {
		switch {
		case l == lineOff:
			cur = ""
		case strings.HasPrefix(l, "//line "):
			cur = l
		case cur != "":
			out, zepto = append(out, cur, l), true
		case zepto:
			out, zepto = append(out, fmt.Sprintf("//line prog.go:%d", before+len(out)+2), l), false
		default:
			out = append(out, l)
		}
	}
	return strings.Join(out, "\n")
}

// --- types ---

func (g *gen) typ(t *Type) string {
	t = prune(t)
	args := func() string {
		var s []string
		for _, a := range t.Args {
			s = append(s, g.typ(a))
		}
		return "[" + strings.Join(s, ", ") + "]"
	}
	switch t.K {
	case kInt, kVar, kNever, kErr: // a type nothing ever depended on
		return "int"
	case kBig:
		return "*Big"
	case kFloat:
		return "float64"
	case kBool:
		return "bool"
	case kStr:
		return "string"
	case kList:
		return "*List" + args()
	case kMap:
		return "*Map" + args()
	case kSet:
		return "*Set" + args()
	case kTuple:
		g.tuples[len(t.Args)] = true
		return fmt.Sprintf("Tup%d%s", len(t.Args), args())
	case kOpt:
		return "Opt" + args()
	case kFn:
		var s []string
		for _, a := range t.Args {
			s = append(s, g.typ(a))
		}
		r := "func(" + strings.Join(s, ", ") + ")"
		if prune(t.Ret).K != kVoid {
			r += " " + g.typ(t.Ret)
		}
		return r
	case kStruct:
		return "*S_" + t.Struct.Name
	case kEnum:
		return "E_" + t.Enum.Name
	case kGo:
		return g.goT(t.Go)
	case kHtml:
		return "Html"
	case kPartial:
		return "*Partial[" + g.typ(t.Args[0]) + "]"
	}
	return ""
}

func (g *gen) tuple(n int) {
	var ps, fs, ks, shows, eqs, cmps []string
	for i := 0; i < n; i++ {
		ps = append(ps, fmt.Sprintf("T%d", i))
		fs = append(fs, fmt.Sprintf("F%d T%d", i, i))
		ks = append(ks, fmt.Sprintf("f%d func(T%d) string", i, i))
		shows = append(shows, fmt.Sprintf("f%d(t.F%d)", i, i))
		eqs = append(eqs, fmt.Sprintf("f%d(a.F%d, b.F%d)", i, i, i))
		cmps = append(cmps, fmt.Sprintf("if c := f%d(a.F%d, b.F%d); c != 0 { return c }", i, i, i))
	}
	p := strings.Join(ps, ", ")
	two := func(r string) string {
		var s []string
		for i := 0; i < n; i++ {
			s = append(s, fmt.Sprintf("f%d func(a, b T%d) %s", i, i, r))
		}
		return strings.Join(s, ", ")
	}
	g.emit("type Tup%d[%s any] struct { %s }", n, p, strings.Join(fs, "; "))
	g.emit("func showTup%d[%s any](%s) func(Tup%d[%s]) string { return func(t Tup%d[%s]) string { return \"(\" + %s + \")\" } }",
		n, p, strings.Join(ks, ", "), n, p, n, p, strings.Join(shows, " + \", \" + "))
	g.emit("func eqTup%d[%s any](%s) func(a, b Tup%d[%s]) bool { return func(a, b Tup%d[%s]) bool { return %s } }",
		n, p, two("bool"), n, p, n, p, strings.Join(eqs, " && "))
	g.emit("func cmpTup%d[%s any](%s) func(a, b Tup%d[%s]) int { return func(a, b Tup%d[%s]) int { %s; return 0 } }",
		n, p, two("int"), n, p, n, p, strings.Join(cmps, "; "))
}

// direct types can be compared with Go's ==.
func direct(t *Type) bool {
	t = prune(t)
	return t.K == kStruct || t.K == kGo || hashable(t)
}

func (g *gen) each(t *Type, f func(*Type) string) string {
	var s []string
	for _, a := range t.Args {
		s = append(s, f(a))
	}
	return strings.Join(s, ", ")
}

// eq returns a Go function value func(a, b T) bool.
func (g *gen) eq(t *Type) string {
	t = prune(t)
	if direct(t) {
		return "eqv[" + g.typ(t) + "]"
	}
	switch t.K {
	case kBig:
		return "eqBig"
	case kList:
		return "eqList(" + g.eq(t.Args[0]) + ")"
	case kSet:
		return "eqSet[" + g.typ(t.Args[0]) + "]"
	case kMap:
		return "eqMap[" + g.typ(t.Args[0]) + "](" + g.eq(t.Args[1]) + ")"
	case kOpt:
		return "eqOpt(" + g.eq(t.Args[0]) + ")"
	case kTuple:
		return fmt.Sprintf("eqTup%d(%s)", len(t.Args), g.each(t, g.eq))
	case kEnum:
		return g.enumHelper(t.Enum, "eq")
	}
	return "eqNever"
}

func (g *gen) cmp(t *Type) string {
	t = prune(t)
	switch t.K {
	case kBig:
		return "cmpBig"
	case kBool:
		return "cmpBool"
	case kList:
		return "cmpList(" + g.cmp(t.Args[0]) + ")"
	case kTuple:
		return fmt.Sprintf("cmpTup%d(%s)", len(t.Args), g.each(t, g.cmp))
	}
	return "cmpv[" + g.typ(t) + "]"
}

// show returns a Go function value func(T) string that writes a value inside a list or tuple.
func (g *gen) show(t *Type) string {
	t = prune(t)
	switch t.K {
	case kInt, kVar:
		return "showInt"
	case kBig:
		return "showBig"
	case kFloat:
		return "showFloat"
	case kBool:
		return "showBool"
	case kStr:
		return "quote"
	case kList:
		return "showList(" + g.show(t.Args[0]) + ")"
	case kSet:
		return "showSet(" + g.show(t.Args[0]) + ")"
	case kMap:
		return "showMap(" + g.each(t, g.show) + ")"
	case kOpt:
		return "showOpt(" + g.show(t.Args[0]) + ")"
	case kTuple:
		return fmt.Sprintf("showTup%d(%s)", len(t.Args), g.each(t, g.show))
	case kEnum:
		return g.enumHelper(t.Enum, "show")
	case kStruct:
		name := "show_" + t.Struct.Name
		if !g.helper[name] {
			g.helper[name] = true
			s := t.Struct
			g.queue = append(g.queue, func() {
				var fs []string
				for _, f := range s.Fields {
					fs = append(fs, fmt.Sprintf("%q + %s(x.F_%s)", f.Name+"=", g.show(f.t), f.Name))
				}
				if fs == nil {
					fs = []string{`""`}
				}
				g.emit("func %s(x *S_%s) string { return \"%s(\" + %s + \")\" }", name, s.Name, s.Name, strings.Join(fs, ` + ", " + `))
			})
		}
		return name
	}
	if t.K == kGo {
		return "showGo[" + g.typ(t) + "]"
	}
	return "showFn[" + g.typ(t) + "]"
}

// str converts a value of type t to text the way print does.
func (g *gen) str(t *Type, code string) string {
	if t = prune(t); t.K == kStr {
		return code
	}
	if t.K == kStruct || t.K == kEnum {
		for _, m := range methodsOf(t) { // fn str(self) -> str decides how a value is printed
			if m.Name == "str" && m.Self && len(m.Params) == 0 && prune(m.t.Ret).K == kStr {
				return methodGo(m) + "(" + code + ")"
			}
		}
	}
	if t.K == kHtml {
		return "string(" + code + ")"
	}
	if t.K == kOpt && t.elem().K == kStr {
		return "showOpt(plain)(" + code + ")"
	}
	return g.show(t) + "(" + code + ")"
}

func (g *gen) enumHelper(e *EnumDecl, kind string) string {
	name := kind + "_" + e.Name
	if g.helper[name] {
		return name
	}
	g.helper[name] = true
	g.queue = append(g.queue, func() {
		if kind == "show" {
			g.emit("func %s(x E_%s) string { switch x := x.(type) {", name, e.Name)
		} else {
			g.emit("func %s(a, b E_%s) bool { switch x := a.(type) {", name, e.Name)
		}
		for _, v := range e.Variants {
			g.emit("case *%s:", variantStruct(v))
			g.emit("_ = x")
			if len(v.Fields) == 0 {
				g.emit(map[string]string{"show": "return " + strconv.Quote(v.Name), "eq": "return a == b"}[kind])
				continue
			}
			var s []string
			for i, f := range v.Fields {
				if kind == "show" {
					s = append(s, fmt.Sprintf("%s(x.F%d)", g.show(f.t), i))
				} else {
					s = append(s, fmt.Sprintf("%s(x.F%d, y.F%d)", g.eq(f.t), i, i))
				}
			}
			if kind == "show" {
				g.emit("return %q + %s + \")\"", v.Name+"(", strings.Join(s, ` + ", " + `))
			} else {
				g.emit("y, ok := b.(*%s); return ok && %s", variantStruct(v), strings.Join(s, " && "))
			}
		}
		g.emit("}; panic(\"unreachable\") }")
	})
	return name
}

func (g *gen) empty(t *Type) string { return "(&" + g.typ(t)[1:] + "{})" }

// --- functions and blocks ---

func (g *gen) params(ps []*Param) string {
	var s []string
	for _, q := range ps {
		s = append(s, q.sym.Go+" "+g.typ(q.t))
	}
	return strings.Join(s, ", ")
}

func (g *gen) function(name string, f *FnDecl) {
	ps := g.params(f.Params)
	if f.Self {
		ps = strings.TrimSuffix(f.sym.Go+" "+g.typ(f.owner)+", "+ps, ", ")
	}
	if g.at(f.Pos); f.Prelude { // its lines are not lines of the program
		g.at(Pos{})
	}
	g.quiet = f.Prelude
	g.emit("func %s(%s) %s {", name, ps, g.result(f.t.Ret))
	g.body(f.Body, f.t.Ret)
	g.emit("}")
	g.quiet = false
	g.at(Pos{})
}

func (g *gen) result(t *Type) string {
	if prune(t).K == kVoid {
		return ""
	}
	return g.typ(t)
}

func (g *gen) body(b *Block, ret *Type) {
	loops := g.loops
	g.loops = nil
	g.fns = append(g.fns, &fnGen{ret: prune(ret)})
	g.block(b, "")
	g.fns = g.fns[:len(g.fns)-1]
	g.loops = loops
	if prune(ret).K != kVoid {
		g.emit("panic(\"unreachable\")")
	}
}

// block writes the statements; a value block stores its last expression in target.
func (g *gen) block(b *Block, target string) {
	outer := g.pos
	for i, s := range b.Stmts {
		if b.val && i == len(b.Stmts)-1 {
			x := bare(s.(*ExprStmt).X)
			g.at(s.SP())
			v := g.run(x)
			if k := prune(x.Type()).K; k == kNever || k == kVoid {
				g.emit("%s", v)
			} else {
				g.emit("%s = %s", target, v)
			}
			break
		}
		g.stmt(s)
	}
	g.at(outer) // what follows the block belongs to the statement around it
}

func (g *gen) fn() *fnGen { return g.fns[len(g.fns)-1] }

// assert writes `assert x`. If x is one comparison, a failure shows both sides.
func (g *gen) assert(s *AssertStmt) {
	cond, sides := "", `false, "", "", false`
	if c, ok := s.X.(*Compare); ok && len(c.Ops) == 1 && !(c.Ops[0] == "!=" && (isNone(c.Xs[0]) || isNone(c.Xs[1]))) {
		a := g.exprs(c.Xs...)
		shown := [2]string{`"none"`, `"none"`}
		for i, x := range c.Xs {
			if !isNone(x) {
				t := g.tmp()
				g.emit("var %s %s = %s", t, g.typ(x.Type()), a[i])
				a[i], shown[i] = t, g.show(x.Type())+"("+t+")"
			}
		}
		cond = g.compare1(c, 0, c.Ops[0], a[0], a[1])
		sides = fmt.Sprintf("true, %s, %s, %v", shown[0], shown[1], c.Ops[0] == "==" && c.ts[0] != nil && prune(c.ts[0]).K == kStruct)
	} else {
		cond = g.expr(s.X)
	}
	g.emit("if !(%s) {", cond)
	msg := `""`
	if _, lit := s.Msg.(*StrLit); s.Msg != nil && !lit { // a literal message is in the text already
		msg = g.expr(s.Msg)
	}
	g.emit("assertFail(%q, %s, %s)", s.Text, msg, sides)
	g.emit("}")
}

func (g *gen) stmt(s Stmt) {
	g.at(s.SP())
	switch s := s.(type) {
	case *AssertStmt:
		if s.own {
			g.stmt(s.Call)
		} else {
			g.assert(s)
		}
	case *LetStmt:
		v := g.run(bare(s.X))
		if endsIn(s.X) {
			g.emit("%s", v)
			v = "*new(" + g.typ(s.Pat.t) + ")"
		}
		g.assignPat(s.Pat, v, true)
	case *AssignStmt:
		g.assign(s)
	case *ExprStmt:
		switch x := s.X.(type) {
		case *If:
			g.ifx(x, "")
			return
		case *Match:
			g.match(x, "")
			return
		}
		v := g.run(s.X)
		if k := prune(s.X.Type()).K; k == kVoid || k == kNever {
			g.emit("%s", v)
		} else if v != "" {
			g.emit("_ = %s", v)
		}
	case *WhileStmt:
		l := g.startLoop()
		head := len(g.lines)
		g.emit("")
		mark := len(g.lines)
		cond := g.expr(s.Cond)
		if len(g.lines) == mark {
			g.lines[head] = "for " + cond + " {"
		} else {
			g.lines[head] = "for {"
			g.emit("if !(%s) { break }", cond)
		}
		g.block(s.Body, "")
		g.endLoop(l, head)
	case *ForStmt:
		g.loop(s.In, s.Pat, func() { g.block(s.Body, "") })
	case *ReturnStmt:
		f := g.fn()
		v := ""
		if s.X != nil {
			x := bare(s.X)
			v = g.run(x)
			if k := prune(x.Type()).K; k == kVoid || k == kNever {
				g.emit("%s", v)
				if k == kNever && f.ret.K != kVoid {
					g.emit("panic(\"unreachable\")")
					return
				}
				v = ""
			}
		}
		if f.tries > 0 {
			if v != "" {
				g.emit("ret%d = %s", len(g.fns), v)
			}
			g.emit("return 1, nil")
			return
		}
		g.emit("return %s", v)
	case *BreakStmt:
		l := g.loops[len(g.loops)-1]
		if g.fn().tries > l.tries {
			g.emit("return 2, nil")
			return
		}
		l.brk = true
		g.emit("break loop%d", l.id)
	case *ContinueStmt:
		l := g.loops[len(g.loops)-1]
		if g.fn().tries > l.tries {
			g.emit("return 3, nil")
			return
		}
		l.cont = true
		g.emit("continue loop%d", l.id)
	case *TryStmt:
		g.try(s)
	case *BlockStmt:
		g.emit("{")
		g.block(s.B, "")
		g.emit("}")
	case *FnStmt:
		f := s.F
		g.emit("var %s %s", f.sym.Go, g.typ(f.t))
		g.emit("%s = func(%s) %s {", f.sym.Go, g.params(f.Params), g.result(f.t.Ret))
		g.body(f.Body, f.t.Ret)
		g.emit("}")
		g.emit("_ = %s", f.sym.Go)
	}
}

// try runs the body in a function that recovers; return, break and continue come out as codes.
func (g *gen) try(s *TryStmt) {
	f := g.fn()
	code, err := g.tmp(), g.tmp()
	if f.tries == 0 && f.ret.K != kVoid {
		g.emit("{ var ret%d %s; _ = ret%d", len(g.fns), g.typ(f.ret), len(g.fns))
	} else {
		g.emit("{")
	}
	g.emit("%s, %s := func() (code int, caught *string) {", code, err)
	g.emit("defer func(open int) { if r := recover(); r != nil { notCaught(r); giveUp(open); m := errorText(r); caught = &m } }(len(tx.open))") // notCaught: runtime/web.go, giveUp: table.go
	f.tries++
	g.block(s.Body, "")
	f.tries--
	g.emit("return 0, nil }()")
	g.emit("if %s != nil {", err)
	if s.sym != nil {
		g.emit("%s := *%s; _ = %s", s.sym.Go, err, s.sym.Go)
	}
	g.block(s.Catch, "")
	g.emit("}")
	if f.tries > 0 {
		g.emit("if %s == 1 { return 1, nil }", code)
	} else if f.ret.K == kVoid {
		g.emit("if %s == 1 { return }", code)
	} else {
		g.emit("if %s == 1 { return ret%d }", code, len(g.fns))
	}
	if len(g.loops) > 0 {
		g.emit("if %s == 2 {", code)
		g.stmt(&BreakStmt{})
		g.emit("}; if %s == 3 {", code)
		g.stmt(&ContinueStmt{})
		g.emit("}")
	}
	g.emit("}")
}

func (g *gen) startLoop() *loopCtx {
	g.n++
	l := &loopCtx{id: g.n}
	if len(g.fns) > 0 {
		l.tries = g.fn().tries
	}
	g.loops = append(g.loops, l)
	return l
}

func (g *gen) endLoop(l *loopCtx, head int) {
	g.emit("}")
	if l.brk || l.cont {
		g.lines[head] = fmt.Sprintf("loop%d: ", l.id) + g.lines[head]
	}
	g.loops = g.loops[:len(g.loops)-1]
}

// loop writes a Go loop over e that binds pat for each element.
func (g *gen) loop(e Expr, pat *LetPat, body func()) {
	i := g.tmp()
	c, _ := e.(*Call)
	var pre, bind string
	elem := "" // the element, when it is one expression
	var parts []string
	split := pat.Subs != nil && len(pat.Subs) == 2
	switch {
	case c != nil && c.rng:
		a := g.exprs(c.argv...)
		lo, hi, step := "0", a[0], "1"
		if len(a) > 1 {
			lo, hi = a[0], a[1]
		}
		if len(a) > 2 {
			step = a[2]
		}
		end := g.tmp()
		elem = i
		if n, err := strconv.Atoi(step); err == nil && n != 0 {
			op := "<"
			if n < 0 {
				op = ">"
			}
			next := fmt.Sprintf("%s += %d", i, n)
			if n != 1 && n != -1 && (n > 1<<60 || n < -1<<60 || !bounded(c.argv[1])) { // near the largest int the next number may not exist
				next = fmt.Sprintf("%s = after(%s, %d)", i, i, n)
			}
			pre = fmt.Sprintf("for %s, %s := %s, %s; %s %s %s; %s {", i, end, lo, hi, i, op, end, next)
		} else {
			n, by := g.tmp(), g.tmp()
			pre = fmt.Sprintf("for %s, %s, %s := rangeOf(%s, %s, %s); %s > 0; %s, %s = %s+%s, %s-1 {", i, n, by, lo, hi, step, n, i, n, i, by, n)
		}
	case c != nil && c.enum && split:
		a := g.exprs(c.argv...)
		l, off := g.tmp(), g.tmp()
		pre = fmt.Sprintf("for %s, %s, %s := 0, %s, %s; %s < len(%s.a); %s++ {", i, l, off, a[0], a[1], i, l, i)
		parts = []string{i + " + " + off, l + ".a[" + i + "]"}
	case c != nil && c.items && split:
		a := g.exprs(c.argv...)
		pre = fmt.Sprintf("for %s := %s.iter(); %s.next(); {", i, a[0], i)
		parts = []string{i + ".k", g.ownElem(c.argv[0], 1, i+".v")}
	default:
		x := g.expr(e)
		switch prune(e.Type()).K {
		case kList:
			l := g.tmp()
			pre = fmt.Sprintf("for %s, %s := 0, %s; %s < len(%s.a); %s++ {", i, l, x, i, l, i)
			if elem = l + ".a[" + i + "]"; !pat.looks {
				elem = g.ownElem(e, 0, elem)
			}
		case kStr:
			pre = fmt.Sprintf("for %s := (strIter{s: %s}); %s.next(); {", i, x, i)
			elem = i + ".c"
		case kSet:
			pre = fmt.Sprintf("for %s := %s.m.iter(); %s.next(); {", i, x, i)
			elem = i + ".k"
		default:
			pre = fmt.Sprintf("for %s := %s.iter(); %s.next(); {", i, x, i)
			elem = i + ".k"
		}
	}
	_ = bind
	l := g.startLoop()
	head := len(g.lines)
	g.emit("%s", pre)
	if parts != nil {
		g.assignPat(pat.Subs[0], parts[0], true)
		g.assignPat(pat.Subs[1], parts[1], true)
	} else {
		g.assignPat(pat, elem, true)
	}
	body()
	g.endLoop(l, head)
}

// bounded reports whether an int is surely far from the largest and the smallest one: a number, a length,
// or a sum of two of these.
func bounded(e Expr) bool {
	small := func(e Expr) bool {
		switch e := e.(type) {
		case *IntLit:
			return e.V.BitLen() <= 60
		case *Call:
			return e.isLen
		}
		return false
	}
	if b, ok := e.(*Binary); ok && (b.Op == "+" || b.Op == "-") {
		return small(b.L) && small(b.R)
	}
	return small(e)
}

func (g *gen) globals(p *LetPat) {
	eachName(p, func(s *Sym) {
		g.emit("var %s %s", s.Go, g.typ(s.t))
		if g.prog.early[s] {
			g.emit("var has_%s bool", s.Go)
		}
	})
}

// eachName calls f for the variables of a pattern.
func eachName(p *LetPat, f func(*Sym)) {
	if p.Subs == nil && p.Name != "_" {
		f(p.sym)
	}
	for _, q := range p.Subs {
		eachName(q, f)
	}
}

// variable is Go code for the value of a variable. A global that may be used too early is checked.
func (g *gen) variable(s *Sym) string {
	if g.prog.early[s] {
		return fmt.Sprintf("hasValue(has_%s, %s, %q)", s.Go, s.Go, s.Name)
	}
	return s.Go
}

// assignPat stores a value in the names of a pattern, declaring them if asked.
func (g *gen) assignPat(p *LetPat, v string, declare bool) {
	if p.Subs == nil {
		switch {
		case p.Name == "_":
			g.emit("_ = %s", v)
		case declare:
			g.emit("var %s %s = %s; _ = %s", p.sym.Go, g.typ(p.t), v, p.sym.Go)
		default:
			g.emit("%s = %s", p.sym.Go, v)
		}
		return
	}
	t := g.tmp()
	g.emit("%s := %s", t, v)
	isList := prune(p.t).K == kList
	if isList {
		g.emit("splitCheck(%s.len(), %d)", t, len(p.Subs))
	}
	for i, q := range p.Subs {
		if isList {
			g.assignPat(q, fmt.Sprintf("%s.a[%d]", t, i), declare)
		} else {
			g.assignPat(q, fmt.Sprintf("%s.F%d", t, i), declare)
		}
	}
}

// own copies a value that is read out of a row, unless it is only looked at where it is: a list, map,
// set or struct in a row is changed through the row, and everything else that comes from a row is a copy.
func (g *gen) own(e Expr, borrowed bool, code string) string {
	if !borrowed && rowField(e) != nil {
		if cl := g.clone(e.Type()); cl != "" {
			return cl + "(" + code + ")"
		}
	}
	return code
}

// ownElem is own for an element that a loop takes out of a list or map of a row.
func (g *gen) ownElem(of Expr, arg int, code string) string {
	if rowField(of) != nil {
		if cl := g.clone(prune(of.Type()).Args[arg]); cl != "" {
			return cl + "(" + code + ")"
		}
	}
	return code
}

// inRow makes a change of a part of a row a change of the row: it is stored, and undone if the route fails.
func (g *gen) inRow(target Expr, set func(v string)) func(v string) {
	f := rowField(target)
	if f == nil {
		return set
	}
	return func(v string) {
		t := g.tmp()
		g.emit("%s := %s", t, v)
		row, table := g.expr(f.X), tableOf(f.X.Type()).Name
		g.emit("T_%s.before(%s)", table, row)
		set(t)
		g.emit("T_%s.after(%s)", table, row)
	}
}

// place evaluates the parts of an assignment target and returns code to read and to write it.
func (g *gen) place(e Expr) (get string, set func(v string)) {
	hold := func(x string, keep Expr) string {
		switch keep.(type) {
		case *Ident, *IntLit, *StrLit:
			return x
		}
		t := g.tmp()
		g.emit("%s := %s", t, x)
		return t
	}
	switch e := e.(type) {
	case *Ident:
		if e.Sym == nil { // _
			return "", func(v string) { g.emit("_ = %s", v) }
		}
		if g.prog.early[e.Sym] {
			g.emit("_ = %s", g.variable(e.Sym))
		}
		return e.Sym.Go, func(v string) { g.emit("%s = %s", e.Sym.Go, v) }
	case *Field:
		x := hold(g.expr(e.X), e.X)
		if t := e.goVar; t != nil {
			return g.goFieldGet(e, x), func(v string) {
				g.emit("%s.%s = %s", x, e.Name, v)
			}
		}
		if s := tableOf(e.X.Type()); s != nil {
			return x + ".F_" + e.Name, func(v string) {
				t := g.tmp()
				g.emit("%s := %s", t, v)
				g.emit("T_%s.before(%s); %s.F_%s = %s; T_%s.after(%s)", s.Name, x, x, e.Name, t, s.Name, x)
			}
		}
		// row.parts[0].qty = 1 changes the row too
		return x + ".F_" + e.Name, g.inRow(e, func(v string) { g.emit("%s.F_%s = %s", x, e.Name, v) })
	case *Index:
		a := g.exprs(e.X, e.I)
		x, i := hold(a[0], e.X), hold(a[1], e.I)
		if f := rowField(e.X); f != nil { // row.counts[k] = v
			row, table := g.expr(f.X), tableOf(f.X.Type()).Name
			get, set := x+".a["+g.listIndex(x, i, e.I)+"]", "%s.a["+g.listIndex(x, i, e.I)+"] = %s"
			if prune(e.X.Type()).K == kMap {
				get, set = x+".at("+i+")", "%s.set("+i+", %s)"
			}
			return get, func(v string) {
				t := g.tmp()
				g.emit("%s := %s", t, v)
				g.emit("T_%s.before(%s)", table, row)
				g.emit(set, x, t)
				g.emit("T_%s.after(%s)", table, row)
			}
		}
		if prune(e.X.Type()).K == kMap {
			return x + ".at(" + i + ")", func(v string) { g.emit("%s.set(%s, %s)", x, i, v) }
		}
		i = g.listIndex(x, i, e.I)
		return x + ".a[" + i + "]", func(v string) { g.emit("%s.a[%s] = %s", x, i, v) }
	}
	panic("place")
}

func (g *gen) listIndex(x, i string, e Expr) string {
	if l, ok := e.(*IntLit); ok && l.V.Sign() < 0 {
		if i[0] != '-' { // the smallest int is written as a name
			i = "+" + i
		}
		return "len(" + x + ".a)" + i // i is like "-1"
	}
	return i
}

func (g *gen) assign(s *AssignStmt) {
	if s.Op != "=" {
		get, set := g.place(s.Targets[0])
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
			raw = s.bin.R
			r = raw.(*Raw)
		}
		t := prune(r.t)
		if s.Op == "+" && t.K == kList {
			g.inRow(s.Targets[0], func(v string) { g.emit("%s.extend(%s)", get, v) })(g.expr(s.bin.R))
			return
		}
		if s.Op == "|" && t.K == kSet {
			g.inRow(s.Targets[0], func(v string) { g.emit("%s.update(setList(%s))", get, v) })(g.expr(s.bin.R))
			return
		}
		r.Code = get
		if target := prune(s.Targets[0].Type()); target.K == kOpt {
			r.Code = get + ".get()"
			v := g.expr(s.X)
			set(g.typ(target) + "{" + v + ", true}")
			return
		}
		set(g.expr(s.X))
		return
	}
	if len(s.Targets) == 1 {
		if _, ok := s.Targets[0].(*Ident); ok {
			v := g.expr(s.X)
			_, set := g.place(s.Targets[0])
			set(v)
			return
		}
		mark := len(g.lines)
		v := g.expr(s.X)
		if len(g.lines) > mark || !simple(v) {
			t := g.tmp()
			g.emit("%s := %s", t, v)
			v = t
		}
		_, set := g.place(s.Targets[0])
		set(v)
		return
	}
	if endsIn(s.X) {
		g.emit("%s", g.run(bare(s.X)))
		return
	}
	var vs []string
	if tu, ok := s.X.(*TupleLit); ok && len(tu.Xs) == len(s.Targets) {
		for i, v := range g.exprs(tu.Xs...) {
			t := g.tmp()
			g.emit("var %s %s = %s", t, g.typ(tu.Xs[i].Type()), v)
			vs = append(vs, t)
		}
	} else {
		t := g.tmp()
		g.emit("%s := %s", t, g.expr(s.X))
		if prune(s.X.Type()).K == kList {
			g.emit("splitCheck(%s.len(), %d)", t, len(s.Targets))
		}
		for i := range s.Targets {
			if prune(s.X.Type()).K == kList {
				vs = append(vs, fmt.Sprintf("%s.a[%d]", t, i))
			} else {
				vs = append(vs, fmt.Sprintf("%s.F%d", t, i))
			}
		}
	}
	for i, e := range s.Targets {
		_, set := g.place(e)
		set(vs[i])
	}
}

// simple code has no side effects and does not depend on evaluation order.
func simple(s string) bool {
	for i := 0; i < len(s); i++ {
		if !isIdent(s[i]) {
			_, err := strconv.ParseFloat(s, 64)
			_, err2 := strconv.Unquote(s)
			return err == nil || err2 == nil
		}
	}
	return true
}

// --- expressions ---

// exprs evaluates several operands in order. If a later one needs statements, the earlier
// ones are saved in variables first.
func (g *gen) exprs(xs ...Expr) []string {
	var out []string
	saved := 0 // operands before this one are already in variables
	for i, x := range xs {
		mark := len(g.lines)
		s := g.expr(x)
		// Go does not say whether "a.n" in "a.n + f()" is read before or after the call.
		if len(g.lines) > mark || i > saved && impure(x) && slices.ContainsFunc(xs[saved:i], unstable) {
			extra := slices.Clone(g.lines[mark:])
			g.lines = g.lines[:mark]
			for j := saved; j < i; j++ {
				if xt := prune(xs[j].Type()); !literal(xs[j]) && xt.K != kVoid && xt.K != kNever {
					t := g.tmp()
					g.emit("var %s %s = %s", t, g.typ(xt), out[j])
					out[j] = t
				}
			}
			saved = i
			g.lines = append(g.lines, extra...)
		}
		out = append(out, s)
	}
	return out
}

// unstable operands read variables when Go gets to them, not at a fixed moment.
func unstable(e Expr) bool {
	if c, ok := e.(*Call); ok && c.Impure {
		return false // calls keep their order
	}
	return !literal(e)
}

// impure reports whether evaluating e may call a function that changes something.
func impure(e Expr) bool {
	found := false
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() || found {
				return
			}
			switch x := v.Interface().(type) {
			case *Call:
				found = found || x.Impure
			case *Lambda, *Sym, *Type, *Variant, *big.Int:
				return
			}
			walk(v.Elem())
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		}
	}
	walk(reflect.ValueOf(e))
	return found
}

// safe reports whether computing e surely cannot fail. What it does not know may fail.
func safe(e Expr) bool {
	switch x := e.(type) {
	case *Ident:
		return !x.Unwrap && x.alt == nil
	case *Call:
		if f, ok := x.Fn.(*Field); ok && x.method == nil && len(x.Args)+len(x.Named) == 0 && prune(f.X.Type()).K == kStr {
			return (f.Name == "lower" || f.Name == "upper" || f.Name == "strip") && safe(f.X)
		}
		return x.isLen && len(x.argv) == 1 && safe(x.argv[0])
	}
	return literal(e)
}

func literal(e Expr) bool {
	switch e.(type) {
	case *IntLit, *StrLit, *FloatLit, *BoolLit, *NoneLit, *Lambda:
		return true
	}
	return false
}

// computed reports whether e uses anything that is not written in it, so that Go surely cannot compute it
// when it compiles.
func computed(e Expr) (yes bool) {
	visit(e, func(n any) bool {
		switch n := n.(type) {
		case *Ident:
			yes = yes || n.Sym != nil
		case *Field, *Index:
			yes = true
		}
		return !yes
	})
	return
}

// constFloat computes a float expression that is made of literals only. Go computes such an expression
// when it compiles, but refuses a result that is out of range and has no negative zero, where the
// program must get inf and -0.0 as it would from the same values at run time.
func constFloat(e Expr) (v float64, ok bool) {
	switch e := e.(type) {
	case *FloatLit:
		v, err := strconv.ParseFloat(e.Text, 64)
		return v, err == nil || math.IsInf(v, 0)
	case *IntLit:
		f, _ := new(big.Float).SetInt(e.V).Float64()
		return f, true
	case *Conv:
		if e.Kind == "float" {
			return constFloat(e.X)
		}
	case *Unary:
		if v, ok := constFloat(e.X); ok && e.Op == "-" {
			return -v, true
		}
	case *Binary:
		l, ok1 := constFloat(e.L)
		r, ok2 := constFloat(e.R)
		if ok1 && ok2 && e.Type() != nil && prune(e.Type()).K == kFloat {
			switch e.Op {
			case "+":
				return l + r, true
			case "-":
				return l - r, true
			case "*":
				return l * r, true
			}
		}
	}
	return 0, false
}

// expr returns Go code for the value of e. What never returns, such as fail(...), becomes a statement of
// its own, and any value of the right type stands in its place.
func (g *gen) expr(e Expr) string {
	x, t := bare(e), e.Type()
	if !endsIn(x) {
		return g.run(e)
	}
	g.emit("%s", g.run(x))
	if cv, ok := e.(*Conv); ok && cv.Go != nil {
		return "(*new(" + g.goT(cv.Go) + "))"
	}
	return "(*new(" + g.typ(t) + "))"
}

// run is expr for an expression that stands where a statement may: one that never returns stays as it is.
func (g *gen) run(e Expr) string {
	switch e.(type) {
	case *FloatLit, *Unary, *Binary:
		if v, ok := constFloat(e); ok && e.Type() != nil && prune(e.Type()).K == kFloat {
			switch {
			case math.IsInf(v, 0):
				return fmt.Sprintf("math.Inf(%d)", int(math.Copysign(1, v)))
			case math.IsNaN(v):
				return "math.NaN()"
			case v == 0 && math.Signbit(v):
				return "math.Copysign(0, -1)"
			}
		} else if e.Type() != nil && prune(e.Type()).K == kFloat && !computed(e) {
			// 1e308 * float(7), -float(0), pi * 1e308: Go may compute it too, so it becomes calls
			switch e := e.(type) {
			case *Unary:
				return "fneg(" + g.expr(e.X) + ")"
			case *Binary:
				if fn := map[string]string{"+": "fadd", "-": "fsub", "*": "fmul"}[e.Op]; fn != "" && e.goT == nil {
					return fn + "(" + strings.Join(g.exprs(e.L, e.R), ", ") + ")"
				}
			}
		}
	}
	switch e := e.(type) {
	case *Raw:
		return e.Code
	case *IntLit:
		if prune(e.t).K == kBig {
			return "bigLit(" + strconv.Quote(e.V.String()) + ")"
		}
		if e.V.IsInt64() && e.V.Int64() == -1<<63 {
			return "math.MinInt64"
		}
		return e.V.String()
	case *FloatLit:
		return "float64(" + e.Text + ")"
	case *StrLit:
		return strconv.Quote(e.V)
	case *BoolLit:
		return strconv.FormatBool(e.V)
	case *NoneLit:
		return "(" + g.typ(e.t) + "{})"
	case *FStr:
		if e.Html {
			return g.htmlCode(e)
		}
		return g.fstr(e)
	case *Ident:
		switch {
		case e.alt != nil:
			return g.expr(e.alt)
		case e.code != "":
			return e.code
		case e.Unwrap:
			return g.variable(e.Sym) + ".get()"
		}
		return g.variable(e.Sym)
	case *Field:
		switch {
		case e.alt != nil:
			return g.expr(e.alt)
		case e.code != "":
			return e.code
		case e.goCode != nil:
			return e.goCode(g)
		}
		s := g.expr(e.X)
		if e.partial != nil {
			s = "partialGet(" + s + ".has[" + strconv.Quote(e.Name) + "], " + s + ".v.F_" + e.Name + ")"
			if prune(e.partial).K == kOpt {
				s = "flat(" + s + ")"
			}
		} else if e.goVar != nil {
			s = g.goFieldGet(e, s)
		} else if e.tuple >= 0 {
			s += fmt.Sprintf(".F%d", e.tuple)
		} else {
			s += ".F_" + e.Name
		}
		if e.Unwrap {
			s += ".get()"
		}
		return g.own(e, e.borrowed, s)
	case *ListLit:
		return "(&" + g.typ(e.t)[1:] + "{a: []" + g.typ(prune(e.t).Args[0]) + "{" + strings.Join(g.exprs(e.Xs...), ", ") + "}})"
	case *SetLit:
		return "setOf(" + strings.Join(g.typed(prune(e.t).Args[0], g.exprs(e.Xs...)), ", ") + ")"
	case *MapLit:
		t := prune(e.t)
		if len(e.Keys) == 0 {
			return g.empty(t)
		}
		var all []Expr
		for i := range e.Keys {
			all = append(all, e.Keys[i], e.Vals[i])
		}
		s := g.exprs(all...)
		m := g.tmp()
		g.emit("%s := %s", m, g.empty(t))
		for i := 0; i < len(s); i += 2 {
			g.emit("%s.set(%s, %s)", m, s[i], s[i+1])
		}
		return m
	case *TupleLit:
		return "(" + g.typ(e.t) + "{" + strings.Join(g.exprs(e.Xs...), ", ") + "})"
	case *Unary:
		x := g.expr(e.X)
		big := prune(e.t).K == kBig
		switch {
		case e.Op == "not":
			return "!(" + x + ")"
		case e.Op == "~" && big:
			return "bigNot(" + x + ")"
		case e.Op == "~":
			return "(^" + x + ")"
		case big:
			return "bigNeg(" + x + ")"
		case prune(e.t).K == kInt:
			return "ineg(" + x + ")"
		}
		return "(-" + x + ")"
	case *Binary:
		return g.binary(e)
	case *Logic:
		l := g.expr(e.L)
		mark := len(g.lines)
		r := g.expr(e.R)
		op := map[string]string{"and": "&&", "or": "||"}[e.Op]
		if len(g.lines) == mark {
			return "(" + l + " " + op + " " + r + ")"
		}
		extra := slices.Clone(g.lines[mark:])
		g.lines = g.lines[:mark]
		t := g.tmp()
		g.emit("%s := %s", t, l)
		g.emit("if %s%s {", map[string]string{"and": "", "or": "!"}[e.Op], t)
		g.lines = append(g.lines, extra...)
		g.emit("%s = %s", t, r)
		g.emit("}")
		return t
	case *Compare:
		return g.compare(e)
	case *Coalesce:
		x := g.expr(e.X)
		t, res := g.tmp(), g.tmp()
		isOpt := prune(e.t).K == kOpt
		g.emit("%s := %s", t, x)
		g.emit("var %s %s", res, g.typ(e.t))
		if isOpt {
			g.emit("if %s.ok { %s = %s } else {", t, res, t)
		} else {
			g.emit("if %s.ok { %s = %s.v } else {", t, res, t)
		}
		d := g.run(bare(e.D))
		if endsIn(e.D) {
			g.emit("%s", d)
		} else {
			g.emit("%s = %s", res, d)
		}
		g.emit("}")
		return res
	case *Unwrap:
		return g.own(e, e.borrowed, g.expr(e.X)+".get()")
	case *Index:
		if t := prune(e.X.Type()); t.K == kTuple {
			return g.expr(e.X) + ".F" + e.I.(*IntLit).V.String()
		}
		a := g.exprs(e.X, e.I)
		neg := false
		if l, ok := e.I.(*IntLit); ok {
			neg = l.V.Sign() < 0
		} else if prune(e.X.Type()).K == kList && !computed(e.I) {
			// xs[max(-9, -3)], xs[0 - 1]: Go would refuse a bad one when it compiles, or name another number
			return g.own(e, e.borrowed, "listAt("+a[0]+", "+a[1]+")")
		}
		switch prune(e.X.Type()).K {
		case kMap:
			return g.own(e, e.borrowed, a[0]+".at("+a[1]+")")
		case kStr:
			if neg {
				return "strBack(" + a[0] + ", " + a[1] + ")"
			}
			return "strAt(" + a[0] + ", " + a[1] + ")"
		}
		if neg {
			return g.own(e, e.borrowed, a[0]+".back("+a[1]+")")
		}
		return g.own(e, e.borrowed, a[0]+".a["+a[1]+"]")
	case *Slice:
		return g.slice(e)
	case *Call:
		if e.emit == nil {
			panic("call without code: " + fmt.Sprint(e.pos))
		}
		if s := e.emit(g, g.exprs(e.argv...)); prune(e.t).K == kFloat {
			return "float64(" + s + ")" // a product at the end of a function that Go inlines must not fuse either
		} else {
			return s
		}
	case *Lambda:
		saved := g.lines
		g.lines = nil
		g.body(e.Body, e.ret)
		body := strings.Join(g.lines, "\n")
		g.lines = saved
		return "func(" + g.params(e.Params) + ") " + g.result(e.ret) + " {\n" + body + "\n}"
	case *If:
		t := g.valueVar(e.t)
		g.ifx(e, t)
		return g.valueOf(e.t, t)
	case *Match:
		t := g.valueVar(e.t)
		g.match(e, t)
		return g.valueOf(e.t, t)
	case *Comp:
		return g.comp(e)
	case *Conv:
		return g.conv(e)
	}
	panic(fmt.Sprintf("gen: %T", e))
}

func (g *gen) valueVar(t *Type) string {
	if k := prune(t).K; k == kNever || k == kVoid {
		return "_"
	}
	v := g.tmp()
	g.emit("var %s %s; _ = %s", v, g.typ(t), v)
	return v
}

func (g *gen) valueOf(t *Type, v string) string {
	if prune(t).K == kNever {
		return "unreachable()"
	}
	return v
}

// typed makes sure untyped Go constants get the right type in generic calls.
func (g *gen) typed(t *Type, xs []string) []string {
	if prune(t).K == kFloat && len(xs) > 0 {
		xs[0] = "float64(" + xs[0] + ")"
	}
	return xs
}

func (g *gen) conv(e *Conv) string {
	x := g.expr(e.X)
	switch e.Kind {
	case "float":
		return "float64(" + x + ")"
	case "text": // Html as the body of a Response
		return "string(" + x + ")"
	case "bigfloat":
		return "bigToFloat(" + x + ")"
	case "big":
		return "bigOf(" + x + ")"
	case "opt":
		return "(" + g.typ(e.t) + "{" + x + ", true})"
	case "togo":
		return g.toGoCode(e.Go, e.X.Type(), x)
	case "gobase":
		return g.fromGo(e.Go.Underlying(), g.goT(e.Go.Underlying())+"("+x+")")
	case "toany":
		return g.anyFn(e.X.Type()) + "(" + x + ")"
	case "goerror":
		return "goError(" + x + ")"
	case "optptr":
		return x + ".v"
	case "list":
		switch prune(e.X.Type()).K {
		case kStr:
			return "strChars(" + x + ")"
		case kMap:
			return x + ".keys()"
		case kSet:
			return "setList(" + x + ")"
		}
	}
	return x
}

func (g *gen) slice(e *Slice) string {
	xs := []Expr{e.X}
	var slot [3]int
	for i, x := range []Expr{e.A, e.B, e.Stp} {
		if x != nil {
			slot[i] = len(xs)
			xs = append(xs, x)
		}
	}
	a := g.exprs(xs...)
	bound := func(i int, x Expr) string {
		if x == nil {
			return "0, noBound"
		}
		if l, ok := x.(*IntLit); ok && l.V.Sign() < 0 {
			return a[slot[i]] + ", fromEnd"
		}
		return a[slot[i]] + ", fromStart"
	}
	step := "1"
	if e.Stp != nil {
		step = a[slot[2]]
	}
	fn := "strSlice"
	if prune(e.X.Type()).K == kList {
		fn = "listSlice"
	}
	return fn + "(" + a[0] + ", " + bound(0, e.A) + ", " + bound(1, e.B) + ", " + step + ")"
}

func (g *gen) goFieldGet(e *Field, x string) string {
	s := x + "." + e.Name
	if mayBeNil(e.goVar, false, "") {
		return "goPtr(" + s + ")"
	}
	return g.fromGo(e.goVar, s)
}

func (g *gen) binary(e *Binary) string {
	s := g.binaryBase(e)
	if e.goT != nil {
		return g.toGoCode(e.goT, goBase(goOf(e.goT)), s)
	}
	return s
}

func (g *gen) binaryBase(e *Binary) string {
	a := g.exprs(e.L, e.R)
	l, r := a[0], a[1]
	t := prune(e.L.Type())
	f := func(name string) string { return name + "(" + l + ", " + r + ")" }
	switch t.K {
	case kInt:
		switch e.Op {
		case "&", "|", "^":
			return "(" + l + " " + e.Op + " " + r + ")"
		}
		if e.Op == "%" || e.Op == "//" {
			if d, ok := e.R.(*IntLit); ok && d.V.Sign() > 0 { // a positive constant needs fewer checks
				return map[string]string{"%": "imodPos", "//": "idivPos"}[e.Op] + "(" + l + ", " + r + ")"
			}
		}
		return f(map[string]string{"+": "iadd", "-": "isub", "*": "imul", "//": "idiv", "%": "imod", "**": "ipow", "<<": "ishl", ">>": "ishr"}[e.Op])
	case kBig:
		return f(map[string]string{"+": "bigAdd", "-": "bigSub", "*": "bigMul", "//": "bigDiv", "%": "bigMod", "**": "bigPow", "<<": "bigShl", ">>": "bigShr", "&": "bigAnd", "|": "bigOr", "^": "bigXor"}[e.Op])
	case kFloat:
		switch e.Op {
		case "+", "-":
			return "(" + l + " " + e.Op + " " + r + ")"
		case "*":
			// Go may fuse x*y + z into one operation with one rounding, and does so on ARM64 but not on
			// x86-64: results would depend on the machine and differ from Python's. The conversion makes Go
			// round the product by itself.
			return "float64(" + l + " * " + r + ")"
		}
		return f(map[string]string{"/": "fdiv", "//": "ffloorDiv", "%": "fmod", "**": "fpow"}[e.Op])
	case kStr:
		if e.Op == "+" {
			return f("strCat")
		}
		return f("strRepeat")
	case kHtml:
		return "(" + l + " + " + r + ")"
	case kList:
		if e.Op == "+" {
			return f("listConcat")
		}
		return f("listRepeat")
	case kSet:
		return l + map[string]string{"|": ".union", "&": ".intersection", "-": ".difference", "^": ".symmetric"}[e.Op] + "(" + r + ")"
	case kBool:
		if e.Op != "^" {
			return f(map[string]string{"&": "both", "|": "either"}[e.Op]) // && and || would not always compute the right side
		}
		return "(" + l + " != " + r + ")"
	}
	panic("binary " + e.Op)
}

func (g *gen) compare(e *Compare) string {
	// a < b < c is a < b and b < c, as in Python: c is only computed if a < b. When computing the later
	// values can neither fail nor do anything, they may as well be computed first, which is plainer code.
	var later func(x Expr) bool
	later = func(x Expr) bool {
		switch x := x.(type) {
		case *IntLit, *FloatLit, *StrLit, *BoolLit:
			return true
		case *Ident:
			return !x.Unwrap && x.alt == nil
		case *Conv:
			return x.Kind == "float" && later(x.X)
		case *Call:
			return x.isLen && len(x.argv) == 1 && later(x.argv[0])
		}
		return false
	}
	if len(e.Xs) == 2 || !slices.ContainsFunc(e.Xs[2:], func(x Expr) bool { return !later(x) }) {
		a := g.exprs(e.Xs...)
		for i := 1; i < len(e.Xs)-1; i++ { // the middle values are used twice
			for j := 0; j <= i && !simple(a[i]); j++ { // and what stands before one that is kept is computed before it
				if !simple(a[j]) {
					t := g.tmp()
					g.emit("var %s %s = %s", t, g.typ(e.Xs[j].Type()), a[j])
					a[j] = t
				}
			}
		}
		var out []string
		for i, op := range e.Ops {
			out = append(out, g.compare1(e, i, op, a[i], a[i+1]))
		}
		if len(out) == 1 {
			return out[0]
		}
		return "(" + strings.Join(out, " && ") + ")"
	}
	res, depth := g.tmp(), 0
	g.emit("%s := false", res)
	g.emit("{")
	a := g.exprs(e.Xs[0], e.Xs[1])
	l, r := a[0], g.tmp()
	if !simple(l) { // the first value is computed before the second
		l = g.tmp()
		g.emit("var %s %s = %s", l, g.typ(e.Xs[0].Type()), a[0])
	}
	g.emit("var %s %s = %s", r, g.typ(e.Xs[1].Type()), a[1])
	for i, op := range e.Ops {
		if i == len(e.Ops)-1 {
			g.emit("%s = %s", res, g.compare1(e, i, op, l, r))
			break
		}
		g.emit("if %s {", g.compare1(e, i, op, l, r))
		depth++
		l, r = r, g.tmp()
		g.emit("var %s %s = %s", r, g.typ(e.Xs[i+2].Type()), g.expr(e.Xs[i+2]))
	}
	g.emit("%s", strings.Repeat("}", depth+1))
	return res
}

func (g *gen) compare1(e *Compare, i int, op, l, r string) string {
	x, y := e.Xs[i], e.Xs[i+1]
	if op == "in" || op == "not in" {
		not := ""
		if op == "not in" {
			not = "!"
		}
		if !simple(l) && !simple(r) && (impure(x) || impure(y) || !safe(x) && !safe(y)) { // the helpers take the right side first, and Go computes it first
			t := g.tmp()
			g.emit("var %s %s = %s", t, g.typ(x.Type()), l)
			l = t
		}
		t := prune(y.Type())
		switch t.K {
		case kStr:
			if x, ok := strings.CutPrefix(r, "str_lower("); ok && closes(x) { // q.lower() in name.lower()
				return not + "strHasLower(" + strings.TrimSuffix(x, ")") + ", " + l + ")"
			}
			return not + "strHas(" + r + ", " + l + ")"
		case kMap:
			return not + r + ".has(" + l + ")"
		case kSet:
			return not + r + ".has(" + l + ")"
		}
		return not + "listHas(" + r + ", " + l + ", " + g.eq(t.Args[0]) + ")"
	}
	if isNone(x) || isNone(y) {
		if isNone(x) {
			x, l = y, r
		}
		if isNone(x) {
			return strconv.FormatBool(op == "==")
		}
		if k := prune(x.Type()).K; k != kOpt {
			if k == kVoid {
				g.emit("%s", l)
			} else if impure(x) { // the answer is known, but what is asked still has to run
				g.emit("_ = %s", l)
			}
			return strconv.FormatBool(op == "!=")
		}
		if op == "==" {
			return "!" + l + ".ok"
		}
		return l + ".ok"
	}
	t := prune(e.ts[i])
	if bx, by := oneByte(x, l), oneByte(y, r); t.K == kStr && bx != "" && by != "" { // s[i] == "a" compares bytes
		return "(" + bx + " " + op + " " + by + ")"
	}
	switch op {
	case "==", "!=":
		if direct(t) {
			if t.K == kTuple {
				l, r = "("+l+")", "("+r+")"
			}
			return "(" + l + " " + op + " " + r + ")"
		}
		s := g.eq(t) + "(" + l + ", " + r + ")"
		if op == "!=" {
			s = "!" + s
		}
		return s
	}
	if t.K == kInt || t.K == kFloat || t.K == kStr {
		return "(" + l + " " + op + " " + r + ")"
	}
	return "(" + g.cmp(t) + "(" + l + ", " + r + ") " + op + " 0)"
}

// closes reports whether the bracket opened before s is closed by its last character.
func closes(s string) bool {
	depth := 1
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			if depth--; depth == 0 {
				return i == len(s)-1
			}
		case '"', '\'', '`':
			return false // strings may contain brackets: don't try
		}
	}
	return false
}

// oneByte returns Go code for a one-byte str as a byte: s[i] or an ASCII literal.
func oneByte(e Expr, code string) string {
	switch e := e.(type) {
	case *StrLit:
		if len(e.V) == 1 && e.V[0] < 128 {
			return fmt.Sprintf("byte(%d)", e.V[0])
		}
	case *Index:
		if prune(e.X.Type()).K == kStr && strings.HasPrefix(code, "strAt(") {
			return "byteAt(" + strings.TrimPrefix(code, "strAt(")
		}
	}
	return ""
}

func (g *gen) ifx(e *If, target string) {
	cond := g.expr(e.Cond)
	g.emit("if %s {", cond)
	g.block(e.Then, target)
	if e.Else != nil {
		g.emit("} else {")
		g.block(e.Else, target)
	}
	g.emit("}")
}

func (g *gen) match(e *Match, target string) {
	v := g.tmp()
	g.emit("var %s %s = %s; _ = %s", v, g.typ(e.X.Type()), g.expr(e.X), v)
	closers := 0
	for _, a := range e.Arms {
		var alts []string
		for _, q := range a.Pats {
			alts = append(alts, g.test(q, v))
		}
		cond := strings.Join(alts, " || ")
		if slices.Contains(alts, "true") {
			cond = "true"
		}
		binds := func() { g.bindArm(a.Pats, v) }
		if a.Guard != nil {
			saved := g.lines
			g.lines = nil
			binds()
			r := g.expr(a.Guard)
			g.emit("return %s", r)
			body := strings.Join(g.lines, "\n")
			g.lines = saved
			cond = "(" + cond + ") && func() bool {\n" + body + "\n}()"
		}
		g.emit("if %s {", cond)
		binds()
		g.block(a.Body, target)
		g.emit("} else {")
		closers++
	}
	g.emit("%s", strings.Repeat("}", closers))
}

// test returns a Go condition for a pattern; path is code for the matched value.
func (g *gen) test(q *Pattern, path string) string {
	pre := ""
	if q.opt {
		pre = path + ".ok && "
		path += ".v"
	}
	s := "true"
	switch q.Kind {
	case "or":
		var parts []string
		for _, sub := range q.Subs {
			parts = append(parts, "("+g.test(sub, path)+")")
		}
		return strings.Join(parts, " || ")
	case "none":
		return "!" + path + ".ok"
	case "lit":
		l := g.expr(q.Lit)
		if t := prune(q.t); direct(t) {
			s = path + " == " + l
		} else {
			s = g.eq(t) + "(" + path + ", " + l + ")"
		}
	case "tuple", "variant":
		var parts []string
		if q.Kind == "variant" {
			parts = append(parts, "is[*"+variantStruct(q.variant)+"]("+path+")")
			path += ".(*" + variantStruct(q.variant) + ")"
		}
		for i, sub := range q.Subs {
			if t := g.test(sub, fmt.Sprintf("%s.F%d", path, i)); t != "true" {
				parts = append(parts, "("+t+")")
			}
		}
		if len(parts) > 0 {
			s = strings.Join(parts, " && ")
		}
	}
	if pre != "" && s == "true" {
		return strings.TrimSuffix(pre, " && ")
	}
	return pre + s
}

// bindArm gives the names of an arm their values. Alternatives that bind names share their variables: those are
// declared first, and then the alternative that matches assigns them.
func (g *gen) bindArm(qs []*Pattern, path string) {
	if len(qs) == 1 && !bindsInAlternatives(qs[0]) {
		g.bindPattern(qs[0], path, ":=")
		return
	}
	var declare func(q *Pattern)
	declare = func(q *Pattern) {
		if q.Kind == "bind" {
			g.emit("var %s %s; _ = %s", q.sym.Go, g.typ(q.sym.t), q.sym.Go)
		}
		for i, s := range q.Subs {
			if q.Kind != "or" || i == 0 {
				declare(s)
			}
		}
	}
	declare(qs[0])
	g.bindOne(qs, path)
}

// bindOne assigns the names of the first alternative that matches; one of them does.
func (g *gen) bindOne(qs []*Pattern, path string) {
	if !bindsNames(qs[0]) {
		return
	}
	for i, q := range qs {
		if i < len(qs)-1 {
			g.emit("if %s {", g.test(q, path))
		}
		g.bindPattern(q, path, "=")
		if i < len(qs)-1 {
			g.emit("} else {")
		}
	}
	g.emit("%s", strings.Repeat("}", len(qs)-1))
}

func bindsInAlternatives(q *Pattern) bool {
	return q.Kind == "or" && bindsNames(q) || slices.ContainsFunc(q.Subs, bindsInAlternatives)
}

func (g *gen) bindPattern(q *Pattern, path, op string) {
	if q.opt {
		path += ".v"
	}
	switch q.Kind {
	case "bind":
		if q.some {
			path += ".v"
		}
		g.emit("%s %s %s; _ = %s", q.sym.Go, op, path, q.sym.Go)
	case "or":
		g.bindOne(q.Subs, path)
	case "tuple", "variant":
		if q.Kind == "variant" {
			path += ".(*" + variantStruct(q.variant) + ")"
		}
		for i, sub := range q.Subs {
			g.bindPattern(sub, fmt.Sprintf("%s.F%d", path, i), op)
		}
	}
}

func (g *gen) comp(e *Comp) string {
	t := prune(e.t)
	res := g.tmp()
	g.emit("%s := %s", res, g.empty(t))
	var rec func(i int)
	rec = func(i int) {
		if i == len(e.Clauses) {
			switch e.Kind {
			case 'm':
				a := g.exprs(e.Key, e.Val)
				g.emit("%s.set(%s, %s)", res, a[0], a[1])
			case 's':
				g.emit("%s.add(%s)", res, g.expr(e.Val))
			default:
				v := g.expr(e.Val)
				g.emit("%s.a = append(%s.a, %s)", res, res, v)
			}
			return
		}
		cl := e.Clauses[i]
		g.loop(cl.In, cl.Names, func() {
			n := 0
			for _, c := range cl.Ifs {
				g.emit("if %s {", g.expr(c))
				n++
			}
			rec(i + 1)
			g.emit("%s", strings.Repeat("}", n))
		})
	}
	rec(0)
	return res
}

func (g *gen) fstr(e *FStr) string {
	var xs []Expr
	for _, q := range e.Parts {
		if q.X != nil {
			xs = append(xs, q.X)
			if q.fs != nil {
				for _, w := range []Expr{q.fs.width, q.fs.prec} {
					if w != nil {
						xs = append(xs, w)
					}
				}
			}
		}
	}
	a := g.exprs(xs...)
	take := func() string { s := a[0]; a = a[1:]; return s }
	var out []string
	for _, q := range e.Parts {
		if q.X == nil {
			out = append(out, strconv.Quote(q.Lit))
			continue
		}
		v := take()
		t := prune(q.X.Type())
		f := q.fs
		if f == nil {
			out = append(out, g.str(t, v))
			continue
		}
		w, p := "0", "-1"
		if f.width != nil {
			w = take()
		}
		if f.prec != nil {
			p = take()
		}
		fn := map[Kind]string{kInt: "fmtInt", kBig: "fmtBig", kFloat: "fmtFloat", kStr: "fmtStr"}[t.K]
		if fn == "" {
			fn, v = "fmtStr", g.str(t, v)
		}
		out = append(out, fmt.Sprintf("%s(%s, spec{fill: %q, align: %d, sign: %d, alt: %v, zero: %v, width: %s, comma: %d, prec: %s, typ: %d})",
			fn, v, f.fill, f.align, f.sign, f.alt, f.zero, w, f.comma, p, f.typ))
	}
	if len(out) == 0 {
		return `""`
	}
	return "(" + strings.Join(out, " + ") + ")"
}
