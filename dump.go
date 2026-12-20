package main

import (
	"fmt"
	"os"
	"slices"
	"sort"
	"strings"
)

// The compiler's view of one file in plain text, for comparing it with other implementations
// (self/ is one, written in Zepto):
//
//	zepto emit --tokens FILE   one token per line, then the comments
//	zepto emit --ast FILE      the syntax tree, one node per line, children indented; then the syntax errors
//	zepto emit --fmt FILE      the file in the standard style, printed instead of written
//	zepto emit --typed FILE    what the checker found, one line per node: types, the meaning of names,
//	                           conversions, the forms of calls and the facts the generator reads (typed below)
//
// A syntax error prints `error LINE:COL "message" "help"`: instead of the text for --fmt, after what could
// be read for --ast (one for each declaration that is broken), and in place of the token for --tokens. Strings are quoted with \\ \" \n
// \t \r and \xHH for other control bytes; all other bytes are written as they are.

func dumpMain(mode, name string) int {
	if mode == "--typed" {
		var b strings.Builder
		typed(&b, name)
		os.Stdout.WriteString(b.String())
		return 0
	}
	src, err := os.ReadFile(name)
	if err != nil {
		fmt.Fprintln(os.Stderr, "zepto:", err)
		return 2
	}
	var b strings.Builder
	d := &dumper{b: &b}
	var diag *Diag
	switch mode {
	case "--tokens":
		diag = catchSyntax(func() {
			toks, comments := lexAll(string(src), Pos{Line: 1, Col: 1}, false)
			d.tokens(toks, 0)
			for _, c := range comments {
				d.line(0, "comment %d %d %d %s", c.Tok, b2i(c.OwnLine), c.Line, quote(c.Text))
			}
		})
	case "--ast":
		prog, errs := parseFile(string(src), 0)
		d.program(prog)
		for _, e := range errs {
			d.line(0, "error %s %s %s", ps(e.Pos), quote(e.Msg), quote(e.Help))
		}
	case "--fmt":
		var text string
		text, diag = formatSource(string(src))
		b.WriteString(text)
	default:
		fmt.Fprintln(os.Stderr, "zepto: emit takes --tokens, --ast, --fmt or --typed")
		return 2
	}
	if diag != nil {
		b.Reset()
		fmt.Fprintf(&b, "error %d:%d %s %s\n", diag.Pos.Line, diag.Pos.Col, quote(diag.Msg), quote(diag.Help))
	}
	os.Stdout.WriteString(b.String())
	return 0
}

func catchSyntax(f func()) (d *Diag) {
	defer func() {
		if r := recover(); r != nil {
			se, ok := r.(syntaxError)
			if !ok {
				panic(r)
			}
			d = &se.d
		}
	}()
	f()
	return nil
}

func b2i(b bool) int {
	if b {
		return 1
	}
	return 0
}

func quote(s string) string {
	var b strings.Builder
	b.WriteByte('"')
	for i := 0; i < len(s); i++ {
		switch c := s[i]; {
		case c == '\\':
			b.WriteString(`\\`)
		case c == '"':
			b.WriteString(`\"`)
		case c == '\n':
			b.WriteString(`\n`)
		case c == '\t':
			b.WriteString(`\t`)
		case c == '\r':
			b.WriteString(`\r`)
		case c < 0x20 || c == 0x7f:
			fmt.Fprintf(&b, `\x%02x`, c)
		default:
			b.WriteByte(c)
		}
	}
	b.WriteByte('"')
	return b.String()
}

type dumper struct{ b *strings.Builder }

func (d *dumper) line(depth int, format string, args ...any) {
	d.b.WriteString(strings.Repeat("  ", depth))
	fmt.Fprintf(d.b, format, args...)
	d.b.WriteByte('\n')
}

func ps(p Pos) string { return fmt.Sprintf("%d:%d", p.Line, p.Col) }

var kindNames = []string{"eof", "nl", "ident", "keyword", "int", "float", "str", "fstr", "op", "err"}

func (d *dumper) tokens(toks []Token, depth int) {
	for _, t := range toks {
		if t.Kind == tErr {
			d.line(depth, "error %s %s %s", ps(t.Pos), quote(t.Err.Msg), quote(t.Err.Help))
			continue
		}
		d.line(depth, "%s %s %s %d %d %s", kindNames[t.Kind], ps(t.Pos), ps(t.End), t.Off, t.EndOff, quote(t.Text))
		if t.Kind == tFStr {
			d.fparts(t.Parts, depth+1)
		}
	}
}

func (d *dumper) fparts(parts []FPart, depth int) {
	for _, p := range parts {
		if p.Toks == nil {
			d.line(depth, "lit %s", quote(p.Lit))
			continue
		}
		d.line(depth, "hole %s %d", ps(p.Pos), b2i(p.HasFmt))
		d.tokens(p.Toks, depth+1)
		if p.HasFmt {
			d.line(depth+1, "spec")
			d.fparts(p.Spec, depth+2)
		}
	}
}

func (d *dumper) program(p *Program) {
	for _, x := range p.Imports {
		d.line(0, "import %s %s %s", ps(x.Pos), quote(x.Path), quote(x.Name))
	}
	for _, f := range p.Fns {
		d.fn(f, 0)
	}
	for _, s := range p.Structs {
		d.line(0, "struct %s %s table=%d was=%s %s", ps(s.Pos), s.Name, b2i(s.Table), quote(s.Was), ps(s.WasPos))
		for _, f := range s.Fields {
			d.param(f, 1)
		}
		for _, u := range s.Uniques {
			var cols []string
			for _, c := range u.Cols {
				cols = append(cols, c.Name+" "+ps(c.pos))
			}
			d.line(1, "unique %s %s", ps(u.Pos), strings.Join(cols, " "))
		}
		for _, m := range s.Methods {
			d.fn(m, 1)
		}
	}
	for _, e := range p.Enums {
		d.line(0, "enum %s %s", ps(e.Pos), e.Name)
		for _, v := range e.Variants {
			d.line(1, "variant %s %s", ps(v.Pos), v.Name)
			for _, f := range v.Fields {
				d.param(f, 2)
			}
		}
		for _, m := range e.Methods {
			d.fn(m, 1)
		}
	}
	for _, t := range p.Types {
		d.line(0, "type %s %s", ps(t.Pos), t.Name)
		d.typ(t.TE, 1)
	}
	for _, l := range p.Lets {
		d.stmt(l, 0)
	}
	for _, r := range p.Routes {
		d.line(0, "route %s %s %s %d", ps(r.Pos), r.Method, quote(r.Path), r.Status)
		for _, q := range r.Params {
			d.param(q, 1)
		}
		d.typ(r.Ret, 1)
		d.block(r.Body, 1)
	}
	for _, x := range p.Drops {
		d.line(0, "drop %s %s %s %s %s", ps(x.Pos), x.Table, ps(x.TablePos), quote(x.Col), ps(x.ColPos))
	}
	for _, e := range p.Everys {
		d.line(0, "every %s", ps(e.Pos))
		d.expr(e.X, 1)
		d.block(e.Body, 1)
	}
	for _, t := range p.Tests {
		d.line(0, "test %s %s", ps(t.Pos), quote(t.Name))
		d.block(t.Body, 1)
	}
	for _, m := range p.Migrates {
		d.line(0, "migrate %s %s %s", ps(m.Pos), quote(m.Name), ps(m.NamePos))
		if m.Row == nil { // one time, with all tables
			d.line(1, "-")
		} else {
			d.param(m.Row, 1)
		}
		if m.Old == nil {
			d.line(1, "-")
		} else {
			d.param(m.Old, 1)
		}
		d.block(m.Body, 1)
	}
}

func (d *dumper) fn(f *FnDecl, depth int) {
	d.line(depth, "fn %s %s self=%d", ps(f.Pos), f.Name, b2i(f.Self))
	for _, q := range f.Params {
		d.param(q, depth+1)
	}
	d.typ(f.Ret, depth+1)
	d.block(f.Body, depth+1)
}

func (d *dumper) param(q *Param, depth int) {
	d.line(depth, "param %s %s unique=%d was=%s %s ref=%s %s cascade=%d", ps(q.Pos), quote(q.Name), b2i(q.Unique), quote(q.Was), ps(q.WasPos), quote(q.Ref), ps(q.RefPos), b2i(q.Cascade))
	d.typ(q.TE, depth+1)
	d.expr(q.Def, depth+1)
}

func (d *dumper) typ(t TypeExpr, depth int) {
	switch t := t.(type) {
	case nil:
		d.line(depth, "-")
	case *NameType:
		d.line(depth, "tname %s %s", ps(t.pos), t.Name)
	case *GenType:
		d.line(depth, "tgen %s %s", ps(t.pos), t.Kind)
		for _, a := range t.Args {
			d.typ(a, depth+1)
		}
	case *FnType:
		d.line(depth, "tfn %s", ps(t.pos))
		for _, a := range t.Params {
			d.typ(a, depth+1)
		}
		d.typ(t.Ret, depth+1)
	case *RuleType:
		vals := make([]string, len(t.Values))
		for i, v := range t.Values {
			vals[i] = quote(v)
		}
		d.line(depth, "trule %s %s %s %s %s [%s]", ps(t.pos), quote(t.Min), quote(t.Max), quote(t.Pattern), quote(t.Format), strings.Join(vals, " "))
		d.typ(t.Base, depth+1)
	case *PartialType:
		d.line(depth, "tpartial %s", ps(t.pos))
		d.typ(t.Of, depth+1)
	default:
		panic(fmt.Sprintf("dump: type %T", t))
	}
}

func (d *dumper) block(b *Block, depth int) {
	if b == nil {
		d.line(depth, "-")
		return
	}
	d.line(depth, "block %s %s", ps(b.Pos), ps(b.End))
	for _, s := range b.Stmts {
		d.stmt(s, depth+1)
	}
}

func (d *dumper) letPat(q *LetPat, depth int) {
	d.line(depth, "letpat %s %s %d", ps(q.Pos), quote(q.Name), len(q.Subs))
	for _, s := range q.Subs {
		d.letPat(s, depth+1)
	}
}

func (d *dumper) stmt(s Stmt, depth int) {
	switch s := s.(type) {
	case *LetStmt:
		d.line(depth, "let %s", ps(s.pos))
		d.letPat(s.Pat, depth+1)
		d.typ(s.TE, depth+1)
		d.expr(s.X, depth+1)
	case *AssignStmt:
		d.line(depth, "assign %s %s %d", ps(s.pos), quote(s.Op), len(s.Targets))
		for _, t := range s.Targets {
			d.expr(t, depth+1)
		}
		d.expr(s.X, depth+1)
	case *ExprStmt:
		d.line(depth, "do %s", ps(s.pos))
		d.expr(s.X, depth+1)
	case *WhileStmt:
		d.line(depth, "while %s", ps(s.pos))
		d.expr(s.Cond, depth+1)
		d.block(s.Body, depth+1)
	case *ForStmt:
		d.line(depth, "for %s", ps(s.pos))
		d.letPat(s.Pat, depth+1)
		d.expr(s.In, depth+1)
		d.block(s.Body, depth+1)
	case *ReturnStmt:
		d.line(depth, "return %s", ps(s.pos))
		d.expr(s.X, depth+1)
	case *BreakStmt:
		d.line(depth, "break %s", ps(s.pos))
	case *ContinueStmt:
		d.line(depth, "continue %s", ps(s.pos))
	case *TryStmt:
		d.line(depth, "try %s %s", ps(s.pos), quote(s.Name))
		d.block(s.Body, depth+1)
		d.block(s.Catch, depth+1)
	case *BlockStmt:
		d.line(depth, "plain %s", ps(s.pos))
		d.block(s.B, depth+1)
	case *FnStmt:
		d.line(depth, "local %s", ps(s.pos))
		d.fn(s.F, depth+1)
	case *AssertStmt:
		d.line(depth, "assert %s %s", ps(s.pos), quote(s.Text))
		d.expr(s.X, depth+1)
		d.expr(s.Msg, depth+1)
		if s.Call == nil {
			d.line(depth+1, "-")
		} else {
			d.stmt(s.Call, depth+1)
		}
	default:
		panic(fmt.Sprintf("dump: statement %T", s))
	}
}

func (d *dumper) exprs(xs []Expr, depth int) {
	for _, x := range xs {
		d.expr(x, depth)
	}
}

func (d *dumper) expr(x Expr, depth int) {
	switch x := x.(type) {
	case nil:
		d.line(depth, "-")
	case *IntLit:
		d.line(depth, "int %s %s", ps(x.pos), x.V.String())
	case *FloatLit:
		d.line(depth, "float %s %s", ps(x.pos), x.Text)
	case *StrLit:
		d.line(depth, "str %s %s", ps(x.pos), quote(x.V))
	case *BoolLit:
		d.line(depth, "bool %s %t", ps(x.pos), x.V)
	case *NoneLit:
		d.line(depth, "none %s", ps(x.pos))
	case *FStr:
		d.line(depth, "fstr %s html=%d", ps(x.pos), b2i(x.Html))
		d.fmtParts(x.Parts, depth+1)
	case *Ident:
		d.line(depth, "name %s %s", ps(x.pos), x.Name)
	case *ListLit:
		d.line(depth, "list %s %d", ps(x.pos), len(x.Xs))
		d.exprs(x.Xs, depth+1)
	case *TupleLit:
		d.line(depth, "tuple %s %d", ps(x.pos), len(x.Xs))
		d.exprs(x.Xs, depth+1)
	case *SetLit:
		d.line(depth, "set %s %d", ps(x.pos), len(x.Xs))
		d.exprs(x.Xs, depth+1)
	case *MapLit:
		d.line(depth, "map %s %d", ps(x.pos), len(x.Keys))
		for i := range x.Keys {
			d.expr(x.Keys[i], depth+1)
			d.expr(x.Vals[i], depth+1)
		}
	case *Unary:
		d.line(depth, "unary %s %s", ps(x.pos), x.Op)
		d.expr(x.X, depth+1)
	case *Binary:
		d.line(depth, "binary %s %s", ps(x.pos), x.Op)
		d.expr(x.L, depth+1)
		d.expr(x.R, depth+1)
	case *Logic:
		d.line(depth, "logic %s %s", ps(x.pos), x.Op)
		d.expr(x.L, depth+1)
		d.expr(x.R, depth+1)
	case *Compare:
		d.line(depth, "compare %s %s", ps(x.pos), quote(strings.Join(x.Ops, ",")))
		d.exprs(x.Xs, depth+1)
	case *Coalesce:
		d.line(depth, "coalesce %s", ps(x.pos))
		d.expr(x.X, depth+1)
		d.expr(x.D, depth+1)
	case *Unwrap:
		d.line(depth, "unwrap %s", ps(x.pos))
		d.expr(x.X, depth+1)
	case *Index:
		d.line(depth, "index %s", ps(x.pos))
		d.expr(x.X, depth+1)
		d.expr(x.I, depth+1)
	case *Slice:
		d.line(depth, "slice %s", ps(x.pos))
		d.expr(x.X, depth+1)
		d.expr(x.A, depth+1)
		d.expr(x.B, depth+1)
		d.expr(x.Stp, depth+1)
	case *Field:
		d.line(depth, "field %s %s %s", ps(x.pos), x.Name, ps(x.NamePos))
		d.expr(x.X, depth+1)
	case *Call:
		d.line(depth, "call %s %d %d", ps(x.pos), len(x.Args), len(x.Named))
		d.expr(x.Fn, depth+1)
		d.exprs(x.Args, depth+1)
		for _, n := range x.Named {
			d.line(depth+1, "named %s %s", ps(n.Pos), n.Name)
			d.expr(n.X, depth+2)
		}
	case *Lambda:
		d.line(depth, "lambda %s %d", ps(x.pos), len(x.Params))
		for _, q := range x.Params {
			d.param(q, depth+1)
		}
		d.typ(x.Ret, depth+1)
		d.block(x.Body, depth+1)
	case *If:
		d.line(depth, "if %s", ps(x.pos))
		d.expr(x.Cond, depth+1)
		d.block(x.Then, depth+1)
		d.block(x.Else, depth+1)
	case *Match:
		d.line(depth, "match %s %d", ps(x.pos), len(x.Arms))
		d.expr(x.X, depth+1)
		for _, a := range x.Arms {
			d.line(depth+1, "arm %s %d", ps(a.Pos), len(a.Pats))
			for _, q := range a.Pats {
				d.pattern(q, depth+2)
			}
			d.expr(a.Guard, depth+2)
			d.block(a.Body, depth+2)
		}
	case *Comp:
		d.line(depth, "comp %s %c %d", ps(x.pos), x.Kind, len(x.Clauses))
		d.expr(x.Key, depth+1)
		d.expr(x.Val, depth+1)
		for _, c := range x.Clauses {
			d.line(depth+1, "clause %d", len(c.Ifs))
			d.letPat(c.Names, depth+2)
			d.expr(c.In, depth+2)
			d.exprs(c.Ifs, depth+2)
		}
	default:
		panic(fmt.Sprintf("dump: expression %T", x))
	}
}

func (d *dumper) fmtParts(parts []*FmtPart, depth int) {
	for _, p := range parts {
		if p.X == nil {
			d.line(depth, "lit %s", quote(p.Lit))
			continue
		}
		d.line(depth, "hole %d %d", b2i(p.Fmt), len(p.Spec))
		d.expr(p.X, depth+1)
		d.fmtParts(p.Spec, depth+1)
	}
}

func (d *dumper) pattern(q *Pattern, depth int) {
	d.line(depth, "pat %s %s %s %s parens=%d %d", ps(q.Pos), q.Kind, quote(q.Name), quote(q.Enum), b2i(q.Parens), len(q.Subs))
	for _, s := range q.Subs {
		d.pattern(s, depth+1)
	}
	if q.Kind == "lit" {
		d.expr(q.Lit, depth+1)
	}
}

// --- emit --typed ---

// typed checks a program (a file or a folder) as `zepto check` does and prints what the checker wrote
// into the tree, so that another checker can be compared with it. One line per node, sorted by place;
// nothing that the compiler adds itself (the declarations of the prelude, nodes without a place in the
// file). Every line starts with [FILE:]LINE:COL (the file only for a folder) and a word for the node:
//
//	expressions  KIND t=TYPE, and where it applies: n=MEANING of a name (local, param, self, global, fn,
//	             variant, builtin, const, table, type, ? for the name of an enum), u (an optional known
//	             not to be none: unwrapped), b (a part of a row that is only looked at in place),
//	             c=KIND>TYPE,... (the conversions of the value, innermost first: float, big, bigfloat,
//	             opt, list, text), tuple=N, partial; calls: f=FORM (builtin NAME(argument types),
//	             builtin str.NAME(...) and list, map, set, method OWNER.NAME, static OWNER.NAME,
//	             fn NAME, variant ENUM.NAME, struct NAME, table NAME.OP, partial OP, row delete, copy,
//	             value), a=PLACES (the arguments in the order of the parameters, with the receiver first
//	             and the default values that are used), x=FLAGS (I impure, C changes what others see,
//	             r range, e enumerate, i items, l len, s sorts, n a new list); compare ts=TYPES (one for
//	             each operator); lambda r=RESULT; fstr specs=FILL|ALIGN|SIGN|#|0|WIDTH|,|PREC|TYPE;...
//	             and, for html, urls=PART.OFFSET-PART.OFFSET[L];...
//	names        letpat NAME t=T [looks], param NAME t=T, field NAME t=T, pat KIND t=T [v=ENUM.V] [opt] [some]
//	other        block val, assign t=T (the result of x op= y), assert own, route binds=KINDS,
//	             migrate name=N hash=H
//
// and at the end `init NAMES` (the global variables in the order they are computed), `tables` and
// `callbacks`. A program with errors prints `errors`, one that imports Go packages `not compared: import go`.
func typed(b *strings.Builder, path string) {
	files, dir := load(path)
	var prog *Program
	var d *Diags
	for absent := map[string]bool{}; ; { // as compile does: again while more globals turn out to be none later
		n := len(absent)
		prog, d = &Program{Files: files, Dir: dir}, &Diags{}
		for i, f := range files {
			one, errs := parseFile(f.Text, i)
			d.list = append(d.list, errs...)
			prog.add(one)
		}
		if len(d.list) > 0 {
			b.WriteString("errors\n")
			return
		}
		if len(prog.Imports) > 0 {
			b.WriteString("not compared: import go\n")
			return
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
		if len(absent) == n {
			break
		}
	}
	if len(d.list) > 0 {
		b.WriteString("errors\n")
		return
	}
	t := &typer{prog: prog, syms: map[*Sym]string{}, files: files, dir: dir, assigned: map[*Sym]bool{}, globals: map[*Sym]bool{}, tops: map[*FnDecl]bool{}}
	t.program()
	sort.SliceStable(t.lines, func(i, j int) bool {
		p, q := t.lines[i].pos, t.lines[j].pos
		if p != q {
			return p.File < q.File || p.File == q.File && (p.Line < q.Line || p.Line == q.Line && p.Col < q.Col)
		}
		return t.lines[i].text < t.lines[j].text
	})
	var last typedLine
	for _, l := range t.lines {
		if l != last {
			if dir {
				b.WriteString(files[l.pos.File].Name + ":")
			}
			fmt.Fprintf(b, "%d:%d %s\n", l.pos.Line, l.pos.Col, l.text)
		}
		last = l
	}
	var names []string
	for _, l := range prog.Lets {
		names = append(names, letName(l.Pat))
	}
	fmt.Fprintf(b, "init %s\n", strings.Join(names, ","))
	var early []string // globals that may be used before they have their first value: checked when the program runs
	for _, l := range prog.Lets {
		for _, q := range patSyms(l.Pat) {
			if prog.early[q.sym] {
				early = append(early, q.Name)
			}
		}
	}
	if len(early) > 0 {
		fmt.Fprintf(b, "early %s\n", strings.Join(early, ","))
	}
	if prog.usesTables {
		b.WriteString("tables\n")
	}
	if prog.callbacks {
		b.WriteString("callbacks\n")
	}
}

type typedLine struct {
	pos  Pos
	text string
}

func letName(p *LetPat) string {
	if p.Subs == nil {
		return p.Name
	}
	return letName(p.Subs[0])
}

type typer struct {
	prog     *Program
	syms     map[*Sym]string // what each variable is
	lines    []typedLine
	files    []*Source
	dir      bool
	callee   Expr             // the function of the call whose parts are walked
	assigned map[*Sym]bool    // variables that get another value in an assignment
	globals  map[*Sym]bool    // global variables
	tops     map[*FnDecl]bool // functions and methods that are not inside another function
}

// where names a place: LINE:COL, with the file in a folder; - for the prelude.
func (t *typer) where(p Pos) string {
	if p.Line == 0 {
		return "-"
	}
	if t.dir {
		return fmt.Sprintf("%s:%d:%d", t.files[p.File].Name, p.Line, p.Col)
	}
	return ps(p)
}

func (t *typer) add(p Pos, format string, args ...any) {
	if p.Line == 0 {
		return
	}
	t.lines = append(t.lines, typedLine{p, fmt.Sprintf(format, args...)})
}

func tstr(x *Type) string {
	if x == nil {
		return "-"
	}
	return x.String()
}

func (t *typer) program() {
	p := t.prog
	// what each variable is, from where it was declared
	for _, l := range p.Lets {
		for _, q := range patSyms(l.Pat) {
			t.syms[q.sym] = "global"
			t.globals[q.sym] = true
		}
	}
	for _, f := range p.Fns {
		t.tops[f] = true
	}
	visitMethods(p, func(m *FnDecl) { t.tops[m] = true })
	visit(p, func(n any) bool {
		if a, ok := n.(*AssignStmt); ok {
			for _, x := range a.Targets {
				if id, ok := x.(*Ident); ok && id.Sym != nil {
					t.assigned[id.Sym] = true
				}
			}
		}
		return true
	})
	visitMethods(p, func(m *FnDecl) {
		visit(m, func(n any) bool {
			if a, ok := n.(*AssignStmt); ok {
				for _, x := range a.Targets {
					if id, ok := x.(*Ident); ok && id.Sym != nil {
						t.assigned[id.Sym] = true
					}
				}
			}
			return true
		})
	})
	for _, f := range p.Fns {
		if f.sym != nil {
			t.syms[f.sym] = "fn"
		}
	}
	for _, l := range p.Lets {
		t.letPat(l.Pat)
		t.expr(l.X)
	}
	for _, f := range p.Fns {
		if !f.Prelude {
			t.fn(f)
		}
	}
	for _, s := range p.Structs {
		if s.Pos.Line == 0 {
			continue
		}
		for _, q := range s.Fields {
			if q.Pos.Line > 0 && !(s.Table && q.Name == "id" && q.Pos == s.Pos) {
				t.add(q.Pos, "field %s t=%s", q.Name, tstr(q.t))
			}
			t.expr(q.Def)
		}
		for _, m := range s.Methods {
			if !m.Prelude {
				t.fn(m)
			}
		}
	}
	for _, e := range p.Enums {
		if e.Builtin {
			continue
		}
		for _, v := range e.Variants {
			for _, q := range v.Fields {
				t.add(q.Pos, "field %s t=%s", q.Name, tstr(q.t))
				t.expr(q.Def)
			}
		}
		for _, m := range e.Methods {
			t.fn(m)
		}
	}
	for _, r := range p.Routes {
		events := ""
		if r.events {
			events = " events" // the answer is sent bit by bit
		}
		t.add(r.Pos, "route binds=%s%s", strings.Join(r.binds, ","), events)
		for _, q := range r.Params {
			t.param(q)
			if q.callFn != nil { // what fills the parameters of the function that computes it
				var fs []string
				for _, a := range q.args {
					f := a.kind
					if a.kind == "param" {
						f += ":" + a.p.Name
						var cs []string
						for x := a.x; ; {
							cv, ok := x.(*Conv)
							if !ok {
								break
							}
							cs = append([]string{cv.Kind + ">" + tstr(cv.t)}, cs...)
							x = cv.X
						}
						if len(cs) > 0 {
							f += ":" + strings.Join(cs, "+")
						}
					}
					fs = append(fs, f)
				}
				t.add(q.Pos, "fills %s %s", q.Name, strings.Join(fs, ","))
			}
		}
		t.block(r.Body)
	}
	for _, m := range p.Migrates {
		t.add(m.Pos, "migrate name=%s hash=%s", quote(m.Name), m.hash)
		if m.Row != nil {
			t.param(m.Row)
		}
		if m.Old != nil {
			t.param(m.Old)
		}
		t.block(m.Body)
	}
	for _, e := range p.Everys {
		t.expr(e.period.Body.Stmts[0].(*ReturnStmt).X) // the seconds, converted to float in the return of period
		t.block(e.Body)
	}
	for _, x := range p.Tests {
		t.block(x.Body)
	}
}

func (t *typer) fn(f *FnDecl) {
	if f.Self && f.sym != nil {
		t.syms[f.sym] = "self"
	}
	line := "fn " + f.Name + " t=" + tstr(f.t)
	if f.owner != nil {
		line += " owner=" + tstr(f.owner)
	}
	if !t.tops[f] {
		line += " nested" + t.free(f.Params, f.Body)
	}
	t.add(f.Pos, "%s", line)
	for _, q := range f.Params {
		t.param(q)
	}
	t.block(f.Body)
}

func (t *typer) param(q *Param) {
	if q.sym != nil {
		t.syms[q.sym] = "param"
	}
	t.add(q.Pos, "param %s t=%s", q.Name, tstr(q.t))
	t.expr(q.Def)
}

func (t *typer) letPat(p *LetPat) {
	if p.Subs == nil {
		if p.sym != nil {
			if t.syms[p.sym] == "" {
				t.syms[p.sym] = "local"
			}
			looks := ""
			if p.looks {
				looks = " looks"
			}
			t.add(p.Pos, "letpat %s t=%s%s", p.Name, tstr(p.t), looks)
		}
		return
	}
	for _, q := range p.Subs {
		t.letPat(q)
	}
}

func (t *typer) block(b *Block) {
	if b == nil {
		return
	}
	if b.val {
		t.add(b.Pos, "block val")
	}
	for _, s := range b.Stmts {
		t.stmt(s)
	}
}

func (t *typer) stmt(s Stmt) {
	switch s := s.(type) {
	case *LetStmt:
		t.letPat(s.Pat)
		t.expr(s.X)
	case *AssignStmt:
		for _, x := range s.Targets {
			t.expr(x)
		}
		if s.bin != nil { // x op= y: the right side is in the Binary, the left side is a Raw
			t.add(s.pos, "assign t=%s", tstr(s.bin.t))
			t.expr(s.bin.R)
		} else {
			t.expr(s.X)
		}
	case *ExprStmt:
		t.expr(s.X)
	case *WhileStmt:
		t.expr(s.Cond)
		t.block(s.Body)
	case *ForStmt:
		t.letPat(s.Pat)
		t.expr(s.In)
		t.block(s.Body)
	case *ReturnStmt:
		t.expr(s.X)
	case *TryStmt:
		if s.sym != nil {
			t.syms[s.sym] = "local"
		}
		t.block(s.Body)
		t.block(s.Catch)
	case *BlockStmt:
		t.block(s.B)
	case *FnStmt:
		if s.F.sym != nil {
			t.syms[s.F.sym] = "fn"
		}
		t.fn(s.F)
	case *AssertStmt:
		if s.own {
			t.add(s.pos, "assert own")
			t.stmt(s.Call)
		} else {
			t.expr(s.X)
			t.expr(s.Msg)
		}
	}
}

func (t *typer) pattern(q *Pattern) {
	if q.sym != nil {
		t.syms[q.sym] = "local"
	}
	extra := ""
	if q.sym != nil {
		extra += " d=" + t.where(q.sym.pos) // the declaration: the first alternative's, for the others
	}
	if q.variant != nil {
		extra += " v=" + q.variant.enum.Name + "." + q.variant.Name
	}
	if q.opt {
		extra += " opt"
	}
	if q.some {
		extra += " some"
	}
	t.add(q.Pos, "pat %s t=%s%s", q.Kind, tstr(q.t), extra)
	for _, s := range q.Subs {
		t.pattern(s)
	}
	if q.Lit != nil {
		t.expr(q.Lit)
	}
}

var typedKinds = map[string]string{"IntLit": "int", "FloatLit": "float", "StrLit": "str", "BoolLit": "bool", "NoneLit": "none", "FStr": "fstr",
	"Ident": "name", "ListLit": "list", "TupleLit": "tuple", "SetLit": "set", "MapLit": "map", "Unary": "unary", "Binary": "binary",
	"Logic": "logic", "Compare": "compare", "Coalesce": "coalesce", "Unwrap": "unwrap", "Index": "index", "Slice": "slice",
	"Field": "field", "Call": "call", "Lambda": "lambda", "If": "if", "Match": "match", "Comp": "comp"}

// expr prints a node and walks its parts. Conversions the checker put around it are written on it.
func (t *typer) expr(x Expr) {
	if x == nil {
		return
	}
	var convs []string
	for cv, ok := x.(*Conv); ok; cv, ok = x.(*Conv) {
		convs = append([]string{cv.Kind + ">" + tstr(cv.t)}, convs...)
		x = cv.X
	}
	kind := typedKinds[strings.TrimPrefix(fmt.Sprintf("%T", x), "*main.")]
	line := kind + " t=" + tstr(x.Type())
	more := func(s string) { line += " " + s }
	switch e := x.(type) {
	case *Ident:
		more("n=" + t.meaning(e))
		if e.Sym != nil {
			more("d=" + t.where(e.Sym.pos))
		}
		if e.Unwrap {
			more("u")
		}
		if e.alt != nil || e.Sym != nil && e.Sym.fn != nil && x != t.callee {
			more("fv") // a function used as a value
		}
	case *Field:
		if e.alt != nil {
			more("fv")
		}
		if e.Unwrap {
			more("u")
		}
		if e.borrowed {
			more("b")
		}
		if e.tuple >= 0 {
			more(fmt.Sprintf("tuple=%d", e.tuple))
		}
		if e.partial != nil {
			more("partial")
		}
	case *Index:
		if e.borrowed {
			more("b")
		}
		if l, ok := e.I.(*IntLit); ok && e.X.Type() != nil && prune(e.X.Type()).K == kTuple {
			more("tuple=" + l.V.String()) // a negative index is counted from the end already
		}
	case *Unwrap:
		if e.borrowed {
			more("b")
		}
	case *Compare:
		var ts []string
		for _, x := range e.ts {
			ts = append(ts, tstr(x))
		}
		more("ts=" + strings.Join(ts, ";"))
	case *Lambda:
		more("r=" + tstr(e.ret) + t.free(e.Params, e.Body))
	case *FStr:
		var specs []string
		for _, q := range e.Parts {
			if q.X != nil {
				specs = append(specs, specText(q))
			}
		}
		more("specs=" + strings.Join(specs, ";"))
		if e.Html {
			var us []string
			for _, u := range e.urls {
				us = append(us, fmt.Sprintf("%d.%d-%d.%d%s", u.from[0], u.from[1], u.to[0], u.to[1], map[bool]string{true: "L"}[u.list]))
			}
			more("urls=" + strings.Join(us, ";"))
		}
	case *Call:
		more("f=" + t.form(e))
		if a := t.argv(e); a != "" {
			more("a=" + a)
		}
		flags := ""
		for _, f := range []struct {
			on bool
			c  string
		}{{e.Impure, "I"}, {e.Changes, "C"}, {e.rng, "r"}, {e.enum, "e"}, {e.items, "i"}, {e.isLen, "l"}, {e.sortsList, "s"}, {e.freshList, "n"}} {
			if f.on {
				flags += f.c
			}
		}
		if flags != "" {
			more("x=" + flags)
		}
	}
	if len(convs) > 0 {
		more("c=" + strings.Join(convs, ","))
	}
	t.add(x.P(), "%s", line)
	t.parts(x)
}

func specText(q *FmtPart) string {
	s := q.fs
	if s == nil {
		return "-"
	}
	b := func(c byte) string {
		if c == 0 {
			return ""
		}
		return string(c)
	}
	num := func(x Expr) string { // the number that is written, or {} for one that is computed
		if x == nil {
			return ""
		}
		if l, ok := x.(*IntLit); ok && l.pos.Line == 0 {
			return l.V.String()
		}
		return "{}"
	}
	return fmt.Sprintf("%s|%s|%s|%v|%v|%s|%s|%s|%s", quote(s.fill), b(s.align), b(s.sign), b2i(s.alt), b2i(s.zero), num(s.width), b(s.comma), num(s.prec), b(s.typ))
}

// parts walks the parts of an expression as they are written in the source.
func (t *typer) parts(x Expr) {
	switch e := x.(type) {
	case *FStr:
		var walk func(ps []*FmtPart)
		walk = func(ps []*FmtPart) {
			for _, q := range ps {
				t.expr(q.X)
				walk(q.Spec)
			}
		}
		walk(e.Parts)
	case *ListLit:
		t.exprs(e.Xs)
	case *TupleLit:
		t.exprs(e.Xs)
	case *SetLit:
		t.exprs(e.Xs)
	case *MapLit:
		t.exprs(e.Keys)
		t.exprs(e.Vals)
	case *Unary:
		t.expr(e.X)
	case *Binary:
		t.expr(e.L)
		t.expr(e.R)
	case *Logic:
		t.expr(e.L)
		t.expr(e.R)
	case *Compare:
		t.exprs(e.Xs)
	case *Coalesce:
		t.expr(e.X)
		t.expr(e.D)
	case *Unwrap:
		t.expr(e.X)
	case *Index:
		t.expr(e.X)
		t.expr(e.I)
	case *Slice:
		t.expr(e.X)
		t.expr(e.A)
		t.expr(e.B)
		t.expr(e.Stp)
	case *Field:
		t.expr(e.X)
	case *Call:
		arg := func(a Expr) { t.expr(converted(e, a)) }
		saved := t.callee
		t.callee = e.Fn
		t.expr(e.Fn)
		t.callee = saved
		for _, a := range t.sourceArgs(e) {
			arg(a)
		}
		for _, n := range e.Named {
			if n.Pos.Line > 0 {
				arg(n.X)
			}
		}
	case *Lambda:
		for _, q := range e.Params {
			t.param(q)
		}
		t.block(e.Body)
	case *If:
		t.expr(e.Cond)
		t.block(e.Then)
		t.block(e.Else)
	case *Match:
		t.expr(e.X)
		for _, a := range e.Arms {
			for _, q := range a.Pats {
				t.pattern(q)
			}
			t.expr(a.Guard)
			t.block(a.Body)
		}
	case *Comp:
		for _, cl := range e.Clauses {
			t.letPat(cl.Names)
			t.expr(cl.In)
			t.exprs(cl.Ifs)
		}
		t.expr(e.Key)
		t.expr(e.Val)
	}
}

func (t *typer) exprs(xs []Expr) {
	for _, x := range xs {
		t.expr(x)
	}
}

// converted is an argument as it is passed: one that is converted to the type of its parameter is
// converted in argv.
func converted(e *Call, a Expr) Expr {
	for _, w := range e.argv {
		if w != nil && unconvAll(w) == unconvAll(a) {
			return w
		}
	}
	return a
}

func unconvAll(x Expr) Expr {
	for cv, ok := x.(*Conv); ok; cv, ok = x.(*Conv) {
		x = cv.X
	}
	return x
}

// sourceArgs are the plain arguments as written: the checker puts the arguments of min(a, b) into a list
// of its own, and a named indent of to_json among the plain ones.
func (t *typer) sourceArgs(e *Call) []Expr {
	var out []Expr
	for _, a := range e.Args {
		if l, ok := unconvAll(a).(*ListLit); ok && l.pos == e.pos {
			out = append(out, l.Xs...)
			continue
		}
		if slices.ContainsFunc(e.Named, func(n *NamedArg) bool { return n.X == a }) || unconvAll(a).P().Line == 0 {
			continue // a named argument, or one the checker added
		}
		out = append(out, a)
	}
	return out
}

// meaning tells what a name stands for.
func (t *typer) meaning(e *Ident) string {
	if e.Sym != nil {
		if e.Sym.fn != nil {
			return "fn"
		}
		if k := t.syms[e.Sym]; k != "" {
			return k
		}
		return "local"
	}
	switch {
	case e.Name == "pi" || e.Name == "inf":
		return "const"
	case strings.HasPrefix(e.code, "T_"):
		return "table"
	case t.isVariant(e.Name):
		return "variant"
	case isBuiltin(e.Name):
		return "builtin"
	case t.typeNamed(e.Name) != nil:
		return "type"
	}
	return "?"
}

func (t *typer) isVariant(name string) bool {
	for _, en := range t.prog.Enums {
		for _, v := range en.Variants {
			if v.Name == name {
				return true
			}
		}
	}
	return false
}

func (t *typer) typeNamed(name string) *StructDecl {
	for _, s := range t.prog.Structs {
		if s.Name == name {
			return s
		}
	}
	return nil
}

// form tells what kind of call it is, and for a built-in the types of its arguments.
func (t *typer) form(e *Call) string {
	args := func() string {
		var ts []string
		for _, a := range t.sourceArgs(e) {
			ts = append(ts, tstr(converted(e, a).Type()))
		}
		for _, n := range e.Named {
			if n.Pos.Line > 0 {
				ts = append(ts, n.Name+"="+tstr(converted(e, n.X).Type()))
			}
		}
		return "(" + strings.Join(ts, ",") + ")"
	}
	if e.method != nil {
		owner := tstr(e.method.owner)
		if e.method.Self {
			return "method " + owner + "." + e.method.Name
		}
		return "static " + owner + "." + e.method.Name
	}
	switch f := e.Fn.(type) {
	case *Ident:
		switch {
		case f.Sym != nil && f.Sym.fn != nil:
			return "fn " + f.Name
		case f.Sym != nil:
			return "value"
		case t.isVariant(f.Name) && t.typeNamed(f.Name) == nil:
			return "variant " + tstr(e.Type()) + "." + f.Name
		case t.typeNamed(f.Name) != nil:
			return "struct " + f.Name
		case isBuiltin(f.Name):
			return "builtin " + f.Name + args()
		}
	case *Field:
		if id, ok := f.X.(*Ident); ok && id.Sym == nil {
			if s := t.typeNamed(id.Name); s != nil && s.Table {
				return "table " + id.Name + "." + f.Name
			}
			for _, en := range t.prog.Enums {
				if en.Name == id.Name {
					return "variant " + en.Name + "." + f.Name
				}
			}
		}
		if f.X.Type() != nil {
			switch r := prune(f.X.Type()); r.K {
			case kPartial:
				return "partial " + f.Name
			case kStr, kList, kMap, kSet:
				return "builtin " + map[Kind]string{kStr: "str", kList: "list", kMap: "map", kSet: "set"}[r.K] + "." + f.Name + args()
			case kStruct:
				if r.Struct.Table && f.Name == "delete" {
					return "row delete"
				}
				if f.Name == "copy" && !slices.ContainsFunc(r.Struct.Fields, func(q *Param) bool { return q.Name == "copy" }) {
					return "copy"
				}
			}
		}
	}
	return "value"
}

// argv lists what a call evaluates, in order: for a function or method of the program, a struct or a
// variant, the arguments in the order of the parameters with the default values used (the receiver first);
// for a built-in the operands of the code it becomes, with the values the checker adds itself. An
// expression of the program is written as its place, one the checker made by its value: "text", a
// number, true or false, {} (an empty map), [A;B] (a list of the arguments), (A**B).
func (t *typer) argv(e *Call) string {
	var out []string
	for _, a := range e.argv {
		out = append(out, t.operand(e, a))
	}
	return strings.Join(out, ",")
}

func (t *typer) operand(e *Call, a Expr) string {
	if a == nil {
		return "-"
	}
	a = unconvAll(a)
	if a == e.Fn || a.P().Line > 0 && a.P() != e.pos {
		return ps(a.P()) + ":" + nodeText(a)
	}
	switch x := a.(type) {
	case *StrLit:
		return quote(x.V)
	case *IntLit:
		return x.V.String()
	case *BoolLit:
		return fmt.Sprint(x.V)
	case *MapLit:
		return "{}"
	case *ListLit:
		var xs []string
		for _, y := range x.Xs {
			xs = append(xs, t.operand(e, y))
		}
		return "[" + strings.Join(xs, ";") + "]"
	case *Binary:
		return "(" + t.operand(e, x.L) + x.Op + t.operand(e, x.R) + ")"
	}
	return "?"
}

// nodeText names a node an operand stands for: its kind, and for a literal its value, so that a value put in
// its place by the checker would show (`str=""` where the program has an html"..." page).
func nodeText(e Expr) string {
	k := typedKinds[strings.TrimPrefix(fmt.Sprintf("%T", e), "*main.")]
	switch x := e.(type) {
	case *IntLit:
		return k + "=" + x.V.String()
	case *FloatLit:
		return k + "=" + x.Text
	case *StrLit:
		return k + "=" + quote(x.V)
	case *BoolLit:
		return k + "=" + fmt.Sprint(x.V)
	}
	return k
}

// free lists the variables of enclosing functions that a function inside another uses (as the native
// backend finds them, freeVars): NAME@PLACE of the declaration, with ! for one that is assigned somewhere.
func (t *typer) free(params []*Param, body *Block) string {
	declared := map[*Sym]bool{}
	for _, q := range params {
		declared[q.sym] = true
	}
	used := map[*Sym]bool{}
	visit(body, func(n any) bool {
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
		if declared[s] || t.globals[s] || s.fn != nil && t.tops[s.fn] {
			continue
		}
		out = append(out, s)
	}
	if len(out) == 0 {
		return ""
	}
	sort.Slice(out, func(a, b int) bool {
		return before(out[a].pos, out[b].pos) || out[a].pos == out[b].pos && out[a].Name < out[b].Name
	})
	var xs []string
	for _, s := range out {
		x := s.Name + "@" + t.where(s.pos)
		if t.assigned[s] {
			x += "!"
		}
		xs = append(xs, x)
	}
	return " free=" + strings.Join(xs, ",")
}

func ps2(p Pos) string { return ps(p) }
