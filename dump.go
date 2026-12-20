package main

import (
	"fmt"
	"os"
	"strings"
)

// The compiler's view of one file in plain text, for comparing it with other implementations
// (self/ is one, written in Zepto):
//
//	zepto emit --tokens FILE   one token per line, then the comments
//	zepto emit --ast FILE      the syntax tree, one node per line, children indented; then the syntax errors
//	zepto emit --fmt FILE      the file in the standard style, printed instead of written
//
// A syntax error prints `error LINE:COL "message" "help"`: instead of the text for --fmt, after what could
// be read for --ast (one for each declaration that is broken), and in place of the token for --tokens. Strings are quoted with \\ \" \n
// \t \r and \xHH for other control bytes; all other bytes are written as they are.

func dumpMain(mode, name string) int {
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
		fmt.Fprintln(os.Stderr, "zepto: emit takes --tokens, --ast or --fmt")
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
		d.param(m.Row, 1)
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
	d.line(depth, "param %s %s unique=%d was=%s %s", ps(q.Pos), quote(q.Name), b2i(q.Unique), quote(q.Was), ps(q.WasPos))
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
