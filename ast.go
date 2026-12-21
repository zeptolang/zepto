package main

import (
	"go/types"
	"math/big"
)

// Expr is any expression. The checker fills in the type and may wrap nodes in Conv.
type Expr interface {
	P() Pos
	Type() *Type
	setType(*Type)
}

type node struct {
	pos Pos
	t   *Type
}

func (n *node) P() Pos          { return n.pos }
func (n *node) Type() *Type     { return n.t }
func (n *node) setType(t *Type) { n.t = t }

type (
	IntLit struct {
		node
		V *big.Int
	}
	FloatLit struct {
		node
		Text string
	}
	StrLit struct {
		node
		V string
	}
	BoolLit struct {
		node
		V bool
	}
	NoneLit struct{ node }
	FStr    struct {
		node
		Html  bool
		Parts []*FmtPart
		urls  []urlSpan // html: where addresses with values begin
	}
	Ident struct {
		node
		Name   string
		Sym    *Sym
		Unwrap bool   // an optional already checked against none
		code   string // fixed Go code: constants and variants without fields
		alt    Expr   // a function name used as a value becomes a lambda
	}
	// Raw is Go code made by the generator, for x op= y.
	Raw struct {
		node
		Code string
	}
	ListLit struct {
		node
		Xs []Expr
	}
	TupleLit struct {
		node
		Xs []Expr
	}
	SetLit struct {
		node
		Xs []Expr
	}
	MapLit struct {
		node
		Keys, Vals []Expr
	}
	Unary struct {
		node
		Op string
		X  Expr
	}
	Binary struct {
		node
		Op   string
		L, R Expr
		goT  types.Type // the result has this named Go type
	}
	// Logic is and/or, whose right side runs only if needed.
	Logic struct {
		node
		Op   string
		L, R Expr
	}
	// Compare is a chain: X0 op0 X1 op1 X2 ...
	Compare struct {
		node
		Xs  []Expr
		Ops []string
		ts  []*Type // operand type of each comparison
	}
	Coalesce struct {
		node
		X, D Expr
	}
	Unwrap struct {
		node
		X        Expr
		borrowed bool // see Field
	}
	Index struct {
		node
		X, I     Expr
		borrowed bool // see Field
	}
	Slice struct {
		node
		X         Expr
		A, B, Stp Expr // nil when left out
	}
	Field struct {
		node
		X        Expr
		Name     string
		NamePos  Pos
		goCode   func(g *gen) string // a member of a Go package
		goVar    types.Type          // the type of a field of a Go struct
		borrowed bool                // a part of a row that is only looked at in place: no copy is made
		partial  *Type               // a field of a partial value: the type of the field
		Unwrap   bool
		tuple    int // >= 0: tuple element
		code     string
		alt      Expr
	}
	Call struct {
		node
		Fn         Expr
		Args       []Expr
		Named      []*NamedArg
		argv       []Expr // what is evaluated, in order, after checking
		emit       func(g *gen, a []string) string
		rowEmit    func(g *gen, a []string) string // inner emit before inRow wrapped it
		rowField   *Field                          // inRow: the row field accessed/mutated by this call
		rowChanges bool                            // inRow: whether the call changes the row
		rng        bool                            // builtin range(): loops turn it into a counting loop
		enum       bool                            // builtin enumerate()
		items      bool                            // map.items()
		Impure     bool                            // may change something other operands read
		Changes    bool                            // may change something that other requests see
		method     *FnDecl                         // the method of the program that is called
		sortsList  bool                            // xs.sort(...) or sorted(xs, ...)
		isLen      bool
		freshList  bool // the result is a new list
		top        Expr // sorting: only so many elements are needed
	}
	Lambda struct {
		node
		Params []*Param
		Ret    TypeExpr
		Body   *Block
		ret    *Type
	}
	If struct {
		node
		Cond Expr
		Then *Block
		Else *Block // nil if absent
	}
	Match struct {
		node
		X    Expr
		Arms []*Arm
	}
	// Comp is a comprehension; Key is set for maps.
	Comp struct {
		node
		Kind     byte // 'l', 's', 'm'
		Key, Val Expr
		Clauses  []*CompClause
	}
	// Conv is a conversion the checker inserted: int to float, T to T?, any iterable to a list, ...
	Conv struct {
		node
		X    Expr
		Kind string
		Go   types.Type // the Go type on the other side, for conversions at the border
	}
)

type NamedArg struct {
	Name string
	Pos  Pos
	X    Expr
}

type FmtPart struct {
	Lit  string
	X    Expr // nil for literal text
	Spec []*FmtPart
	fs   *fmtSpec
	Fmt  bool
}

type CompClause struct {
	Names *LetPat
	In    Expr
	Ifs   []Expr
}

type Arm struct {
	Pats  []*Pattern
	Guard Expr
	Body  *Block
	Pos   Pos
}

type Pattern struct {
	Kind    string // "wild" "bind" "lit" "variant" "tuple" "none"
	Pos     Pos
	Name    string
	Enum    string // qualified variant
	Parens  bool
	Subs    []*Pattern
	Lit     Expr
	sym     *Sym
	variant *Variant
	t       *Type
	opt     bool // matches inside an optional
	some    bool // binds the value inside an optional that is known not to be none
}

type Param struct {
	Unique  bool   // table columns only
	Ref     string // table columns only: the table whose rows the column names, in `poll_id: Poll.id`
	Cascade bool   // and the row goes when that one is deleted
	RefPos  Pos
	Was     string // table columns only: the name the column had in stored data
	WasPos  Pos
	call    string // route parameters: the function that computes the value
	callFn  *FnDecl
	args    []*routeArg // and what fills its parameters
	Name    string
	Pos     Pos
	TE      TypeExpr // nil if inferred
	Def     Expr
	sym     *Sym
	t       *Type
}

// LetPat is a name or a tuple of patterns on the left of let and for.
type LetPat struct {
	Pos   Pos
	Name  string
	Subs  []*LetPat
	sym   *Sym
	t     *Type
	looks bool // a loop variable over a list of a row that is only looked at: the elements are not copied
}

type Block struct {
	Pos   Pos
	End   Pos
	Stmts []Stmt
	val   bool // the last statement is the block's value
}

type Stmt interface{ SP() Pos }

type sp struct{ pos Pos }

func (s sp) SP() Pos { return s.pos }

type (
	LetStmt struct {
		sp
		Pat *LetPat
		TE  TypeExpr
		X   Expr
	}
	AssignStmt struct {
		sp
		Targets []Expr
		Op      string // "=" or the operator of +=, -=, ...
		X       Expr
		bin     *Binary
	}
	ExprStmt struct {
		sp
		X Expr
	}
	WhileStmt struct {
		sp
		Cond Expr
		Body *Block
	}
	ForStmt struct {
		sp
		Pat  *LetPat
		In   Expr
		Body *Block
	}
	ReturnStmt struct {
		sp
		X Expr
	}
	BreakStmt    struct{ sp }
	ContinueStmt struct{ sp }
	TryStmt      struct {
		sp
		Body  *Block
		Name  string
		Catch *Block
		sym   *Sym
	}
	BlockStmt struct {
		sp
		B *Block
	}
	FnStmt struct {
		sp
		F *FnDecl
	}
	// AssertStmt is `assert x` or `assert x, "message"`. `assert(...)` could also be a call of a function
	// that the program declares itself: then Call is that statement, and the checker decides.
	AssertStmt struct {
		sp
		X, Msg Expr // X is nil if only the call makes sense
		Call   Stmt
		Text   string // as written, for the message
		own    bool   // it is the call
	}
)

type TypeExpr interface{ TP() Pos }

type (
	NameType struct {
		sp
		Name string
	}
	GenType struct { // list, map, set, tuple, optional
		sp
		Kind string
		Args []TypeExpr
	}
	FnType struct {
		sp
		Params []TypeExpr
		Ret    TypeExpr
	}
)

func (t *NameType) TP() Pos { return t.pos }
func (t *GenType) TP() Pos  { return t.pos }
func (t *FnType) TP() Pos   { return t.pos }

type FnDecl struct {
	Prelude bool // added by the compiler
	Pos     Pos
	Name    string
	Self    bool
	Params  []*Param
	Ret     TypeExpr
	Body    *Block
	sym     *Sym
	t       *Type
	owner   *Type
	route   bool // the body of a route
}

type StructDecl struct {
	Table   bool   // rows are stored; the first field is the id
	Was     string // tables only: the name the table had in stored data
	WasPos  Pos
	src     srcRange // the tokens of the declaration
	Pos     Pos
	Name    string
	Fields  []*Param
	Uniques []*UniqueDecl // tables only: unique(a, b)
	Methods []*FnDecl
	t       *Type
}

// UniqueDecl is `unique(poll_id, user_id)` in a table: no two rows have all of these values in common.
type UniqueDecl struct {
	Pos  Pos
	Cols []*Ident
}

type Variant struct {
	Pos    Pos
	Name   string
	Fields []*Param
	enum   *EnumDecl
}

type EnumDecl struct {
	Builtin  bool // the Json enum
	Pos      Pos
	Name     string
	Variants []*Variant
	Methods  []*FnDecl
	t        *Type
}

type TypeDecl struct {
	Pos  Pos
	Name string
	TE   TypeExpr
}

// TestDecl is `test "name" { ... }`.
type TestDecl struct {
	Pos  Pos
	Name string
	Body *Block
	fn   *FnDecl
}

type Program struct {
	words      map[string]bool          // the names that stand in it: they decide which built-in text it gets
	Files      []*Source                // in the order of their numbers in Pos
	Dir        bool                     // a folder was given, not one file
	hint       func(name string) string // help for a name that is not declared, or ""
	Tests      []*TestDecl              // only checked, unless the program is built by `zepto test`
	testing    bool                     // it is
	Routes     []*RouteDecl
	Drops      []*DropDecl
	Migrates   []*MigrateDecl
	Everys     []*EveryDecl // web.go
	usesTables bool
	Imports    []*ImportDecl
	callbacks  bool // Go may call functions of the program
	Fns        []*FnDecl
	Structs    []*StructDecl
	Enums      []*EnumDecl
	Types      []*TypeDecl
	Lets       []*LetStmt
	early      map[*Sym]bool // globals that may be used before they have their first value: see checker.order
}
