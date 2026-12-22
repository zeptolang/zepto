import Zepto.Core
/-! The text that `build/irdump` writes (`proofs/dump/main.zepto`), and what the instructions of the IR mean. -/
namespace Zepto

structure Ins where
  op : String
  dst : Option Nat
  a : Option Nat
  b : Option Nat
  c : Option Nat
  imm : Int
  cond : Cond
  size : Nat
  hdr : Bool
  pos : Nat × Nat  -- line and file
  sym : String
  t : Nat
  e : Nat
  args : List Nat
deriving Repr, Inhabited

/-- The instructions of a function; `float r`: register r holds a float. -/
structure Code where
  float : Array Bool := #[]
  blocks : Array (Array Ins) := #[]
deriving Inhabited

structure Rel where
  at_ : Nat
  kind : Nat
  sym : String
  add : Int
deriving Inhabited

structure Fn where
  name : String := ""
  params : List Nat := []
  hasTry : Bool := false
  frameWords : Nat := 0
  before : Code := {}
  after : Code := {}
  place : Array Nat := #[]  -- which block of `after` block k of `before` is
  home : Array Int := #[]
  out : Nat := 0
  slots : Nat := 0
  saved : List Nat := []
  enter : Nat := 0  -- where the frame is made: the word (ARM64) or byte (x86-64); what stands before it runs without one
  low : Nat := 0    -- words between the stack pointer and the first word of the function there
  at_ : Array Nat := #[]
  code : Array Nat := #[]
  rels : Array Rel := #[]
  lines : Array (Nat × Nat × Nat) := #[]  -- of the calls: the place behind it, line, file
  -- `after` is what `optimize` leaves, `tidy` what the code was made of
  tidy : Code := {}
  place2 : Array (Option Nat) := #[]  -- which block of `tidy` block k of `after` is, if it is one
  insAt : Array Nat := #[]            -- only for x86-64: where the code of each instruction of `tidy` begins
  low8 : List String := []            -- the functions of the runtime that give their result in al only
deriving Inhabited

/-- Whether block j of `tidy` runs before the frame is made, and the function then goes on with others: there the registers have other homes. (If all
its blocks run without a frame, it has none.) -/
def Fn.early (f : Fn) (j : Nat) : Bool := f.at_[j]?.any (· < f.enter) && f.at_.any (· > f.enter)

def reg? (s : String) : Option Nat := s.toNat?

/-- Where a jump has no target: no block has this number. -/
def nowhere : Nat := 2 ^ 32

def cond? : String → Option Cond
  | "eq" => some .eq | "ne" => some .ne | "lt" => some .lt | "le" => some .le | "gt" => some .gt | "ge" => some .ge | "ult" => some .ult | "uge" => some .uge | _ => none

def parseIns (l : String) : Except String Ins :=
  match l.splitOn " " with
  | op :: d :: a :: b :: c :: imm :: cond :: size :: hdr :: line :: file :: sym :: t :: e :: args =>
    match cond? cond with
    | none => .error s!"bad condition: {l}"
    | some cond => .ok {
        op, dst := reg? d, a := reg? a, b := reg? b, c := reg? c, imm := imm.toInt!, cond, size := size.toNat!, hdr := hdr == "1",
        pos := if line.toNat! = 0 then (0, 0) else (line.toNat!, file.toNat!), sym, t := t.toNat?.getD nowhere, e := e.toNat?.getD nowhere,
        args := args.map String.toNat! }
  | _ => .error s!"bad instruction: {l}"

def nums (s : String) : List String := (s.splitOn " ").filter (· ≠ "")

/-- Reads all functions of a dump. -/
def parseDump (text : String) : Except String (Array Fn) := do
  let mut out := #[]
  let mut f : Fn := {}
  let mut low8 : List String := []
  let mut code : Code := {}
  let mut inCode := false
  let mut whole := true
  for l in text.splitOn "\n" do
    if l.isEmpty then continue
    if inCode && l == "block" then code := { code with blocks := code.blocks.push #[] }; continue
    let key := (l.takeWhile (· ≠ ' ')).toString
    let rest := (l.drop (key.length + 1)).toString
    match key with
    | "low8" => low8 := nums rest
    | "func" =>
      if !whole then throw s!"no end of {f.name}"
      whole := false; f := { name := rest, low8 }; inCode := false
    | "params" => f := { f with params := (nums rest).map String.toNat! }
    | "noregs" => f := { f with hasTry := rest == "1" }
    | "before" => code := {}; inCode := true
    | "place" => f := { f with place := ((nums rest).map String.toNat!).toArray }
    | "after" => f := { f with before := code }; code := {}; inCode := true
    | "regs" => code := { code with float := (rest.toList.map (· == 'f')).toArray }
    | "place2" => f := { f with after := code, place2 := ((nums rest).map reg?).toArray }; inCode := false
    | "tidy" => code := {}; inCode := true
    | "home" =>
      f := { f with home := ((nums rest).map String.toInt!).toArray }
      f := if f.place2.isEmpty then { f with after := code, tidy := code, place2 := ((List.range code.blocks.size).map some).toArray }  -- a dump without `tidy`
        else { f with tidy := code }
      inCode := false
    | "low" => f := { f with low := rest.toNat! }
    | "enter" => f := { f with enter := rest.toNat! }
    | "out" => f := { f with out := rest.toNat! }
    | "slots" => f := { f with slots := rest.toNat! }
    | "saved" => f := { f with saved := (nums rest).map String.toNat! }
    | "at" => f := { f with at_ := ((nums rest).map String.toNat!).toArray }
    | "ins" => f := { f with insAt := ((nums rest).map String.toNat!).toArray }
    | "code" => f := { f with code := ((nums rest).map String.toNat!).toArray }
    | "rel" => match nums rest with
      | [a, k, s, d] => f := { f with rels := f.rels.push ⟨a.toNat!, k.toNat!, s, d.toInt!⟩ }
      | _ => throw s!"bad line: {l}"
    | "line" => match nums rest with
      | [a, n, k] => f := { f with lines := f.lines.push (a.toNat!, (n.toNat!, k.toNat!)) }
      | _ => throw s!"bad line: {l}"
    | "end" => whole := true; out := out.push f
    | _ =>
      if key == "frame" && !inCode then f := { f with frameWords := rest.toNat! }
      else
        let i ← parseIns l
        code := { code with blocks := code.blocks.modify (code.blocks.size - 1) (·.push i) }
  if !whole then throw s!"no end of {f.name}"
  return out

def op2Of : String → Option Op2
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul | "and" => some .and | "or" => some .or | "xor" => some .xor
  | "sdiv" => some .sdiv | "shl" => some .shl | "shr" => some .shr | "sar" => some .sar
  | "fadd" => some .fadd | "fsub" => some .fsub | "fmul" => some .fmul | "fdiv" => some .fdiv | "fmin" => some .fmin | "fmax" => some .fmax
  | _ => none

def op1Of : String → Option Op1
  | "not" => some .not | "fneg" => some .fneg | "fabs" => some .fabs | "fsqrt" => some .fsqrt | "ffloor" => some .ffloor | "fceil" => some .fceil
  | "itof" => some .itof | "ftoi" => some .ftoi | _ => none

def op3Of : String → Option Op3
  | "fmadd" => some .fmadd | "fmsub" => some .fmsub | "fnmsub" => some .fnmsub | "fnmadd" => some .fnmadd | _ => none

def Code.isFloat (c : Code) (r : Nat) : Bool := c.float[r]?.getD false

/-- The place of an instruction that calls, and what it passes. -/
def Ins.site (float : Nat → Bool) (i : Ins) : Site := { line := i.pos.1, file := i.pos.2, args := i.args.map float, dst := i.dst.map float }

/-- What one instruction does. A division, a shift by 64 or more and so on mean what the ARM64 instruction does. Without `marks`, a load of
a header word is a load like any other. -/
def Ins.ops (marks : Bool) (float : Nat → Bool) (i : Ins) : Except String (List Op) := do
  let need : Option Nat → Except String Nat := fun r => match r with | some r => .ok r | none => .error s!"{i.op}: an operand is missing"
  let r : Nat → Term := Term.reg
  let imm : Term := .cst (BitVec.ofInt 64 i.imm)
  let b : Term := match i.b with | some b => r b | none => imm
  let overflow (o : Op2) (a b : Term) : Op := .guard (.op2 o a b) "overflow" [] { line := i.pos.1, file := i.pos.2 }
  if i.b.isSome && i.imm != 0 then throw "a number beside the register that takes its place"
  let sym : Except String Term := if i.sym = frameSym then .error "the address of the frame by its name" else .ok (.sym i.sym i.imm)
  match i.op with
  | "nop" => return []
  | "const" | "fconst" => return [.set (← need i.dst) imm]
  | "addr" => return [.set (← need i.dst) (← sym)]
  | "mov" | "fbits" | "bitsf" => let a := r (← need i.a); return [.set (← need i.dst) (if i.hdr && marks then .op1 .known a else a)]
  | "frame" => return [.set (← need i.dst) (.sym frameSym (8 * i.imm))]
  | "set" => return [.set (← need i.dst) (.op2 (.cmp i.cond) (r (← need i.a)) b)]
  | "fset" => return [.set (← need i.dst) (.op2 (.fcmp i.cond) (r (← need i.a)) (r (← need i.b)))]
  | "addv" => return [overflow .ovfAdd (r (← need i.a)) b, .set (← need i.dst) (.op2 .add (r (← need i.a)) b)]
  | "subv" => return [overflow .ovfSub (r (← need i.a)) b, .set (← need i.dst) (.op2 .sub (r (← need i.a)) b)]
  | "mulv" => return [overflow .ovfMul (r (← need i.a)) b, .set (← need i.dst) (.op2 .mul (r (← need i.a)) b)]
  | "neg" => return [.set (← need i.dst) (.op2 .sub (.cst 0) (r (← need i.a)))]
  | "negv" => return [overflow .ovfSub (.cst 0) (r (← need i.a)), .set (← need i.dst) (.op2 .sub (.cst 0) (r (← need i.a)))]
  | "min" => let a := r (← need i.a); let b := r (← need i.b); return [.set (← need i.dst) (.op3 .sel (.op2 (.cmp .lt) a b) a b)]
  | "max" => let a := r (← need i.a); let b := r (← need i.b); return [.set (← need i.dst) (.op3 .sel (.op2 (.cmp .gt) a b) a b)]
  | "bound" =>
    let a := r (← need i.a)
    return [.guard (.op2 (.cmp .uge) a b) "badIndex" [a, b] { line := i.pos.1, file := i.pos.2, args := [false, false] }]
  | "load" | "store" =>
    let a := r (← need i.a)
    let addr : Term := match i.b with
      | some b => if i.size = 1 then .op2 .add a (r b) else .op2 .add a (.op2 .shl (r b) (.cst 3))
      | none => .op2 .add a imm
    if i.op == "store" then return [.store i.size addr (r (← need i.c))]
    return [.set (← need i.dst) (if i.hdr && marks then .hdr 0 addr else .load 0 i.size addr)]
  | "loadg" => return [.set (← need i.dst) (.load 0 8 (← sym))]
  | "storeg" => return [.store 8 (← sym) (r (← need i.a))]
  | "call" => return [.call (some i.sym) (i.args.map r) i.dst (i.site float) []]
  | "callr" => return [.call none (r (← need i.a) :: i.args.map r) i.dst (i.site float) []]
  | op => match op1Of op, op2Of op, op3Of op with
    | some o, _, _ => return [.set (← need i.dst) (.op1 o (r (← need i.a)))]
    | _, some o, _ => return [.set (← need i.dst) (.op2 o (r (← need i.a)) b)]
    | _, _, some o => return [.set (← need i.dst) (.op3 o (r (← need i.a)) (r (← need i.b)) (r (← need i.c)))]
    | _, _, _ => throw s!"no meaning for {op}"

def Ins.isEnter (i : Ins) : Bool := i.op == "call" && i.sym == "rt_try_enter"

/-- `extra`: what a function gives back besides its result (registers that it must leave as they were). -/
def Ins.exit? (float : Nat → Bool) (extra : List Term) (i : Ins) : Option Exit :=
  let b : Term := match i.b with | some b => .reg b | none => .cst (BitVec.ofInt 64 i.imm)
  match i.op with
  | "jmp" => some (.jmp i.t)
  | "br" => i.a.map fun a => .br (.op2 (.cmp i.cond) (.reg a) b) i.t i.e
  | "fbr" => i.a.map fun a => .br (.op2 (.fcmp i.cond) (.reg a) b) i.t i.e
  | "ret" => some (.ret (i.a.map float) ((i.a.map Term.reg).toList ++ extra))
  | "dead" => some .trap
  | _ => none

def Ins.uses (i : Ins) : List Nat := i.a.toList ++ i.b.toList ++ i.c.toList ++ i.args

/-- Registers have smaller numbers: from here on they stand for places that no instruction names (`keptReg`, `excLoc`). -/
def hidden : Nat := 1000000

/-- The instructions of a function as a program; the last block is where it begins. -/
def Code.prog (marks : Bool) (extra : List Term) (c : Code) : Except String Prog := do
  let mut blocks := #[]
  let mut more : Array Block := #[]  -- behind them: after an rt_try_enter, then where its errors arrive
  for b in c.blocks do
    let some last := b.back? | throw "an empty block"
    let some exit := last.exit? c.isFloat extra | throw s!"a block ends in {last.op}"
    let there := match exit with | .jmp t => t < c.blocks.size | .br _ t e => t < c.blocks.size && e < c.blocks.size | _ => true
    if !there then throw "a jump to a block that is not there"
    if last.uses.any (· ≥ hidden) then throw "a register that is none"
    let mut out : Block := { ops := [], exit }
    for i in b.pop.reverse do
      if (i.exit? c.isFloat extra).isSome then throw s!"{i.op} inside a block"
      if (i.dst.toList ++ i.uses).any (· ≥ hidden) then throw "a register that is none"
      if i.isEnter then
        let (some d, [a]) := (i.dst, i.args) | throw "rt_try_enter with other arguments"
        let t := c.blocks.size + more.size
        more := (more.push { out with ops := .set d (.cst 0) :: out.ops }).push { out with ops := .set d (.reg excLoc) :: out.ops }
        out := { ops := [], exit := .enter (.reg a) (i.site c.isFloat) t (t + 1) }
      else out := { out with ops := (← i.ops marks c.isFloat) ++ out.ops }
    blocks := blocks.push out
  if c.blocks.isEmpty then throw "no blocks"
  return { blocks := (blocks ++ more).push { ops := [], exit := .jmp 0 } }

/-- The blocks that catch errors, in the order of the tries. -/
def Prog.handlers (p : Prog) : List Nat := p.blocks.toList.filterMap fun b => match b.exit with | .enter _ _ _ h => some h | _ => none

end Zepto
