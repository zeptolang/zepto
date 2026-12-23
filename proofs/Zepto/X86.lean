import Zepto.Arm
/-! x86-64: the bytes that `compile_x86` (`compiler/x86/amd64.zepto`, `encode.zepto`) writes, read back as a program of the common language. What
an instruction means is taken from the manual of the processor (Intel SDM, volume 2); a form that is not listed here is an error.

Locations: rax rcx rdx rbx - - rsi rdi r8-r15 are 0-15 (rsp and rbp hold no values), the low halves of xmm0-xmm15 are 32-47 (nothing here
reads a high half), the flags 64, the word at rsp + 8k is 100 + k, the k-th argument that the caller left on the stack 100000 + k. -/
namespace Zepto
open Std (HashMap HashSet)

/-- Holds a result while the operands are still read. -/
def tmpLoc : Nat := 66

def xKept : List Nat := [3, 12, 13, 14, 15]
def xKilled (out : Nat) : List Nat := [0, 1, 2, 6, 7, 8, 9, 10, 11] ++ (List.range 16).map (· + 32) ++ [flagsLoc, tmpLoc] ++ (List.range out).map slotLoc

/-- Where System V puts arguments, by their class (float or not), and which go on the stack, 8 bytes each. -/
def xArgLocs (stack : Nat → Nat) (cls : List Bool) : List Nat := Id.run do
  let mut out : List Nat := []
  let mut ni := 0
  let mut nf := 0
  let mut ns := 0
  for f in cls do
    if f then
      if nf < 8 then out := (32 + nf) :: out else out := stack ns :: out; ns := ns + 1
      nf := nf + 1
    else
      if ni < 6 then out := [7, 6, 2, 1, 8, 9][ni]! :: out else out := stack ns :: out; ns := ns + 1
      ni := ni + 1
  return out.reverse

structure XCtx where
  code : Array Nat
  rel : HashMap Nat Rel
  words : Nat    -- words from rsp to the saved rbp
  frameAt : Nat  -- the word that `frame 0` of the IR names, in words from rsp
  frameEnd : Nat -- behind the words of the function: the homes and the saved registers
  out : Nat      -- words of the arguments of calls

/-- An operand in the place where memory can stand. -/
inductive Opnd
  | reg (r : Nat)
  | rbp (d : Int)
  | rsp (d : Int)
  | mem (a : Term)

def XCtx.byte (c : XCtx) (i : Nat) : Nat := c.code[i]?.getD 0x100
def XCtx.i8 (c : XCtx) (i : Nat) : Int := signed (c.byte i) 8
def XCtx.u32 (c : XCtx) (i : Nat) : Nat := c.byte i + c.byte (i + 1) <<< 8 + c.byte (i + 2) <<< 16 + c.byte (i + 3) <<< 24
def XCtx.i32 (c : XCtx) (i : Nat) : Int := signed (c.u32 i) 32

def word (v : Int) : Term := .cst (BitVec.ofInt 64 v)

/-- ModRM, SIB and displacement at i: the register, the operand, where the instruction goes on. An address relative to rip must be one that
the linker fills in, and the last of the instruction (`imm`: bytes that follow), as its distance counts from there. -/
def XCtx.modrm (c : XCtx) (i rex imm : Nat) : Except String (Nat × Opnd × Nat) := do
  let m := c.byte i
  let mod := m >>> 6
  let reg := bits m 3 3 + 8 * bits rex 2 1
  let low := bits m 0 3
  if mod = 3 then return (reg, .reg (low + 8 * bits rex 0 1), i + 1)
  if mod = 0 ∧ low = 5 then match c.rel[i + 1]? with
    | some r => if r.kind = 4 ∧ c.u32 (i + 1) = 0 ∧ imm = 0 then return (reg, .mem (.sym r.sym r.add), i + 5) else throw "a wrong address"
    | none => throw "an address at rip that nobody fills in"
  let (base, index, i) := if low = 4 then
      let s := c.byte (i + 1)
      let x := bits s 3 3 + 8 * bits rex 1 1
      (bits s 0 3 + 8 * bits rex 0 1, if x = 4 then none else some (x, s >>> 6), i + 2)
    else (low + 8 * bits rex 0 1, none, i + 1)
  if low = 4 ∧ mod = 0 ∧ base % 8 = 5 then throw "an address without a base"
  if low = 4 ∧ index.isNone ∧ base % 8 ≠ 4 then throw "a longer form than needed"
  let (d, i) := if mod = 0 then ((0 : Int), i) else if mod = 1 then (c.i8 i, i + 1) else (c.i32 i, i + 4)
  match base, index with
  | 5, none => return (reg, .rbp d, i)
  | 4, none => return (reg, .rsp d, i)
  | 5, _ | 4, _ => throw "an index at rsp or rbp"
  | b, none => return (reg, .mem (.op2 .add (.reg b) (word d)), i)
  | b, some (x, s) =>
    if x = 5 then throw "rbp as an index"
    if (s ≠ 0 ∧ s ≠ 3) ∨ mod ≠ (if b = 13 then 1 else 0) then throw "an index of 2 or 4 bytes, or with a displacement"
    let x := if s = 0 then Term.reg x else .op2 .shl (.reg x) (.cst (BitVec.ofNat 64 s))
    return (reg, .mem (.op2 .add (.op2 .add (.reg b) x) (word d)), i)

/-- The place of a value at rbp + d or rsp + d: a home, a saved register, an argument. -/
def XCtx.place (c : XCtx) (write : Bool) : Opnd → Except String Nat
  | .rbp d =>
    if d % 8 ≠ 0 then .error s!"rbp + {d} is no word" else
    if d ≥ 16 then if write then .error "an argument of the caller is written" else .ok (inLoc ((d.toNat - 16) / 8)) else
      let k := (c.words : Int) + d / 8
      if d < 0 ∧ k ≥ c.frameEnd then .ok (slotLoc k.toNat) else .error s!"rbp + {d} is no place for a value"
  | .rsp d => if 0 ≤ d ∧ d % 8 = 0 ∧ d / 8 < c.out then .ok (slotLoc (d.toNat / 8)) else .error s!"rsp + {d} is no place for an argument"
  | _ => .error "no place"

def gpr (r : Nat) : Except String Nat := if r = 4 ∨ r = 5 then .error "rsp or rbp as a value" else .ok r

/-- The 64 bits that the operand of an operation holds, a register or a home; x: a register in its place is an xmm register. -/
def XCtx.read (c : XCtx) (x : Bool) : Opnd → Except String Term
  | .reg r => if x then .ok (.reg (32 + r)) else return .reg (← gpr r)
  | .rbp d => if d < 0 then return .reg (← c.place false (.rbp d)) else .error "an operation on an argument"
  | _ => .error "an operation on memory"

/-- What MOV and MOVSD read from the stack or from memory, and write there. -/
def XCtx.load (c : XCtx) : Opnd → Except String Term
  | .mem a => .ok (.load 0 8 a)
  | .rbp d => return .reg (← c.place false (.rbp d))
  | _ => .error "no place to load from"

def XCtx.store (c : XCtx) (v : Term) : Opnd → Except String Op
  | .mem a => .ok (.store 8 a v)
  | .reg _ => .error "no place to store to"
  | o => return .set (← c.place true o) v

/-- The conditions of jcc, setcc and cmovcc that generated code uses. The rest, like every form of an instruction that no code of
tests/meaning_x86.py contains, is refused: what is read here was compared with two emulators. -/
def jccCodes : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15]
def setCodes : List Nat := [2, 3, 4, 5, 7, 12, 13, 14, 15]
def movCodes : List Nat := [12, 15]

inductive XIns
  | ops (l : List Op)
  | jmp (t : Int)
  | jcc (cc : Nat) (t : Int)
  | call (sym : String)
  | callr (r : Nat)
  | trap

/-- The instruction at i and where the next begins. -/
def XCtx.ins (c : XCtx) (i : Nat) : Except String (XIns × Nat) := do
  let start := i
  let bad {α} : Except String α := throw s!"unknown instruction {(c.code.extract start (start + 12)).toList}"
  let pre := c.byte i
  let (pre, i) := if [0x66, 0xf2, 0xf3].contains pre then (pre, i + 1) else (0, i)
  let rex := c.byte i
  let (rex, i) := if rex >>> 4 = 4 then (rex, i + 1) else (0, i)
  let w := bits rex 3 1 == 1
  let esc := c.byte i == 0x0f
  let i := if esc then i + 1 else i
  let op := c.byte i
  let i := i + 1
  let cc := op % 16
  let flags := Term.reg flagsLoc
  let undefined := Op.any flagsLoc
  -- d = o a b with its flags, or only the flags. After AND, OR, XOR and TEST CF and OF are 0, the others by the result: as after a subtraction of 0.
  let arith (o : Op2) (a b : Term) (put : Option (Term → Except String Op)) : Except String (List Op) := do
    let r := Term.op2 o a b
    let f := match o with | .add => .op2 .xfAdd a b | .sub => .op2 .xfSub a b | .mul => .op2 .xfMul a b | _ => .op2 .xfSub r (.cst 0)
    match put with
    | some p => return [.set flagsLoc f, ← p r]
    | none => return [.set flagsLoc f]
  let toReg (r : Nat) (v : Term) : Except String Op := return .set (← gpr r) v
  let toX (r : Nat) (v : Term) : Op := .set (32 + r) v
  let done (l : List Op) (i : Nat) : Except String (XIns × Nat) := return (.ops l, i)
  let alu (n : Nat) : Except String Op2 := match n with | 0 => .ok .add | 1 => .ok .or | 4 => .ok .and | 5 | 7 => .ok .sub | 6 => .ok .xor | _ => bad
  if pre = 0 ∧ !esc ∧ w then
    if op >>> 3 = 0xb8 >>> 3 then  -- MOV r64, imm64
      return ← done [← toReg (op % 8 + 8 * bits rex 0 1) (.cst (BitVec.ofNat 64 (c.u32 i + c.u32 (i + 4) <<< 32)))] (i + 8)
    if op = 0x99 then return ← done [.set 2 (.op2 .sar (.reg 0) (.cst 63))] i  -- CQO: rdx is the sign of rax
    let imm := match op with | 0x83 | 0x6b | 0xc1 => 1 | 0x81 | 0x69 | 0xc7 => 4 | _ => 0
    let (r, o, j) ← c.modrm i rex imm
    let iv := if imm = 1 then c.i8 j else c.i32 j  -- immediates are extended with their sign
    let next := j + imm
    match op, o with
    | 0x03, _ | 0x0b, _ | 0x23, _ | 0x2b, _ | 0x33, _ =>
      return ← done (← arith (← alu (op >>> 3)) (.reg (← gpr r)) (← c.read false o) (some (toReg r))) next
    | 0x3b, _ => return ← done (← arith .sub (.reg (← gpr r)) (← c.read false o) none) next
    | 0x39, _ => return ← done (← arith .sub (← c.read false o) (.reg (← gpr r)) none) next
    | 0x85, .reg m => return ← done (← arith .and (.reg (← gpr m)) (.reg (← gpr r)) none) next
    | 0x8b, .reg m => return ← done [← toReg r (.reg (← gpr m))] next
    | 0x8b, _ => return ← done [← toReg r (← c.load o)] next
    | 0x89, _ => return ← done [← c.store (.reg (← gpr r)) o] next
    | 0x8d, .mem a => return ← done [← toReg r a] next  -- LEA: the address, no memory, no flags
    | 0x8d, .rbp d => if d ≥ 0 then bad else return ← done [← toReg r (.sym frameSym (d + 8 * ((c.words : Int) - c.frameAt)))] next
    | 0x6b, _ | 0x69, _ => return ← done (← arith .mul (← c.read false o) (word iv) (some (toReg r))) next
    | 0x83, _ | 0x81, _ => if r % 8 = 7 then return ← done (← arith .sub (← c.read false o) (word iv) none) next
    | 0xc7, .rbp d => if r % 8 ≠ 0 then bad else return ← done [← c.store (word iv) (.rbp d)] next
    | _, _ => pure ()
    let .reg m := o | bad
    let x := Term.reg (← gpr m)
    match op with
    | 0x83 | 0x81 => return ← done (← arith (← alu (r % 8)) x (word iv) (some (toReg m))) next
    | 0xc7 => if r % 8 ≠ 0 then bad else return ← done [← toReg m (word iv)] next
    | 0xc1 | 0xd1 | 0xd3 =>  -- shifts; the count is taken modulo 64; which flags change depends on it
      let o2 ← match r % 8 with | 4 => pure Op2.shl | 5 => pure .shr | 7 => pure .sar | _ => bad
      let n := if op = 0xc1 then word (c.byte j) else if op = 0xd1 then .cst 1 else .reg 1
      return ← done [undefined, ← toReg m (.op2 o2 x n)] (if op = 0xc1 then j + 1 else j)
    | 0xf7 =>
      match r % 8 with
      | 2 => return ← done [← toReg m (.op1 .not x)] next  -- NOT: no flags
      | 3 => return ← done (← arith .sub (.cst 0) x (some (toReg m))) next  -- NEG: 0 - x, also in the flags
      | 5 => return ← done [undefined, .set tmpLoc (.op2 .mul (.reg 0) x), .set 2 (.op2 .smulh (.reg 0) x), .set 0 (.reg tmpLoc)] next  -- rdx:rax = rax * x
      | 7 => return ← done [undefined, .guard (.op3 .divBad (.reg 2) (.reg 0) x) "#DE" [] {},
          .set tmpLoc (.op3 .divq (.reg 2) (.reg 0) x), .any 2, .set 0 (.reg tmpLoc)] next  -- rdx is the remainder, which no code reads: left open
      | _ => bad
    | _ => bad
  if pre = 0 ∧ !esc then  -- 32 bits (the upper half of the register becomes 0), 8 bits, jumps
    if op >>> 3 = 0xb8 >>> 3 then return ← done [← toReg (op % 8 + 8 * bits rex 0 1) (.cst (BitVec.ofNat 64 (c.u32 i)))] (i + 4)
    if rex = 0 then
      if op >>> 4 = 7 ∧ jccCodes.contains cc then return (.jcc cc (i + 1 + c.i8 i), i + 1)
      if op = 0xeb then return (.jmp (i + 1 + c.i8 i), i + 1)
      if op = 0xe9 then return (.jmp (i + 4 + c.i32 i), i + 4)
      if op = 0xe8 then match c.rel[i]? with
        | some r => if r.kind = 4 ∧ r.add = 0 ∧ c.u32 i = 0 then return (.call r.sym, i + 4) else throw "a call with a wrong address"
        | none => throw "a call of nothing"
    let (r, o, j) ← c.modrm i rex 0
    match op, o with
    | 0x33, .reg m => if m = r then return ← done [undefined, ← toReg r (.cst 0)] j else bad  -- XOR r32, r32 of a register with itself
    | 0x88, .mem (.sym ..) => bad
    | 0x88, .mem a => if r ≥ 4 ∧ rex = 0 then bad else return ← done [.store 1 a (.reg (← gpr r))] j  -- without REX 4-7 are ah ch dh bh
    | 0xff, .reg m => if r % 8 = 2 then return (.callr (← gpr m), j) else bad
    | _, _ => bad
  if pre = 0 ∧ esc then
    if op = 0x0b ∧ rex = 0 then return (.trap, i)
    if op >>> 4 = 8 ∧ rex = 0 ∧ jccCodes.contains cc then return (.jcc cc (i + 4 + c.i32 i), i + 4)
    let (r, o, j) ← c.modrm i rex 0
    if op >>> 4 = 9 then match o with
      -- SETcc r8 changes the low 8 bits; MOVZX r32, r8 of the same register must follow, which clears the others
      | .reg m =>
        if r % 8 ≠ 0 ∨ w ∨ m ≥ 4 ∧ rex = 0 ∨ !setCodes.contains cc then bad
        let k := if c.byte j >>> 4 = 4 then j + 1 else j
        let rex2 := if k = j then 0 else c.byte j
        if c.byte k ≠ 0x0f ∨ c.byte (k + 1) ≠ 0xb6 ∨ bits rex2 3 1 = 1 ∨ m ≥ 4 ∧ rex2 = 0 then bad
        let (r2, o2, j2) ← c.modrm (k + 2) rex2 0
        match o2 with
        | .reg m2 => if m2 = m ∧ r2 = m then return ← done [← toReg m (.op1 (.xflag cc) flags)] j2 else bad
        | _ => bad
      | _ => bad
    if w then match op with
      | 0xaf => return ← done (← arith .mul (.reg (← gpr r)) (← c.read false o) (some (toReg r))) j
      | _ => if op >>> 4 = 4 ∧ movCodes.contains cc then return ← done [← toReg r (.op3 .sel (.op1 (.xflag cc) flags) (← c.read false o) (.reg r))] j else bad
    match op, o with
    | 0xb6, .mem (.sym ..) => bad
    | 0xb6, .mem a => return ← done [← toReg r (.load 0 1 a)] j  -- MOVZX r32, m8
    | 0x28, .reg m => return ← done [toX r (.reg (32 + m))] j  -- MOVAPS
    | 0x54, .reg m => return ← done [toX r (.op2 .and (.reg (32 + r)) (.reg (32 + m)))] j
    | 0x56, .reg m => return ← done [toX r (.op2 .or (.reg (32 + r)) (.reg (32 + m)))] j
    | 0x57, .reg m => return ← done [toX r (if r = m then .cst 0 else .op2 .xor (.reg (32 + r)) (.reg (32 + m)))] j
    | _, _ => bad
  if !esc then bad
  let imm := if op = 0xc2 ∨ op = 0x73 then 1 else 0
  let (r, o, j) ← c.modrm i rex imm
  let x := Term.reg (32 + r)
  match pre, w, op with
  | 0xf2, false, 0x10 => return ← done [toX r (← c.load o)] j  -- MOVSD
  | 0xf2, false, 0x11 => return ← done [← c.store x o] j
  | 0xf2, false, 0x58 => return ← done [toX r (.op2 .fadd x (← c.read true o))] j
  | 0xf2, false, 0x59 => return ← done [toX r (.op2 .fmul x (← c.read true o))] j
  | 0xf2, false, 0x5c => return ← done [toX r (.op2 .fsub x (← c.read true o))] j
  | 0xf2, false, 0x5e => return ← done [toX r (.op2 .fdiv x (← c.read true o))] j
  -- MINSD, MAXSD: the first operand if it is smaller (larger), else the second, also for NaN and for 0.0 and -0.0
  | 0xf2, false, 0x5d => let y ← xmm o; return ← done [toX r (.op3 .sel (.op2 (.frel 1) x y) x y)] j
  | 0xf2, false, 0x5f => let y ← xmm o; return ← done [toX r (.op3 .sel (.op2 (.frel 4) x y) x y)] j
  | 0xf2, false, 0x51 => return ← done [toX r (.op1 .fsqrt (← c.read true o))] j
  | 0xf2, true, 0x2a => return ← done [toX r (.op1 .itof (← c.read false o))] j
  | 0xf2, true, 0x2c => return ← done [← toReg r (.op1 .cvtt (← xmm o))] j
  | 0xf2, false, 0xc2 =>  -- CMPSD: all ones if equal (0), or if not equal or unordered (4), else 0
    let m ← match c.byte j with | 0 => pure 2 | 4 => pure 13 | _ => bad
    return ← done [toX r (.op2 .sub (.cst 0) (.op2 (.frel m) x (← c.read true o)))] (j + 1)
  | 0x66, false, 0x2e => return ← done [.set flagsLoc (.op2 .xfF x (← c.read true o))] j
  | 0x66, true, 0x6e => match o with | .reg m => return ← done [toX r (.reg (← gpr m))] j | _ => bad  -- MOVQ
  | 0x66, true, 0x7e => match o with | .reg m => return ← done [← toReg m x] j | _ => bad
  | 0x66, false, 0x76 => match o with | .reg m => if m = r then return ← done [toX r (.cst (-1))] j else bad | _ => bad  -- PCMPEQD with itself
  | 0x66, false, 0x73 => match o with
    | .reg m => match r with
      | 2 => return ← done [toX m (.op2 .shr (.reg (32 + m)) (← count (c.byte j)))] (j + 1)  -- PSRLQ
      | 6 => return ← done [toX m (.op2 .shl (.reg (32 + m)) (← count (c.byte j)))] (j + 1)  -- PSLLQ
      | _ => bad
    | _ => bad
  | _, _, _ => bad
where
  xmm : Opnd → Except String Term | .reg m => .ok (.reg (32 + m)) | _ => .error "an operation on memory"
  count (n : Nat) : Except String Term := if n < 64 then .ok (.cst (BitVec.ofNat 64 n)) else .error "a shift by 64 or more"

/-- The bytes that push or pop a register. -/
def pushPop (op r : Nat) : List Nat := if r ≥ 8 then [0x41, op + r - 8] else [op + r]
def le32 (v : Int) : List Nat := let n := (BitVec.ofInt 32 v).toNat; [bits n 0 8, bits n 8 8, bits n 16 8, bits n 24 8]

/-- The machine code of f as a program: block i begins at byte i, the last block is where the function begins. The stack is taken to
suffice: the check of `rt_stack_limit` at the start is read and left out. After `rt_try_enter` the code goes on with 0 in rax, or, after an
error, with the message in rax and rbx, r12-r15 as they were (`CPU_TRY_ASM` in `native/rt/sys_x86.h`). At every call rsp is a multiple of 16: it is
8 more than one when the function begins, and the prologue moves it by 8 (rbp) and `8 * words`. Also given: the block where the function
begins, and for each try the block that catches and the byte of its `rt_try_enter`. -/
def x86Prog (f : Fn) : Except String (Prog × Nat × List (Nat × Nat)) := do
  let c := f.code
  let size := c.size
  let mut rel : HashMap Nat Rel := {}
  for r in f.rels do rel := rel.insert r.at_ r
  let posAt ← linesOf f
  if f.rels.any (·.sym == frameSym) then throw "the frame has no name"
  let cls := f.tidy.isFloat
  let calls := f.tidy.blocks.map fun b => sigsOf cls (xArgLocs slotLoc) b.toList
  let out := stackWords (calls.toList.flatMap (·.map (·.args)))
  let ns := f.saved.length
  let words := (ns + f.slots + f.frameWords + out + 1) / 2 * 2
  let frameEnd := words - ns - f.slots
  if words > maxFrame then throw "a frame of more than 512 KB"
  if !c.all (· < 256) then throw "a byte of more than 8 bits"
  let ctx : XCtx := { code := c, rel, words, frameEnd, frameAt := frameEnd - f.frameWords, out }
  let is (i : Nat) (l : List Nat) : Bool := l.zipIdx.all fun (b, k) => c[i + k]? == some b
  -- prologue: push rbp; mov rbp, rsp
  if !is 0 [0x55, 0x48, 0x89, 0xe5] then throw "prologue"
  let mut i := 4
  let mut overflow : Option Int := none
  if is 4 [0x48, 0x3b, 0x25, 0, 0, 0, 0] then  -- cmp rsp, [rt_stack_limit]; jb
    if !(rel[7]?).any (fun r => r.sym == "rt_stack_limit" && r.kind == 4 && r.add == 0) then throw "stack check"
    match ← ctx.ins 11 with
    | (.jcc 2 t, j) => overflow := some t; i := j
    | _ => throw "stack check"
  else if words ≥ 512 ∨ f.tidy.blocks.any (·.any fun i => i.op == "call" || i.op == "callr") then throw "no check of the stack"
  let start := i
  if !is i (f.saved.flatMap (pushPop 0x50)) then throw "prologue: saved registers"
  if !f.saved.all xKept.contains then throw "prologue: a register that calls do not keep"
  i := i + (f.saved.flatMap (pushPop 0x50)).length
  let save (k : Nat) : Nat := slotLoc (words - 1 - k)
  let down := 8 * (words - ns)
  let sub := if down = 0 then [] else if down < 128 then [0x48, 0x83, 0xec, down] else [0x48, 0x81, 0xec] ++ le32 down
  if !is i sub then throw "prologue: rsp"
  i := i + sub.length
  -- epilogue: [lea rsp, [rbp - 8 * ns]]; pop ...; pop rbp; ret, or leave; ret
  let up := if ns > 0 then
      (if down = 0 then [] else if 8 * ns ≤ 128 then [0x48, 0x8d, 0x65, 256 - 8 * ns] else [0x48, 0x8d, 0xa5] ++ le32 (-(8 * ns : Nat)))
        ++ f.saved.reverse.flatMap (pushPop 0x58) ++ [0x5d, 0xc3]
    else if words > 0 then [0xc9, 0xc3] else [0x5d, 0xc3]
  -- all instructions, and where blocks begin
  let mut code : Array (Option (XIns × Nat)) := Array.replicate size none  -- by the byte where it begins; none in `code` and in `rets`: inside of one
  let mut rets : HashSet Nat := {}
  let mut leads : HashSet Nat := HashSet.ofList (start :: f.at_.toList)
  let mut read := if overflow.isSome then 1 else 0  -- how many addresses are read
  let mut j := i
  for _ in [0:size] do
    if j ≥ size then break
    if is j up then rets := rets.insert j; j := j + up.length
    else
      let (x, next) ← ctx.ins j
      for k in [j:next] do if rel.contains k && !({ ctx with rel := rel.erase k }.ins j).toBool then read := read + 1
      -- a function of C with a result of 8 bits leaves anything above al: movzx eax, al must follow if the result is used
      let small := match x with | .call s => f.low8.contains s | _ => false
      let next := if small && is next [0x0f, 0xb6, 0xc0] then next + 3 else next
      code := code.set! j (some (x, next))
      match x with
      | .jmp t => leads := leads.insert t.toNat
      | .jcc _ t => leads := (leads.insert t.toNat).insert next
      | .call "rt_try_enter" => leads := leads.insert next
      | _ => pure ()
      j := next
  if j ≠ size then throw "the last instruction goes beyond the end"
  if read ≠ f.rels.size then throw "an address where no instruction reads one"
  for t in leads do if t ≠ start ∧ ((code[t]?).join).isNone ∧ !rets.contains t then throw s!"a jump into the middle of an instruction or out of the function: {t}"
  -- the calls of the IR, block by block, in the order in which the code has them
  let mut sigs : HashMap Nat (List Sig) := {}
  let mut results : HashMap Nat (Option Bool) := {}
  let mut order : HashSet Nat := {}
  for h : k in [0:f.tidy.blocks.size] do
    let w := f.at_[k]!
    sigs := sigs.insert w ((sigs.getD w []) ++ calls[k]!)
    order := order.insert w
    if let some x := f.tidy.blocks[k].back? then if x.op == "ret" then results := results.insert w (x.a.map cls)
  let mut blocks : Array Block := Array.replicate (size + 1) {}
  let mut stackCall := false
  let mut cur : Option Nat := some start
  let mut ops : List Op := f.saved.zipIdx.reverse.map fun (r, k) => .set (save k) (.reg r)
  let mut todo : List Sig := []
  let mut ret : Option (Option Bool) := none
  let mut more : Array Block := #[]
  let mut sites : List (Nat × Nat) := []
  let close (blocks : Array Block) (cur : Option Nat) (ops : List Op) (exit : Exit) : Array Block :=
    match cur with | some s => blocks.set! s { ops := ops.reverse, exit } | none => blocks
  for _ in [0:size] do
    if i ≥ size then break
    if leads.contains i then
      if cur ≠ some i then
        blocks := close blocks cur ops (.jmp i)
        cur := some i
        ops := []
    if order.contains i then
      if !todo.isEmpty then throw "calls are missing"
      todo := sigs.getD i []
      ret := results[i]?
    if rets.contains i then
      let some r := ret | throw "a return where the IR has none"
      let back := f.saved.zipIdx.map fun (r, k) => Op.set r (.reg (save k))
      blocks := close blocks cur (back ++ ops) (.ret r (((r.map fun _ => resultLoc r).toList ++ xKept).map .reg))
      cur := none; ops := []; i := i + up.length
      continue
    let some (x, next) := code[i]! | throw "no instruction"
    match x with
    | .ops l => ops := l.reverse ++ ops; i := next
    | .jmp t => blocks := close blocks cur ops (.jmp t.toNat); cur := none; ops := []; i := next
    | .jcc cc t => blocks := close blocks cur ops (.br (.op1 (.xflag cc) (.reg flagsLoc)) t.toNat next); cur := none; ops := []; i := next
    | .trap => blocks := close blocks cur ops .trap; cur := none; ops := []; i := next
    | .call _ | .callr _ =>
      let sym := match x with | .call s => some s | _ => none
      let target : List Term := match x with | .callr r => [.reg r] | _ => []
      let behind := i + (match x with | .call _ => 5 | _ => next - i)  -- the place that the call goes back to
      let (line, file) := posAt.getD behind (0, 0)
      match todo with
      | s :: r =>
        if s.sym ≠ sym then throw s!"{repr sym} is called instead of {repr s.sym}"
        if behind = next && s.site.dst.isSome && sym.any f.low8.contains then throw s!"the result of {repr sym} is only in al"
        if sym = some "rt_try_enter" then
          let t := size + 1 + more.size
          more := (more.push { ops := [.set 0 (.cst 0)], exit := .jmp next }).push
            { ops := xKept.map (fun l => .set l (.reg (snapLoc i l))) ++ [.set 0 (.reg excLoc)], exit := .jmp next }
          sites := (t + 1, i) :: sites
          blocks := close blocks cur (xKept.map (fun l => .set (snapLoc i l) (.reg l)) ++ ops) (.enter (.reg 7) { s.site with line, file } t (t + 1))
          cur := none; ops := []
        else ops := .call sym (target ++ s.args.map .reg) (some (resultLoc s.site.dst)) { s.site with line, file } [] :: ops
        todo := r
      | [] => match sym with
        | some "overflow" => ops := .call sym [] none { line, file } [] :: ops
        | some "badIndex" => ops := .call sym [.reg 7, .reg 6] none { line, file, args := [false, false] } [] :: ops
        | some "rt_stack_overflow" =>
          if overflow ≠ some (i : Int) then throw "rt_stack_overflow"
          stackCall := true
          ops := .call sym [] none { line, file } [] :: ops  -- only the check that is left out leads here: the IR has no such call
        | _ => throw s!"{repr sym} is called and the IR does not call it"
      i := next
  blocks := close blocks cur ops .nowhere  -- behind the last byte
  if !todo.isEmpty then throw "calls are missing"
  if overflow.isSome && !stackCall then throw "the check of the stack leads to something else"
  return ({ blocks := blocks.set! size { ops := [], exit := .jmp start } ++ more, killed := xKilled out }, size, sites.reverse)

end Zepto
