import Zepto.IR
/-! ARM64: the words that `compile_arm64` (`compiler/native/arm64.zepto`, `encode.zepto`) writes, read back as a program of the common language.

Locations: x0-x30 are 0-30, d0-d31 are 32-63, the flags 64, the word at sp + 8k is 100 + k, the k-th argument that the caller left on
the stack 100000 + k. What a register that a function must keep holds at entry is register 1000000 + it of the IR side. -/
namespace Zepto
open Std (HashMap HashSet)

def flagsLoc : Nat := 64
def slotLoc (k : Nat) : Nat := 100 + k
def inLoc (k : Nat) : Nat := 100000 + k
/-- Where the value of l stands that `rt_try_enter` at word `site` kept in its frame. Generated code does not write there. -/
def snapLoc (site l : Nat) : Nat := 3000000 + 100 * site + l
def keptReg (l : Nat) : Nat := 1000000 + l
def keptLocs : List Nat := (List.range 10).map (· + 19) ++ (List.range 8).map (· + 40)

/-- What a call may change besides the memory. x18 belongs to the system, which may change it at any time: `armProg` lets nobody read it. -/
def killedByCall (out : Nat) : List Nat :=
  List.range 19 ++ [30] ++ (List.range 8).map (· + 32) ++ (List.range 16).map (· + 48) ++ [flagsLoc] ++ (List.range out).map slotLoc

/-- Where AAPCS64 puts arguments, by their class (float or not), and how many go on the stack, 8 bytes each. -/
def argLocs (stack : Nat → Nat) (cls : List Bool) : List Nat := Id.run do
  let mut out : List Nat := []
  let mut ni := 0
  let mut nf := 0
  let mut ns := 0
  for f in cls do
    if f then
      if nf < 8 then out := (32 + nf) :: out else out := stack ns :: out; ns := ns + 1
      nf := nf + 1
    else
      if ni < 8 then out := ni :: out else out := stack ns :: out; ns := ns + 1
      ni := ni + 1
  return out.reverse

/-- How a call of the IR passes its arguments and takes its result: the locations, and what they are (`Site`: the place comes from the table
of lines, which the errors use). -/
structure Sig where
  sym : Option String
  args : List Nat
  site : Site

/-- The register of a result. -/
def resultLoc (float : Option Bool) : Nat := if float = some true then 32 else 0

/-- Words of the arguments that these calls leave on the stack. -/
def stackWords (l : List (List Nat)) : Nat := l.foldl (fun n l => l.foldl (fun n l => if l ≥ slotLoc 0 then max n (l - slotLoc 0 + 1) else n) n) 0

/-- The calls of an instruction list, in their order. `place`: where the calling convention puts arguments of these classes. -/
def sigsOf (float : Nat → Bool) (place : List Bool → List Nat) (b : List Ins) : List Sig :=
  b.filterMap fun x => if x.op == "call" || x.op == "callr" then
    some { sym := if x.op == "call" then some x.sym else none, args := place (x.args.map float), site := x.site float } else none

def increasing (l : List Nat) : Bool := (l.zip (l.drop 1)).all fun (a, b) => a < b

/-- The table of lines by place. The runtime searches it by halves for the place behind a call. -/
def linesOf (f : Fn) : Except String (HashMap Nat (Nat × Nat)) :=
  if increasing (f.lines.toList.map (·.1)) then .ok (HashMap.ofList f.lines.toList) else .error "the table of lines is not in order"

def bits (w lo n : Nat) : Nat := (w >>> lo) % 2 ^ n
def signed (v n : Nat) : Int := if v < 2 ^ (n - 1) then v else v - 2 ^ n

/-- What the reader needs to know about the function around a word. -/
structure Ctx where
  code : Array Nat
  rel : HashMap Nat Rel
  frameAt : Nat   -- the word that `frame 0` of the IR names, in words from sp
  low : Nat       -- where the words of the function begin: 2 if x29 and x30 lie below them, at sp
  words : Nat     -- where they end
  slotEnd : Nat   -- where the arguments of calls and the homes end
  saveAt : Nat
  args : Nat      -- words from x29 to the arguments that the caller left on the stack; 0: there is no frame, neither sp nor x29 may be used

/-- A register that generated code may change: not x18, x29 (the frame) and x30 (the return address). -/
def writable (r : Nat) : Bool := r < 29 && r ≠ 18

def Ctx.slot (c : Ctx) (off : Nat) : Except String Nat :=
  let k := off / 8
  if off % 8 = 0 ∧ (c.low ≤ k ∧ k < c.slotEnd ∨ (c.saveAt ≤ k ∧ k < c.words)) then .ok (slotLoc k) else .error s!"sp + {off} is no place for a value"

/-- The condition codes that generated code uses; the meaning of the others was never compared with the processor
(tests/meaning.py), so they are refused. -/
def condCodes : List Nat := [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 13]

def flagTest (code : Nat) : Except String Term :=
  if condCodes.contains code then .ok (.op1 (.flag code) (.reg flagsLoc)) else .error s!"condition code {code}"

/-- Whether word w has the field that the linker fills in for an address of this kind (`Rel.kind`), and this reader looks for the address there.
Anywhere else the linker would make another instruction of it. -/
def addressed (w kind : Nat) : Bool :=
  let n := bits w 5 5
  match kind with
  | 0 => w == 0x94000000
  | 1 => w &&& 0xFFFFFFE0 == 0x90000000
  | 2 => w &&& 0xFFFFFC00 == 0x91000000 && n != 31
  | 3 => w &&& 0xFFFFFC00 ∈ [0xF9400000, 0xF9000000, 0xFD400000, 0xFD000000] && n < 29
  | _ => false

/-- One instruction that is no jump and no call. -/
def Ctx.word (c : Ctx) (i : Nat) : Except String (List Op) := do
  let w := c.code[i]!
  let d := bits w 0 5
  let n := bits w 5 5
  let m := bits w 16 5
  let x (r : Nat) : Term := if r = 31 then .cst 0 else .reg r
  let v (r : Nat) : Term := .reg (32 + r)
  let setX (e : Term) : Except String (List Op) := if writable d then .ok [.set d e] else .error s!"x{d} is written"
  let setD (e : Term) : Except String (List Op) := .ok [.set (32 + d) e]
  -- op and flags; with register 31 as the target only the flags
  let flagged (fl o : Op2) (a b : Term) : Except String (List Op) := do
    let f := Op.set flagsLoc (.op2 fl a b)
    if d = 31 then return [f] else return f :: (← setX (.op2 o a b))
  let imm12 : Term := .cst (BitVec.ofNat 64 (bits w 10 12 <<< (if bits w 22 1 = 1 then 12 else 0)))
  -- the address of a memory access with an index; register 31 is sp there
  let base : Except String Term := if n < 29 then .ok (.reg n) else .error s!"memory at x{n} and an index"
  -- mov, arithmetic
  if w &&& 0xFFE00000 = 0x92800000 then return ← setX (.cst (~~~(BitVec.ofNat 64 (bits w 5 16))))
  if w &&& 0xFF800000 = 0xD2800000 then return ← setX (.cst (BitVec.ofNat 64 (bits w 5 16 <<< (16 * bits w 21 2))))
  if w &&& 0xFF800000 = 0xF2800000 then
    let s := 16 * bits w 21 2
    return ← setX (.op2 .or (.op2 .and (x d) (.cst (~~~(BitVec.ofNat 64 (0xFFFF <<< s))))) (.cst (BitVec.ofNat 64 (bits w 5 16 <<< s))))
  if w &&& 0xFFE0FFE0 = 0xAA0003E0 then return ← setX (x m)
  if w &&& 0xFFE0FFE0 = 0xAA2003E0 then return ← setX (.op1 .not (x m))
  if w &&& 0xFFFF0000 = 0x92400000 ∧ bits w 10 6 < 63 then return ← setX (.op2 .and (x n) (.cst (BitVec.ofNat 64 (2 ^ (bits w 10 6 + 1) - 1))))  -- a mask of the low bits
  match w &&& 0xFFE0FC00 with
  | 0x8B000000 => return ← setX (.op2 .add (x n) (x m))
  | 0xCB000000 => return ← setX (.op2 .sub (x n) (x m))
  | 0x8A000000 => return ← setX (.op2 .and (x n) (x m))
  | 0xAA000000 => return ← setX (.op2 .or (x n) (x m))
  | 0xCA000000 => return ← setX (.op2 .xor (x n) (x m))
  | 0xAB000000 => return ← flagged .nzcvAdd .add (x n) (x m)
  | 0xEB000000 => return ← flagged .nzcvSub .sub (x n) (x m)
  | 0x9B007C00 => return ← setX (.op2 .mul (x n) (x m))
  | 0x9B407C00 => return ← setX (.op2 .smulh (x n) (x m))
  | 0x9AC00C00 => return ← setX (.op2 .sdiv (x n) (x m))
  | 0x9AC02000 => return ← setX (.op2 .shl (x n) (x m))
  | 0x9AC02400 => return ← setX (.op2 .shr (x n) (x m))
  | 0x9AC02800 => return ← setX (.op2 .sar (x n) (x m))
  | 0x1E602800 => return ← setD (.op2 .fadd (v n) (v m))
  | 0x1E603800 => return ← setD (.op2 .fsub (v n) (v m))
  | 0x1E600800 => return ← setD (.op2 .fmul (v n) (v m))
  | 0x1E601800 => return ← setD (.op2 .fdiv (v n) (v m))
  | 0x1E605800 => return ← setD (.op2 .fmin (v n) (v m))
  | 0x1E604800 => return ← setD (.op2 .fmax (v n) (v m))
  -- memory at a register and an index
  | 0xF8607800 => return ← setX (.load 0 8 (.op2 .add (← base) (.op2 .shl (x m) (.cst 3))))
  | 0xF8207800 => return [.store 8 (.op2 .add (← base) (.op2 .shl (x m) (.cst 3))) (x d)]
  | 0xFC607800 => return ← setD (.load 0 8 (.op2 .add (← base) (.op2 .shl (x m) (.cst 3))))
  | 0xFC207800 => return [.store 8 (.op2 .add (← base) (.op2 .shl (x m) (.cst 3))) (v d)]
  | 0x38606800 => return ← setX (.load 0 1 (.op2 .add (← base) (x m)))
  | 0x38206800 => return [.store 1 (.op2 .add (← base) (x m)) (x d)]
  | _ => pure ()
  if w &&& 0xFFE00000 = 0xEB800000 then return ← flagged .nzcvSub .sub (x n) (.op2 .sar (x m) (.cst (BitVec.ofNat 64 (bits w 10 6))))
  match w &&& 0xFF800000 with
  | 0x91000000 =>
    if let some r := c.rel[i]? then
      if r.kind = 2 ∧ bits w 10 13 = 0 ∧ n ≠ 31 then return ← setX (.lo r.sym r.add (.reg n)) else throw "a wrong address"
    if n = 31 ∧ c.args = 0 then throw "sp without a frame"
    if n = 31 then return ← setX (.sym frameSym ((bits w 10 12 <<< (if bits w 22 1 = 1 then 12 else 0) : Nat) - 8 * (c.frameAt : Int)))
    if n < 29 then return ← setX (.op2 .add (.reg n) imm12)
  | 0xD1000000 => if n < 29 then return ← setX (.op2 .sub (.reg n) imm12)
  | 0xB1000000 => if n < 29 then return ← flagged .nzcvAdd .add (.reg n) imm12
  | 0xF1000000 => if n < 29 then return ← flagged .nzcvSub .sub (.reg n) imm12
  | _ => pure ()
  if w &&& 0xFFE00C00 = 0x9A800000 then return ← setX (.op3 .sel (← flagTest (bits w 12 4)) (x n) (x m))
  if w &&& 0xFFFF0FE0 = 0x9A9F07E0 then return ← setX (← flagTest (bits w 12 4 ^^^ 1))
  if w &&& 0xFFC00000 = 0xD3400000 then
    let r := bits w 16 6
    let s := bits w 10 6
    if s = 63 then return ← setX (.op2 .shr (x n) (.cst (BitVec.ofNat 64 r)))
    if r = s + 1 then return ← setX (.op2 .shl (x n) (.cst (BitVec.ofNat 64 (63 - s))))
  if w &&& 0xFFC0FC00 = 0x9340FC00 then return ← setX (.op2 .sar (x n) (.cst (BitVec.ofNat 64 (bits w 16 6))))
  -- floats
  match w &&& 0xFFFFFC00 with
  | 0x1E604000 => return ← setD (v n)
  | 0x1E614000 => return ← setD (.op1 .fneg (v n))
  | 0x1E60C000 => return ← setD (.op1 .fabs (v n))
  | 0x1E61C000 => return ← setD (.op1 .fsqrt (v n))
  | 0x1E654000 => return ← setD (.op1 .ffloor (v n))
  | 0x1E64C000 => return ← setD (.op1 .fceil (v n))
  | 0x9E620000 => return ← setD (.op1 .itof (x n))
  | 0x9E780000 => return ← setX (.op1 .ftoi (v n))
  | 0x9E660000 => return ← setX (v n)
  | 0x9E670000 => return ← setD (x n)
  | _ => pure ()
  if w &&& 0xFFE0FC1F = 0x1E602000 then return [.set flagsLoc (.op2 .nzcvF (v n) (v m))]
  let a := bits w 10 5
  match w &&& 0xFFE08000 with
  | 0x1F400000 => return ← setD (.op3 .fmadd (v n) (v m) (v a))
  | 0x1F408000 => return ← setD (.op3 .fmsub (v n) (v m) (v a))
  | 0x1F608000 => return ← setD (.op3 .fnmsub (v n) (v m) (v a))
  | 0x1F600000 => return ← setD (.op3 .fnmadd (v n) (v m) (v a))
  | _ => pure ()
  if w &&& 0xFFFFFFE0 = 0x90000000 then match c.rel[i]? with
    | some r => if r.kind = 1 then return ← setX (.page r.sym r.add) else throw "adrp with another kind of address"
    | none => throw "adrp without an address"
  -- two registers and two words of the frame
  if n = 31 ∧ [0xA9400000, 0xA9000000, 0x6D400000, 0x6D000000].contains (w &&& 0xFFC00000) then
    let float := bits w 30 1 = 1 ∧ bits w 31 1 = 0
    let off := signed (bits w 15 7) 7
    if off < 0 then throw "a pair below sp"
    let l ← c.slot (8 * off.toNat)
    let l' ← c.slot (8 * off.toNat + 8)
    if bits w 22 1 = 1 then
      if d = a then throw "a pair of the same register"
      return ← if float then .ok [.set (32 + d) (.reg l), .set (32 + a) (.reg l')]
        else if writable d ∧ writable a then .ok [.set d (.reg l), .set a (.reg l')] else throw "a pair is written"
    return if float then [.set l (v d), .set l' (v a)] else [.set l (x d), .set l' (x a)]
  -- memory at a register and a number: the frame, the arguments of the caller, or any address
  let off := bits w 10 12
  let size := if w &&& 0xFF000000 = 0x39000000 then 1 else 8
  let known := [0xF9400000, 0xF9000000, 0xFD400000, 0xFD000000, 0x39400000, 0x39000000].contains (w &&& 0xFFC00000)
  if known then
    let float := bits w 26 1 = 1
    let isLoad := bits w 22 1 = 1
    let reg : Term := if float then v d else x d
    if n = 31 then
      if size ≠ 8 then throw "a byte in the frame"
      let l ← c.slot (8 * off)
      if isLoad then return ← if float then setD (.reg l) else setX (.reg l) else return [.set l reg]
    if n = 29 then
      if size = 8 ∧ isLoad ∧ c.args ≠ 0 ∧ off ≥ c.args then return ← if float then setD (.reg (inLoc (off - c.args))) else setX (.reg (inLoc (off - c.args)))
      throw "a wrong access at x29"
    if n = 30 then throw "memory at x30"
    let addr : Term ← match c.rel[i]? with
      | some r => if r.kind = 3 ∧ off = 0 ∧ size = 8 then pure (Term.lo r.sym r.add (.reg n)) else throw "a wrong address"
      | none => pure (.op2 .add (.reg n) (.cst (BitVec.ofNat 64 (off * size))))
    if isLoad then return ← if float then setD (.load 0 size addr) else setX (.load 0 size addr) else return [.store size addr reg]
  -- memory at a register and a number of bytes from -256 to 255 (ldur, stur): the address of a value of an enum has the number of its variant in it
  if [0xF8400000, 0xF8000000, 0xFC400000, 0xFC000000, 0x38400000, 0x38000000].contains (w &&& 0xFFE00C00) then
    if n ≥ 29 then throw s!"memory at x{n} and a number of bytes"
    let size := if bits w 30 2 = 0 then 1 else 8
    let addr := Term.op2 .add (.reg n) (.cst (BitVec.ofInt 64 (signed (bits w 12 9) 9)))
    let float := bits w 26 1 = 1
    if bits w 22 1 = 1 then return ← if float then setD (.load 0 size addr) else setX (.load 0 size addr)
    else return [.store size addr (if float then v d else x d)]
  throw s!"unknown instruction {w}"

/-- A place in the frame too far for one instruction: `add x9, sp, #a; (add x9, x9, #b;) ldr or str [x9]`. The place, how many words. -/
def Ctx.far (c : Ctx) (i : Nat) : Except String (Option (List Op × Nat)) := do
  if c.args = 0 then return none
  let imm (w : Nat) : Nat := bits w 10 12 <<< (if bits w 22 1 = 1 then 12 else 0)
  let w := c.code[i]!
  if w &&& 0xFF8003FF ≠ 0x910003E9 ∨ (c.rel[i]?).isSome then return none
  let w2 := c.code[i + 1]!
  let (off, k) := if w2 &&& 0xFF8003FF = 0x91000129 ∧ (c.rel[i + 1]?).isNone then (imm w + imm w2, 2) else (imm w, 1)
  let m := c.code[i + k]!
  if (c.rel[i + k]?).isSome ∨ bits m 10 12 ≠ 0 ∨ bits m 5 5 ≠ 9 then return none
  let l := c.slot off
  let r := bits m 0 5
  let at9 := Op.set 9 (.sym frameSym ((off : Int) - 8 * c.frameAt))
  match m &&& 0xFFC00000 with
  | 0xF9400000 => if writable r then return some ([at9, .set r (.reg (← l))], k + 1) else throw "a far load"
  | 0xF9000000 => if r ≠ 9 ∧ r ≠ 31 then return some ([at9, .set (← l) (.reg r)], k + 1) else throw "a far store"
  | 0xFD400000 => return some ([at9, .set (32 + r) (.reg (← l))], k + 1)
  | 0xFD000000 => return some ([at9, .set (← l) (.reg (32 + r))], k + 1)
  | _ => return none

/-- So many words, 512 KB, a frame may have at most: `slotLoc` and `inLoc` do not meet, `moveSp` can write the size, and what lies below
`rt_stack_limit` (1 MB, `native/rt/core.c`) is enough: the check at the start of a function compares sp before it takes the frame. -/
def maxFrame : Nat := 65536

/-- The words that move sp by `size` bytes (`add_imm` in `arm64.zepto`), op the opcode of add or sub. -/
def moveSp (op size : Nat) : List Nat :=
  let one (x sh : Nat) := op ||| (sh <<< 22) ||| (x <<< 10) ||| (31 <<< 5) ||| 31
  if size = 0 then [] else if size < 4096 then [one size 0]
  else one (size >>> 12) 1 :: (if size % 4096 = 0 then [] else [one (size % 4096) 0])

/-- A frame record of its own: `stp x29, x30, [sp, #-16]!; mov x29, sp`. -/
def makeRecord : List Nat := [0xA9BF7BFD, 0x910003FD]

/-- What ends a function with an error, and does not come back. -/
def failing : List String := ["overflow", "badIndex", "rt_stack_overflow"]

/-- The machine code of f as a program: block w begins at word w, the last block is where the function begins. The stack is taken to
suffice: the check of `rt_stack_limit` at the start is read and left out. After `rt_try_enter` the code goes on with 0 in x0, or, after an
error, with the message in x0 and x19-x28, d8-d15 as they were (`CPU_TRY_ASM` in `native/rt/sys_arm64.h`). Also given: the block where the function
begins, and for each try the block that catches and the word of its `rt_try_enter`.

The frame is made at word `f.enter`. What stands before it, and code that begins with `makeRecord`, is *bare*: x29, x30 and sp are those of the
caller there, or moved by the record. So it may name nothing at sp or x29 (`Ctx.args`), call only what is `failing`, and only behind `makeRecord`,
and return with `ret` alone, before the frame. From bare code one gets into the rest only through `f.enter`, and from the rest never into bare code;
from behind a record never back to before the frame, where a `ret` would find sp too low. Behind the check of the stack x16 and the flags hold
anything, and nobody reads x29 as a value: it is not what the caller had there. -/
def armProg (f : Fn) : Except String (Prog × Nat × List (Nat × Nat)) := do
  let c := f.code
  let size := c.size
  let mut rel : HashMap Nat Rel := {}
  for r in f.rels do rel := rel.insert r.at_ r
  let posAt ← linesOf f
  if !increasing (f.rels.toList.map (·.at_)) || !f.rels.all fun r => r.at_ < size && addressed c[r.at_]! r.kind && r.sym != frameSym
    then throw "an address where no instruction reads one"
  let cls := f.tidy.isFloat
  let calls := f.tidy.blocks.map fun b => sigsOf cls (argLocs slotLoc) b.toList
  if f.out < stackWords (calls.toList.flatMap (·.map (·.args))) then throw "no room for the arguments of calls"
  if size = 0 ∨ f.enter > size then throw "the frame is made behind the code"
  let own := f.out + f.slots + f.frameWords  -- words of the function, without the registers it keeps
  let words := (own + f.saved.length + 1) / 2 * 2
  if words > maxFrame then throw "a frame of more than 512 KB"
  if !c.all (· < 2 ^ 32) then throw "a word of more than 32 bits"
  let is (i : Nat) (l : List Nat) : Bool := l.zipIdx.all fun (w, k) => c[i + k]? == some w
  -- prologue
  let mut i := f.enter
  let mut overflow : Option Nat := none
  let mut full : Ctx := { code := c, rel, frameAt := 0, low := 0, words := 0, slotEnd := 0, saveAt := 0, args := 0 }
  let bareCtx := full
  let mut up : List Nat := []
  if f.enter < size then
    if c[i]? = some 0x90000010 ∧ (rel[i]?).any (fun r => r.sym == "rt_stack_limit" && r.kind == 1 && r.add == 0) then
      let some b := c[i + 3]? | throw "stack check"
      if !(is i [0x90000010, 0xF9400210, 0xEB3063FF]) || b &&& 0xFF00001F ≠ 0x54000003 || !(rel[i + 1]?).any (fun r => r.sym == "rt_stack_limit" && r.kind == 3 && r.add == 0)
        then throw "stack check"
      overflow := some (i + 3 + bits b 5 19)
      i := i + 4
    else if 8 * words ≥ 4096 ∨ f.tidy.blocks.any (·.any fun i => i.op == "call" || i.op == "callr") then throw "no check of the stack"
    let all := words + 2
    let once := [0xA9800000 ||| ((128 - all) <<< 15) ||| 0x7BFD, 0x910003FD]
    if f.out = 0 ∧ all < 64 ∧ is i once then  -- sp moves once, x29 and x30 lie at the bottom
      full := { bareCtx with frameAt := 2 + f.slots, low := 2, words := all, slotEnd := 2 + f.slots, saveAt := 2 + own, args := all }
      up := [0xA8C00000 ||| (all <<< 15) ||| 0x7BFD, 0xD65F03C0]
      i := i + 2
    else
      let down := makeRecord ++ moveSp 0xD1000000 (8 * words)
      if !is i down then throw "prologue"
      full := { bareCtx with frameAt := f.out + f.slots, words, slotEnd := f.out + f.slots, saveAt := own, args := 2 }
      up := moveSp 0x91000000 (8 * words) ++ [0xA8C17BFD, 0xD65F03C0]
      i := i + down.length
  let start := i
  let inPrologue (k : Nat) : Bool := f.enter ≤ k && k < start
  -- where blocks begin, and which words are bare: those before the frame, and those behind `makeRecord`
  let mut leads : HashSet Nat := HashSet.ofList (0 :: start :: f.enter :: overflow.toList ++ f.at_.toList)
  let mut bare : Array Bool := Array.replicate (size + 1) false
  let mut inBare := false
  let target (i w : Nat) : Option (Nat × Bool) :=  -- of a jump at word i; true: only under a condition
    let to (d : Int) : Nat := if i + d < 0 then size else (i + d).toNat  -- before the function is out of it, too
    if w >>> 26 = 5 then some (to (signed (bits w 0 26) 26), false)
    else if w &&& 0xFF000010 = 0x54000000 ∨ w &&& 0xFE000000 = 0xB4000000 then some (to (signed (bits w 5 19) 19), true) else none
  for k in [0:size] do
    if inPrologue k then inBare := false; continue
    if k < f.enter then inBare := true
    if k ≥ start ∧ is k makeRecord then inBare := true
    bare := bare.set! k inBare
    if k ≥ start ∧ inBare ∧ c[k]! = 0x94000000 then inBare := false  -- it does not come back
    if let some (t, cnd) := target k c[k]! then
      leads := leads.insert t
      if cnd then leads := leads.insert (k + 1)
    if (rel[k]?).any (·.sym == "rt_try_enter") then leads := leads.insert (k + 1)
  -- the calls of the IR, block by block, in the order in which the code has them
  let mut sigs : HashMap Nat (List Sig) := {}  -- by first word of the block
  let mut order : HashSet Nat := {}
  let mut rets : List (Option Bool) := []
  for h : j in [0:f.tidy.blocks.size] do
    let w := f.at_[j]!
    sigs := sigs.insert w ((sigs.getD w []) ++ calls[j]!)
    order := order.insert w
    if let some x := f.tidy.blocks[j].back? then if x.op == "ret" then rets := x.a.map cls :: rets
  let mut blocks : Array Block := Array.replicate (size + 1) {}
  let mut opened : HashSet Nat := {}  -- the words where a block really begins
  let mut stackCall := false
  let mut cur : Option Nat := none
  let mut ops : List Op := []
  let mut todo : List Sig := []
  let mut failed := false  -- the word before was a call that does not come back
  let mut more : Array Block := #[]
  let mut sites : List (Nat × Nat) := []
  let close (blocks : Array Block) (cur : Option Nat) (ops : List Op) (exit : Exit) : Array Block :=
    match cur with | some s => blocks.set! s { ops := ops.reverse, exit } | none => blocks
  i := 0
  for _ in [0:size] do
    if i ≥ size then break
    if i = f.enter then
      blocks := (close blocks cur ops (.jmp i)).set! i { ops := if overflow.isSome then [.any 16, .any flagsLoc] else [], exit := .jmp start }  -- the check of the stack changes these
      cur := none
      opened := opened.insert i
      i := start
      if i ≥ size then throw "nothing behind the beginning of the frame"
      failed := true
    let light := bare[i]!
    if cur.isSome ∧ !failed ∧ i > 0 ∧ bare[i - 1]! ≠ light then throw s!"word {i}: from code without a frame into code with one, or back"
    if leads.contains i then
      blocks := close blocks cur ops (.jmp i)
      cur := some i
      opened := opened.insert i
      ops := []
    if order.contains i then
      if !todo.isEmpty then throw "calls are missing"
      todo := sigs.getD i []
    failed := false
    let w := c[i]!
    let ctx := if light then bareCtx else full
    if light ∧ i > f.enter ∧ is i makeRecord then
      if cur ≠ some i then throw "a frame record in the middle of a block"
      i := i + 2
    else if let some (t, cnd) := target i w then
      if t ≥ size then throw "a jump out of the function"
      if inPrologue t ∧ !(light ∧ t = f.enter ∧ i < f.enter) then throw "a jump to where the frame is made"
      if !inPrologue t ∧ bare[t]! ≠ light then throw s!"word {i}: a jump between code with a frame and code without one"
      if light ∧ i > f.enter ∧ t < f.enter then throw s!"word {i}: a jump back from behind a frame record"
      if i < f.enter ∧ t > f.enter ∧ !is t makeRecord then throw s!"word {i}: a jump past a frame record"
      let exit : Exit ← if !cnd then pure (.jmp t) else
        if w >>> 24 = 0x54 then pure (.br (← flagTest (bits w 0 4)) t (i + 1))
        else pure <| .br (.op2 (.cmp (if bits w 24 1 = 0 then .eq else .ne)) (if bits w 0 5 = 31 then .cst 0 else .reg (bits w 0 5)) (.cst 0)) t (i + 1)
      if cnd ∧ i + 1 ≠ f.enter ∧ (i + 1 ≥ size ∨ bare[i + 1]! ≠ light) then throw s!"word {i}: behind a branch"
      blocks := close blocks cur ops exit
      cur := none; ops := []; i := i + 1
    else if (if light then i < f.enter ∧ w = 0xD65F03C0 else is i up && (words = 0 || c[i]? ≠ some 0xD65F03C0)) then
      let r :: others := rets | throw "a return where the IR has none"
      if !others.all (· == r) then throw "returns of two kinds"
      blocks := close blocks cur ops (.ret r (((r.map fun _ => resultLoc r).toList ++ keptLocs).map .reg))
      cur := none; ops := []; i := i + if light then 1 else up.length
    else if w = 0xD4200020 then
      blocks := close blocks cur ops .trap
      cur := none; ops := []; i := i + 1
    else if w = 0x94000000 ∨ w &&& 0xFFFFFC1F = 0xD63F0000 then
      let (line, file) := posAt.getD (i + 1) (0, 0)
      let sym ← if w = 0x94000000 then match rel[i]? with
          | some r => if r.kind = 0 ∧ r.add = 0 then pure (some r.sym) else throw "a call with a wrong address"
          | none => throw "a call of nothing"
        else pure none
      if light ∧ (i < f.enter ∨ !sym.any failing.contains) then throw "a call without a frame"
      let target : List Term := if sym.isNone then [.reg (bits w 5 5)] else []
      match (if light then [] else todo) with
      | s :: r =>
        if s.sym ≠ sym then throw s!"{repr sym} is called instead of {repr s.sym}"
        if sym = some "rt_try_enter" then
          let t := size + 1 + more.size
          more := (more.push { ops := [.set 0 (.cst 0)], exit := .jmp (i + 1) }).push
            { ops := keptLocs.map (fun l => .set l (.reg (snapLoc i l))) ++ [.set 0 (.reg excLoc)], exit := .jmp (i + 1) }
          sites := (t + 1, i) :: sites
          blocks := close blocks cur (keptLocs.map (fun l => .set (snapLoc i l) (.reg l)) ++ ops) (.enter (.reg 0) { s.site with line, file } t (t + 1))
          cur := none; ops := []
        else ops := .call sym (target ++ s.args.map .reg) (some (resultLoc s.site.dst)) { s.site with line, file } [] :: ops
        todo := r
      | [] =>
        failed := true
        match sym with
        | some "overflow" => ops := .call sym [] none { line, file } [] :: ops
        | some "badIndex" => ops := .call sym [.reg 0, .reg 1] none { line, file, args := [false, false] } [] :: ops
        | some "rt_stack_overflow" =>
          if overflow ≠ some (i - 2) ∨ cur ≠ some (i - 2) ∨ !light then throw "rt_stack_overflow"
          stackCall := true
          ops := .call sym [] none { line, file } [] :: ops  -- only the check that is left out leads here: the IR has no such call
        | _ => throw s!"{repr sym} is called and the IR does not call it"
      i := i + 1
    else match ← ctx.far i with
      | some (l, k) => ops := l.reverse ++ ops; i := i + k
      | none => ops := (← ctx.word i).reverse ++ ops; i := i + 1
  blocks := close blocks cur ops .nowhere  -- behind the last word
  if !todo.isEmpty then throw "calls are missing"
  if overflow.isSome && !stackCall then throw "the check of the stack leads to something else"
  for t in leads do if t < size ∧ !opened.contains t then throw s!"a jump out of the function or into the middle of an operation: word {t}"
  if blocks.any fun b => (b.exit.uses ++ b.ops.flatMap Op.uses).any [18, 29].contains then throw "x18 or x29 is read"
  return ({ blocks := blocks.set! size { ops := [], exit := .jmp 0 } ++ more, killed := killedByCall f.out }, size, sites.reverse)

end Zepto
