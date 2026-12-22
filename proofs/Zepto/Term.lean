import Std.Data.HashMap
namespace Zepto

abbrev W := BitVec 64

instance {n} : Ord (BitVec n) := ⟨fun a b => compare a.toNat b.toNat⟩

/-- A set of the four ways in which floats compare (`FRel.bit`). -/
abbrev Mask := BitVec 4

/-- The conditions of `selfnative/ir.zepto` (`cond_numbers`). -/
inductive Cond | eq | ne | lt | le | gt | ge | ult | uge
deriving DecidableEq, Repr, Inhabited, Hashable, Ord

inductive Op1 | not | fneg | fabs | fsqrt | ffloor | fceil | itof | ftoi
  | flag (code : Nat)  -- 1 if the flags n z c v (bits 3 2 1 0) fulfil the ARM64 condition code, else 0
  | xflag (cc : Nat)   -- 1 if the flags of x86-64 (bits as in RFLAGS) fulfil the condition cc of jcc, setcc, cmovcc, else 0
  | known              -- the same value; the translator says that it holds a list, a string or a map here (it may be none before)
  | cvtt               -- the float cut to an int, 0x8000000000000000 if it does not fit (cvttsd2si)
deriving DecidableEq, Repr, Hashable, Ord

inductive Op2 | add | sub | mul | smulh | sdiv | and | or | xor | shl | shr | sar
  | fadd | fsub | fmul | fdiv | fmin | fmax
  | nzcvAdd | nzcvSub | nzcvF            -- the flags after ADDS, SUBS, FCMP
  | ovfAdd | ovfSub | ovfMul             -- 1 if the signed result does not fit into 64 bits
  | cmp (c : Cond) | fcmp (c : Cond)     -- 0 or 1
  | frel (m : Mask)                      -- 1 if m contains how the floats compare (`FRel.bit`), else 0
  | xfAdd | xfSub | xfMul | xfF          -- the flags of x86-64 after add, sub, imul, ucomisd
deriving DecidableEq, Repr, Hashable, Ord

inductive Op3 | sel | fmadd | fmsub | fnmsub | fnmadd
  | divq | remq | divBad  -- idiv of the 128 bits a:b by c: quotient, remainder, 1 if the processor refuses
deriving DecidableEq, Repr, Hashable, Ord

/-- A value. `reg r` is what location r held at the last cut point, `res k` the result of the k-th call since then; a load names
the state of the memory it reads: `load e` the one after e changes, `hdr e` the same for words of the header of a list or string. -/
inductive Term
  | reg (r : Nat)
  | res (k : Nat)
  | cst (v : W)
  | sym (s : String) (off : Int)
  | page (s : String) (off : Int)
  | lo (s : String) (off : Int) (t : Term)
  | op1 (o : Op1) (a : Term)
  | op2 (o : Op2) (a b : Term)
  | op3 (o : Op3) (a b c : Term)
  | load (e size : Nat) (a : Term)
  | hdr (e : Nat) (a : Term)
  | find (e : Nat) (m k : Term)
deriving DecidableEq, Repr, Inhabited, Hashable, Ord

/-- What is read: n bytes at an address, a header word of a list, a string or a map, or the map m at the key k. -/
inductive Access (α : Type) | bytes (n : Nat) (a : α) | header (a : α) | key (m k : α)
deriving DecidableEq, Repr

def Access.map {α β : Type} (f : α → β) : Access α → Access β
  | .bytes n a => .bytes n (f a) | .header a => .header (f a) | .key m k => .key (f m) (f k)

def Access.mapM {α β : Type} (f : α → Option β) : Access α → Option (Access β)
  | .bytes n a => (f a).map (.bytes n) | .header a => (f a).map .header | .key m k => (f m).bind fun m => (f k).map (.key m)

/-- What the value of t needs to be read. -/
def Term.reads : Term → List (Access Term)
  | .load _ n a => .bytes n a :: a.reads
  | .hdr _ a => .header a :: a.reads
  | .op1 _ a | .lo _ _ a => a.reads
  | .op2 _ a b => a.reads ++ b.reads
  | .find _ m k => .key m k :: (m.reads ++ k.reads)
  | .op3 _ a b c => a.reads ++ b.reads ++ c.reads
  | _ => []

def Term.regs : Term → List Nat
  | .reg r => [r]
  | .lo _ _ a | .op1 _ a | .load _ _ a | .hdr _ a => a.regs
  | .op2 _ a b | .find _ a b => a.regs ++ b.regs
  | .op3 _ a b c => a.regs ++ b.regs ++ c.regs
  | _ => []

/-- How two floats compare. -/
inductive FRel | lt | eq | gt | un
deriving DecidableEq

def FRel.bit : FRel → Mask | .lt => 1 | .eq => 2 | .gt => 4 | .un => 8

def FRel.swap : FRel → FRel | .lt => .gt | .gt => .lt | r => r

/-- Where a call stands in the program (its error names the line), and which of its arguments, and whether its result, are floats: with that
and the values an environment knows everything that the other function can see. -/
structure Site where
  line : Nat := 0
  file : Nat := 0
  args : List Bool := []
  dst : Option Bool := none
deriving DecidableEq, Repr, Inhabited

/-- It passes n words and no float, and takes no float. -/
def Site.words (p : Site) (n : Nat) : Bool := p.args == List.replicate n false && p.dst != some true
/-- It passes n floats and takes one. -/
def Site.floats (p : Site) (n : Nat) : Bool := p.args == List.replicate n true && p.dst != some false

/-- `thrown v w`: an error; v is its message, as `rt_unwind` hands it to `catch`. `stop w`: the process ends in the call, by `exit`, a
crash, or because someone who watches has seen enough: with it the theorems speak of programs that run forever, too (`Env.watch`). -/
inductive Outcome (World : Type) | ret (v : W) (w : World) | thrown (v : W) (w : World) | stop (w : World)

/-- What is left of it if nobody takes the value. -/
def Outcome.dropped {World : Type} : Outcome World → Outcome World | .ret _ w => .ret 0 w | o => o

def Outcome.returns {World : Type} : Outcome World → Bool | .ret .. => true | _ => false

/-- Runtime functions that never return (`selfnative/arm64.zepto` lets the code behind their calls run on into the next one). -/
def noret (s : String) : Bool := s == "overflow" || s == "badIndex"

/-- Everything the proofs know nothing about: the world outside a function (memory, files, output, the other functions), floats
beyond their comparison, addresses. The theorems hold for every `Env`; the fields that are laws are the assumptions. -/
structure Env where
  World : Type
  symAddr : String → W
  pageAddr : String → Int → W
  load : World → Nat → W → W
  hdr : World → W → W
  store : World → Nat → W → W → World
  /-- Whether there is something to read, and to write; else the processor ends the process there. For a map: whether it is one, and has keys
  like this one. -/
  canRead : World → Access W → Bool
  canWrite : World → Nat → W → Bool
  /-- The function, what is passed, the place of the call; and last what the collector finds while the function runs (`State.finds`), so it may
  depend on that, too. -/
  call : World → Option String → List W → Site → List W → Outcome World
  /-- What a location holds when nothing is known of it; the first number is another one each time. -/
  junk : Nat → World → Nat → W
  f1 : Op1 → W → W
  f2 : Op2 → W → W → W
  f3 : Op3 → W → W → W → W
  frel : W → W → FRel
  find : World → W → W → W
  frel_swap : ∀ a b, frel b a = (frel a b).swap
  /-- Which of two operands comes first does not matter (it is seen in the bits of a NaN, which no program can look at). -/
  fadd_comm : ∀ a b, f2 .fadd a b = f2 .fadd b a
  fmul_comm : ∀ a b, f2 .fmul a b = f2 .fmul b a
  /-- `fma` of the runtime for x86-64 only computes. -/
  fma_call : ∀ w a b c pos l, pos.floats 3 = true → call w (some "fma") [a, b, c] pos l = .ret (f3 .fmadd a b c) w
  /-- A header word is a word in memory like others, but a `store` of the generated code never changes one (only the runtime does), and never
  changes what can be read. -/
  hdr_load : ∀ w a, canRead w (.header a) = true → hdr w a = load w 8 a ∧ canRead w (.bytes 8 a) = true
  hdr_store : ∀ w s a v x, hdr (store w s a v) x = hdr w x
  read_store : ∀ w s a v x, canRead (store w s a v) x = canRead w x
  /-- What `map_find` gives is null or the address of a word. -/
  find_slot : ∀ w m k, canRead w (.key m k) = true → find w m k ≠ 0 →
    canRead w (.bytes 8 (find w m k)) = true ∧ canWrite w 8 (find w m k) = true
  /-- `map_find` only looks. -/
  find_call : ∀ w m k pos l, pos.words 2 = true → canRead w (.key m k) = true → call w (some "map_find") [m, k] pos l = .ret (find w m k) w
  /-- Whether the caller takes the value, and as a float or not, changes nothing but the value. -/
  call_drop : ∀ w f args pos l, (call w f args { pos with dst := none } l).dropped = (call w f args pos l).dropped
  /-- `overflow` and `badIndex` do not return. -/
  noret_call : ∀ s w args pos l, noret s = true → (call w (some s) args pos l).returns = false
  /-- The message of an error is a text, never null. -/
  thrown_ne : ∀ w f args pos l v w', call w f args pos l = .thrown v w' → v ≠ 0
  /-- The contract of the maps of the runtime for keys and values of one word (`native/rt/map.c`). -/
  getOr_hit : ∀ w m k d pos l, pos.words 3 = true → canRead w (.key m k) = true → find w m k ≠ 0 →
    call w (some "map_getOr") [m, k, d] pos l = .ret (load w 8 (find w m k)) w
  getOr_miss : ∀ w m k d pos l, pos.words 3 = true → canRead w (.key m k) = true → find w m k = 0 → call w (some "map_getOr") [m, k, d] pos l = .ret d w
  /-- A key that is not there: `map_at` fails. -/
  at_miss : ∀ w m k pos l, pos.words 2 = true → canRead w (.key m k) = true → find w m k = 0 → (call w (some "map_at") [m, k] pos l).returns = false
  at_hit : ∀ w m k pos l, pos.words 2 = true → canRead w (.key m k) = true → find w m k ≠ 0 →
    call w (some "map_at") [m, k] pos l = .ret (load w 8 (find w m k)) w
  set_hit : ∀ w m k v pos l, pos.words 3 = true → canRead w (.key m k) = true → find w m k ≠ 0 →
    ∃ x, call w (some "map_set") [m, k, v] pos l = .ret x (store w 8 (find w m k) v)

/-- An environment whose functions do what they do whatever the collector finds. -/
def Env.Blind (E : Env) : Prop := ∀ w f args pos l, E.call w f args pos l = E.call w f args pos []

def b2w (b : Bool) : W := if b then 1 else 0

def Cond.eval (c : Cond) (a b : W) : Bool :=
  match c with
  | .eq => a == b | .ne => a != b | .lt => a.slt b | .le => a.sle b | .gt => b.slt a | .ge => b.sle a
  | .ult => a.ult b | .uge => b.ule a

/-- A condition on floats is false when one is NaN, except `ne`. -/
def Cond.evalF (c : Cond) (r : FRel) : Bool :=
  match c with
  | .eq => r == .eq | .ne => r != .eq | .lt => r == .lt | .le => r == .lt || r == .eq
  | .gt => r == .gt | .ge => r == .gt || r == .eq | .ult => false | .uge => false

def mkFlags (n z c v : Bool) : W :=
  (if n then 8 else 0) ||| (if z then 4 else 0) ||| (if c then 2 else 0) ||| (if v then 1 else 0)

/-- ADDS: the flags of `AddWithCarry(x, y, 0)` in the ARM manual. -/
def addFlags (a b : W) : W :=
  let r := a + b
  mkFlags r.msb (r == 0) ((a.zeroExtend 65 + b.zeroExtend 65).msb) (a.msb == b.msb && r.msb != a.msb)

/-- SUBS and CMP: the flags of `AddWithCarry(x, NOT y, 1)`. -/
def subFlags (a b : W) : W :=
  let r := a - b
  mkFlags r.msb (r == 0) ((a.zeroExtend 65 + (~~~b).zeroExtend 65 + 1).msb) (a.msb != b.msb && r.msb != a.msb)

/-- FCMP: 1000 less, 0110 equal, 0010 greater, 0011 unordered. -/
def relFlags : FRel → W | .lt => 8 | .eq => 6 | .gt => 2 | .un => 3

/-- `ConditionHolds` of the ARM manual. -/
def condHolds (code : Nat) (f : W) : Bool :=
  let n := f.getLsbD 3; let z := f.getLsbD 2; let c := f.getLsbD 1; let v := f.getLsbD 0
  match code with
  | 0 => z | 1 => !z | 2 => c | 3 => !c | 4 => n | 5 => !n | 6 => v | 7 => !v
  | 8 => c && !z | 9 => !(c && !z) | 10 => n == v | 11 => n != v | 12 => !z && n == v | 13 => !(!z && n == v)
  | _ => true

/-- The flags of x86-64 as they lie in RFLAGS: CF 0, PF 2, ZF 6, SF 7, OF 11. AF is left out: no instruction here reads it. -/
def mkX (cf pf zf sf of : Bool) : W :=
  (if cf then 1 else 0) ||| (if pf then 4 else 0) ||| (if zf then 64 else 0) ||| (if sf then 128 else 0) ||| (if of then 2048 else 0)

/-- PF: the low 8 bits have an even number of ones. -/
def parity (r : W) : Bool :=
  !(r.getLsbD 0 ^^ r.getLsbD 1 ^^ r.getLsbD 2 ^^ r.getLsbD 3 ^^ r.getLsbD 4 ^^ r.getLsbD 5 ^^ r.getLsbD 6 ^^ r.getLsbD 7)

/-- ADD: CF the carry, OF the signed overflow, the others by the result. -/
def xAddFlags (a b : W) : W :=
  let r := a + b
  mkX (r.ult a) (parity r) (r == 0) r.msb (a.saddOverflow b)

/-- SUB, CMP: CF the borrow. -/
def xSubFlags (a b : W) : W :=
  let r := a - b
  mkX (a.ult b) (parity r) (r == 0) r.msb (a.ssubOverflow b)

/-- IMUL: CF and OF say that the product does not fit; the manual leaves ZF, SF and PF undefined: here the bits of an unknown j. -/
def xMulFlags (j a b : W) : W :=
  let o := a.smulOverflow b
  mkX o (j.getLsbD 2) (j.getLsbD 6) (j.getLsbD 7) o

/-- UCOMISD: ZF PF CF are 111 unordered, 000 greater, 001 less, 100 equal; OF and SF are 0. -/
def xRelFlags : FRel → W
  | .un => mkX true true true false false | .gt => mkX false false false false false
  | .lt => mkX true false false false false | .eq => mkX false false true false false

/-- The conditions of jcc, setcc and cmovcc, by the last four bits of the opcode. -/
def xHolds (cc : Nat) (f : W) : Bool :=
  let cf := f.getLsbD 0; let pf := f.getLsbD 2; let zf := f.getLsbD 6; let sf := f.getLsbD 7; let of := f.getLsbD 11
  match cc with
  | 0 => of | 1 => !of | 2 => cf | 3 => !cf | 4 => zf | 5 => !zf | 6 => cf || zf | 7 => !(cf || zf)
  | 8 => sf | 9 => !sf | 10 => pf | 11 => !pf | 12 => sf != of | 13 => sf == of | 14 => zf || sf != of | _ => !zf && sf == of

/-- IDIV divides hi:lo, 128 bits with sign, by d, toward zero. -/
def quot (hi lo d : W) : Int := (hi ++ lo).toInt.tdiv d.toInt

/-- It ends in an exception if d is 0 or the quotient does not fit into 64 bits. -/
def divBad (hi lo d : W) : Bool := d == 0 || decide (quot hi lo d < -2 ^ 63) || decide (quot hi lo d ≥ 2 ^ 63)

def minInt : W := 0x8000000000000000
def maxInt : W := 0x7FFFFFFFFFFFFFFF
def oneF : W := 0x3FF0000000000000  -- 1.0

def smulh (a b : W) : W := ((a.signExtend 128 * b.signExtend 128).sshiftRight 64).truncate 64

/-- SDIV: toward zero, x / 0 is 0, the smallest number by -1 is itself. -/
def sdiv64 (a b : W) : W := if b = 0 then 0 else a.sdiv b

/-- Rounding to a whole number: a itself if it is NaN or so large that it is whole. Else the int toward zero, one step (`o`, 1.0) further if
that is on the wrong side of a (`r`); the sign is that of a, so that -0.0 stays and -0.5 rounds up to -0.0. -/
def Env.round (E : Env) (r : FRel) (o : Op2) (a : W) : W :=
  let n := E.f1 .cvtt a
  if n = minInt then a else
    let t := E.f1 .itof n
    (a &&& minInt) ||| (if E.frel t a = r then E.f2 o t oneF else t)

def Env.e1 (E : Env) (o : Op1) (a : W) : W :=
  match o with
  | .not => ~~~a
  | .known => a
  | .flag c => b2w (condHolds c a)
  | .xflag c => b2w (xHolds c a)
  | .fneg => a ^^^ minInt
  | .fabs => a &&& maxInt
  | .ftoi =>  -- toward zero; NaN is 0; what is too large becomes the nearest int
    let n := E.f1 .cvtt a
    if n ≠ minInt then n else match E.frel a 0 with | .un => 0 | .gt => maxInt | _ => minInt
  | .ffloor => E.round .gt .fsub a
  | .fceil => E.round .lt .fadd a
  | o => E.f1 o a

def Env.e2 (E : Env) (o : Op2) (a b : W) : W :=
  match o with
  | .add => a + b | .sub => a - b | .mul => a * b | .smulh => smulh a b | .sdiv => sdiv64 a b
  | .and => a &&& b | .or => a ||| b | .xor => a ^^^ b
  | .shl => a <<< (b &&& 63) | .shr => a >>> (b &&& 63) | .sar => a.sshiftRight' (b &&& 63)
  | .nzcvAdd => addFlags a b | .nzcvSub => subFlags a b | .nzcvF => relFlags (E.frel a b)
  | .ovfAdd => b2w (a.saddOverflow b) | .ovfSub => b2w (a.ssubOverflow b) | .ovfMul => b2w (a.smulOverflow b)
  | .cmp c => b2w (c.eval a b) | .fcmp c => b2w (c.evalF (E.frel a b))
  | .frel m => b2w (m &&& (E.frel a b).bit != 0)
  | .xfAdd => xAddFlags a b | .xfSub => xSubFlags a b | .xfMul => xMulFlags (E.f2 .xfMul a b) a b | .xfF => xRelFlags (E.frel a b)
  -- NaN if one is NaN; equal floats have the same bits, or they are 0.0 and -0.0
  | .fmin => match E.frel a b with | .un => E.f2 .fadd a b | .eq => a ||| b | .lt => a | .gt => b
  | .fmax => match E.frel a b with | .un => E.f2 .fadd a b | .eq => a &&& b | .lt => b | .gt => a
  | o => E.f2 o a b

def Env.e3 (E : Env) (o : Op3) (a b c : W) : W :=
  match o with
  | .sel => if a ≠ 0 then b else c
  | .fmsub => E.f3 .fmadd (a ^^^ minInt) b c              -- c - a*b
  | .fnmsub => E.f3 .fmadd a b (c ^^^ minInt)             -- a*b - c
  | .fnmadd => E.f3 .fmadd (a ^^^ minInt) b (c ^^^ minInt)  -- -a*b - c
  | .divq => BitVec.ofInt 64 (quot a b c)
  | .remq => BitVec.ofInt 64 ((a ++ b).toInt.tmod c.toInt)
  | .divBad => b2w (divBad a b c)
  | o => E.f3 o a b c

/-- The value of a right side of a program in a state: `reg r` is what location r holds, loads read the present memory. -/
def Term.val (E : Env) (loc : Nat → W) (w : E.World) : Term → W
  | .reg r => loc r
  | .res _ => 0
  | .cst v => v
  | .sym s o => E.symAddr s + BitVec.ofInt 64 o
  | .page s o => E.pageAddr s o
  | .lo s o t => t.val E loc w - E.pageAddr s o + (E.symAddr s + BitVec.ofInt 64 o)
  | .op1 o a => E.e1 o (a.val E loc w)
  | .op2 o a b => E.e2 o (a.val E loc w) (b.val E loc w)
  | .op3 o a b c => E.e3 o (a.val E loc w) (b.val E loc w) (c.val E loc w)
  | .load _ size a => E.load w size (a.val E loc w)
  | .hdr _ a => E.hdr w (a.val E loc w)
  | .find _ m k => E.find w (m.val E loc w) (k.val E loc w)

/-- What the terms of one stretch between cut points speak about: the registers of the source at its beginning, the results of the
calls and the memories since then. -/
structure Rho (E : Env) where
  regs : Nat → W
  res : List W
  worlds : List E.World

def Term.eval {E : Env} (ρ : Rho E) : Term → Option W
  | .reg r => some (ρ.regs r)
  | .res k => ρ.res[k]?
  | .cst v => some v
  | .sym s o => some (E.symAddr s + BitVec.ofInt 64 o)
  | .page s o => some (E.pageAddr s o)
  | .lo s o t => (t.eval ρ).map fun v => v - E.pageAddr s o + (E.symAddr s + BitVec.ofInt 64 o)
  | .op1 o a => (a.eval ρ).map (E.e1 o)
  | .op2 o a b => (a.eval ρ).bind fun x => (b.eval ρ).map fun y => E.e2 o x y
  | .op3 o a b c => (a.eval ρ).bind fun x => (b.eval ρ).bind fun y => (c.eval ρ).map fun z => E.e3 o x y z
  | .load e size a => (ρ.worlds[e]?).bind fun w => (a.eval ρ).map fun x => E.load w size x
  | .hdr e a => (ρ.worlds[e]?).bind fun w => (a.eval ρ).map fun x => E.hdr w x
  | .find e m k => (ρ.worlds[e]?).bind fun w => (m.eval ρ).bind fun x => (k.eval ρ).map fun y => E.find w x y

end Zepto
/-! Values: the operations of the IR and of the processors on words of 64 bits, terms over them, and what they mean. -/
