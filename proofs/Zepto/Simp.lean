import Zepto.Term
namespace Zepto
open Term

def Cond.neg : Cond → Cond
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .le => .gt | .gt => .le | .ult => .uge | .uge => .ult

/-- The integer condition of a condition code after CMP. -/
def intCond : Nat → Option Cond
  | 0 => some .eq | 1 => some .ne | 11 => some .lt | 13 => some .le | 12 => some .gt | 10 => some .ge | 3 => some .ult | 2 => some .uge
  | _ => none

/-- The float condition of a condition code after FCMP (`a64fcond` in `compiler/native/arm64.zepto`). -/
def fltCond : Nat → Option Cond
  | 0 => some .eq | 1 => some .ne | 4 => some .lt | 9 => some .le | 12 => some .gt | 10 => some .ge
  | _ => none

/-- The operations computed when both operands are known; not those on floats. -/
def fold2 : Op2 → W → W → Option W
  | .add, a, b => some (a + b) | .sub, a, b => some (a - b) | .mul, a, b => some (a * b) | .smulh, a, b => some (smulh a b)
  | .sdiv, a, b => some (sdiv64 a b)
  | .and, a, b => some (a &&& b) | .or, a, b => some (a ||| b) | .xor, a, b => some (a ^^^ b)
  | .shl, a, b => some (a <<< (b &&& 63)) | .shr, a, b => some (a >>> (b &&& 63)) | .sar, a, b => some (a.sshiftRight' (b &&& 63))
  | .nzcvAdd, a, b => some (addFlags a b) | .nzcvSub, a, b => some (subFlags a b)
  | .ovfAdd, a, b => some (b2w (a.saddOverflow b)) | .ovfSub, a, b => some (b2w (a.ssubOverflow b))
  | .ovfMul, a, b => some (b2w (a.smulOverflow b))
  | .cmp c, a, b => some (b2w (c.eval a b))
  | _, _, _ => none

def mkAdd (a : Term) (c : W) : Term :=
  match a with
  | .cst v => .cst (v + c)
  | .sym s o => if c = 0 then a else .sym s (o + c.toInt)
  | .op2 .add x (.cst v) => if v + c = 0 then x else .op2 .add x (.cst (v + c))
  | a => if c = 0 then a else .op2 .add a (.cst c)

def mk1 (o : Op1) (a : Term) : Term :=
  match o, a with
  | .not, .cst v => .cst (~~~v)
  | .flag n, .cst v => .cst (b2w (condHolds n v))
  | .flag 6, .op2 .nzcvAdd x y => .op2 .ovfAdd x y
  | .flag 6, .op2 .nzcvSub x (.cst v) => if v = 0x8000000000000000 then .op2 .ovfSub x (.cst v) else .op2 .ovfAdd x (.cst (-v))
  | .flag 6, .op2 .nzcvSub x y => .op2 .ovfSub x y
  | .flag n, .op2 .nzcvSub x y => match intCond n with
    | some c => .op2 (.cmp c) x y
    | none => .op1 o a
  | .flag n, .op2 .nzcvAdd x (.cst v) => match intCond n with
    | some c => if v = 0 ∨ v = 0x8000000000000000 then .op1 o a else .op2 (.cmp c) x (.cst (-v))
    | none => .op1 o a
  | .flag n, .op2 .nzcvF x y => match fltCond n with
    | some c => .op2 (.fcmp c) x y
    | none => .op1 o a
  | o, a => .op1 o a

def mk2c (o : Op2) (a : Term) (v : W) : Term :=
  match o with
  | .add => mkAdd a v
  | .sub => mkAdd a (-v)
  | .shl | .shr | .sar => if v &&& 63 = 0 then a else .op2 o a (.cst (v &&& 63))
  | .ovfSub => if v = 0x8000000000000000 then .op2 o a (.cst v) else .op2 .ovfAdd a (.cst (-v))
  | o => .op2 o a (.cst v)

def mk2 (o : Op2) (a b : Term) : Term :=
  match a, b with
  | .cst u, .cst v => match fold2 o u v with
    | some r => .cst r
    | none => mk2c o a v
  | a, .cst v => mk2c o a v
  | a, b => .op2 o a b

/-! ### One order for operands that can change places, and the forms that code for x86-64 needs -/

/-- Constants come last, the rest in a fixed order. -/
def after (a b : Term) : Bool :=
  match a, b with
  | .cst u, .cst v => v.toNat < u.toNat
  | .cst _, _ => true
  | _, .cst _ => false
  | a, b => compare a b == .gt

def Op2.commutes : Op2 → Bool
  | .add | .mul | .smulh | .and | .or | .xor | .fadd | .fmul | .ovfAdd | .ovfMul | .cmp .eq | .cmp .ne => true
  | _ => false

/-- The ways in which floats compare that fulfil a condition: `FRel.bit`. -/
def Cond.mask : Cond → Mask
  | .eq => 2 | .ne => 13 | .lt => 1 | .le => 3 | .gt => 4 | .ge => 6 | .ult | .uge => 0

/-- The mask for the operands the other way round. -/
def swapMask (m : Mask) : Mask := (m &&& 10) ||| ((m &&& 1) <<< 2) ||| ((m &&& 4) >>> 2)

/-- A float is equal to itself, or NaN. -/
def mkRel (m : Mask) (a b : Term) : Term :=
  if a = b then if m &&& 10 = 0 then .cst 0 else if m &&& 10 = 10 then .cst 1 else .op2 (.frel (m &&& 10)) a b
  else if after a b then .op2 (.frel (swapMask m)) b a else .op2 (.frel m) a b

/-- The exponent n if v = 2^n, n < 63. -/
def log2? (v : W) : Option Nat := let n := v.toNat.log2; if v = 1 <<< n ∧ n < 63 then some n else none

/-- The divisor d if the high half of the product with m, shifted right by s more, is the quotient by d (`x86_magic` in `compiler/x86/amd64.zepto`). -/
def magic? (m : W) (s : Nat) : Option W :=
  let p := 2 ^ (64 + s)
  let d := (p + m.toNat - 1) / m.toNat
  if s < 63 ∧ 2 ^ 63 ≤ m.toNat ∧ d < 2 ^ 63 ∧ p < m.toNat * d ∧ m.toNat * d ≤ p + 2 ^ (s + 1) then some (BitVec.ofNat 64 d) else none

/-- ((x * m) / 2^64 + x) / 2^s - (x < 0) for the high half h of a product with x. -/
def byMagic (x h : Term) (s : W) : Option Term :=
  match h with
  | .op2 .smulh y (.cst m) => if y = x ∧ s.toNat < 63 then (magic? m s.toNat).map fun d => .op2 .sdiv x (.cst d) else none
  | _ => none

/-- a - b: the quotient by a constant, computed with a multiplication. -/
def mkSub (a b : Term) : Option Term :=
  match a, b with
  | .op2 .sar (.op2 .add p q) (.cst s), .op2 .sar x (.cst v) =>
    if v ≠ 63 then none else if q = x then byMagic x p s else if p = x then byMagic x q s else none
  | _, _ => none

/-- r = l - l / c * c: the remainder toward zero, as `x86_powers` in `compiler/x86/tidy.zepto` looks for it. -/
def isRem (l : Term) (c : W) (r : Term) : Bool := r == .op2 .sub l (.op2 .mul (.op2 .sdiv l (.cst c)) (.cst c))

/-- a + b for `l // c` and `l % c` as the front end writes them, if c is a power of two. -/
def mkFloor (a b : Term) : Option Term :=
  match a, b with
  | .op2 .sdiv l (.cst c), .op2 .sar r (.cst 63) => if isRem l c r then (log2? c).map fun n => .op2 .sar l (.cst (BitVec.ofNat 64 n)) else none
  | .op2 .sub l x, .op2 .and (.op2 .sar r (.cst 63)) (.cst c) =>
    if r = .op2 .sub l x ∧ isRem l c r ∧ (log2? c).isSome then some (.op2 .and l (.cst (c - 1))) else none
  | _, _ => none

/-- h is 2^s - 1 if x is negative, else 0. -/
def isRound (x h : Term) (s : W) : Bool :=
  match h with
  | .op2 .shr y (.cst k) => k = 64 - s && 0 < s.toNat && s.toNat < 63 && (y = .op2 .sar x (.cst 63) || (s = 1 && y = x))
  | _ => false

/-- a >> s: the quotient by 2^s, if a is x and what makes the shift round toward zero. -/
def mkSar (a : Term) (s : W) : Option Term :=
  match a with
  | .op2 .add p q =>
    if isRound p q s then some (.op2 .sdiv p (.cst (1#64 <<< s.toNat))) else if isRound q p s then some (.op2 .sdiv q (.cst (1#64 <<< s.toNat))) else none
  | _ => none

/-- `mkOp2` for operands in their order. -/
def ruled (o : Op2) (a b : Term) : Term :=
  match o, a, b with
  | .fcmp c, a, b => mkRel c.mask a b
  | .frel m, a, b => mkRel m a b
  | .and, a, .cst v =>
    if v = 0 then .cst 0 else match a with
      | .op2 .sub (.cst 0) (.op2 (.frel m) x y) => if v = 1 then .op2 (.frel m) x y else mk2 .and a (.cst v)
      | a => mk2 .and a (.cst v)
  | .and, a, b => if a = b then a else mk2 .and a b
  | .mul, a, .cst v => if v = 0 then .cst 0 else if v = 1 then a else mk2 .mul a (.cst v)
  | .sdiv, a, .cst v => if v = 0 then .cst 0 else if v = 1 then a else if v = -1 then mk2 .mul a (.cst v) else mk2 .sdiv a (.cst v)
  | .sar, a, .cst v => (mkSar a v).getD (mk2 .sar a (.cst v))
  | .sub, a, b => if a = b then .cst 0 else (mkSub a b).getD (mk2 .sub a b)
  | .add, a, b => match mkFloor a b, mkFloor b a with
    | some t, _ | _, some t => t
    | none, none => mk2 .add a b
  | o, a, b => mk2 o a b

def mkOrd (o : Op2) (a b : Term) : Term := if o.commutes && after a b then ruled o b a else ruled o a b

/-- The value of an operation. The overflow of a product is written as the code for ARM64 finds it. -/
def mkOp2 (o : Op2) (a b : Term) : Term :=
  match o, a, b with
  | .ovfMul, .cst u, .cst v => .cst (b2w (u.smulOverflow v))
  | .ovfMul, a, b => mkOrd (.cmp .ne) (mkOrd .smulh a b) (mkOrd .sar (mkOrd .mul a b) (.cst 63))
  | o, a, b => mkOrd o a b

/-- The condition of an integer condition of x86-64 after SUB or CMP, and whether its operands change places. -/
def xCond : Nat → Option (Cond × Bool)
  | 2 => some (.ult, false) | 3 => some (.uge, false) | 4 => some (.eq, false) | 5 => some (.ne, false)
  | 6 => some (.uge, true) | 7 => some (.ult, true) | 12 => some (.lt, false) | 13 => some (.ge, false) | 14 => some (.le, false) | 15 => some (.gt, false)
  | _ => none

/-- How two floats compare if a condition holds after UCOMISD. -/
def xMask : Nat → Option Mask
  | 2 => some 9 | 3 => some 6 | 4 => some 10 | 5 => some 5 | 6 => some 11 | 7 => some 4 | 10 => some 8 | 11 => some 7
  | _ => none

/-- Condition cc after an instruction with these flags. -/
def mkFlag (cc : Nat) (f : Term) : Term :=
  match f with
  | .op2 .xfSub a b => match cc with
    | 0 => mkOp2 .ovfSub a b
    | 1 => .op2 (.cmp .eq) (mkOp2 .ovfSub a b) (.cst 0)
    | cc => match xCond cc with
      | some (c, false) => mkOp2 (.cmp c) a b
      | some (c, true) => mkOp2 (.cmp c) b a
      | none => .op1 (.xflag cc) f
  | .op2 .xfAdd a b => if cc = 0 then mkOp2 .ovfAdd a b else .op1 (.xflag cc) f
  | .op2 .xfMul a b => if cc = 0 then mkOp2 .ovfMul a b else .op1 (.xflag cc) f
  | .op2 .xfF a b => match xMask cc with
    | some m => mkRel m a b
    | none => .op1 (.xflag cc) f
  | f => .op1 (.xflag cc) f

def mkOp1 (o : Op1) (a : Term) : Term :=
  match o with
  | .known => a
  | .xflag cc => mkFlag cc a
  | .fneg => mkOp2 .xor a (.cst minInt)
  | .fabs => mkOp2 .and a (.cst maxInt)
  | o => match mk1 o a with
    | .op2 o a b => mkOp2 o a b
    | t => t

def mkLo (s : String) (o : Int) (t : Term) : Term := if t = .page s o then .sym s o else .lo s o t

/-- The claim "the condition t is not 0" is the claim "u ≠ 0 is s" for `normCond t = (u, s)`: negations are taken off. -/
def normCond : Term → Term × Bool
  | .op2 (.cmp .ne) x (.cst 0) => match x with
    | .op2 (.cmp _) _ _ | .op2 (.fcmp _) _ _ | .op2 (.frel _) _ _ | .op2 .ovfAdd _ _ | .op2 .ovfSub _ _ => normCond x
    | x => (.op2 (.cmp .eq) x (.cst 0), false)
  | .op2 (.cmp .eq) x (.cst 0) => match x with
    | .op2 (.cmp _) _ _ | .op2 (.fcmp _) _ _ | .op2 (.frel _) _ _ | .op2 .ovfAdd _ _ | .op2 .ovfSub _ _ => let r := normCond x; (r.1, !r.2)
    | x => (.op2 (.cmp .eq) x (.cst 0), true)
  | .op2 (.cmp c) a b => match c with
    | .ne | .ge | .gt | .uge => (.op2 (.cmp c.neg) a b, false)
    | c => (.op2 (.cmp c) a b, true)
  | .op2 (.frel m) a b => if m &&& 8 ≠ 0 then (.op2 (.frel (~~~m)) a b, false) else (.op2 (.frel m) a b, true)
  | t => (t, true)

/-- u is a condition as `normCond` gives it. The smaller and the larger of two numbers have one form each. -/
def selNorm (u a b : Term) : Term :=
  let least (p q : Term) : Term := .op3 .sel (.op2 (.cmp .lt) p q) p q
  let most (p q : Term) : Term := .op3 .sel (.op2 (.cmp .lt) p q) q p
  match u with
  | .cst v => if v ≠ 0 then a else b
  | .op2 (.cmp r) x y =>
    if r = .lt ∨ r = .le then
      if a = x ∧ b = y then if after x y then least y x else least x y
      else if a = y ∧ b = x then if after x y then most y x else most x y
      else .op3 .sel u a b
    else .op3 .sel u a b
  | u => .op3 .sel u a b

/-- a if c is not 0, else b. -/
def mkSel (c a b : Term) : Term := if (normCond c).2 then selNorm (normCond c).1 a b else selNorm (normCond c).1 b a

def mk3 (o : Op3) (a b c : Term) : Term :=
  let neg (t : Term) : Term := mkOp2 .xor t (.cst minInt)
  match o with
  | .sel => mkSel a b c
  | .fmsub => .op3 .fmadd (neg a) b c
  | .fnmsub => .op3 .fmadd a b (neg c)
  | .fnmadd => .op3 .fmadd (neg a) b (neg c)
  | .divq => if a = mkOp2 .sar b (.cst 63) then mkOp2 .sdiv b c else .op3 .divq a b c
  | .divBad => match c with
    | .cst v => if a = mkOp2 .sar b (.cst 63) ∧ v ≠ 0 ∧ v ≠ -1 then .cst 0 else .op3 .divBad a b c
    | c => .op3 .divBad a b c
  | o => .op3 o a b c

/-- `subst f ew eh t` is t with the registers replaced by `f`, read in the memory after ew changes (eh for headers). -/
def subst (f : Nat → Option Term) (ew eh : Nat) : Term → Option Term
  | .reg r => f r
  | .res _ => none
  | .cst v => some (.cst v)
  | .sym s o => some (.sym s o)
  | .page s o => some (.page s o)
  | .lo s o t => do some (mkLo s o (← subst f ew eh t))
  | .op1 o a => do some (mkOp1 o (← subst f ew eh a))
  | .op2 o a b => do some (mkOp2 o (← subst f ew eh a) (← subst f ew eh b))
  | .op3 o a b c => do some (mk3 o (← subst f ew eh a) (← subst f ew eh b) (← subst f ew eh c))
  | .load _ size a => do some (.load ew size (← subst f ew eh a))
  | .hdr _ a => do some (.hdr eh (← subst f ew eh a))
  | .find _ m k => do some (.find ew (← subst f ew eh m) (← subst f ew eh k))

end Zepto
/-! The rules by which two terms are brought to one form. Every rule is a function here and a theorem: the new term has the value of the old one. -/
