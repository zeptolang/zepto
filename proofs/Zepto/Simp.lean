import Zepto.Term
namespace Zepto
open Term

def Cond.neg : Cond → Cond
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .le => .gt | .gt => .le | .ult => .uge | .uge => .ult

/-- The integer condition of a condition code after CMP. -/
def intCond : Nat → Option Cond
  | 0 => some .eq | 1 => some .ne | 11 => some .lt | 13 => some .le | 12 => some .gt | 10 => some .ge | 3 => some .ult | 2 => some .uge
  | _ => none

/-- The float condition of a condition code after FCMP (`a64fcond` in `selfnative/arm64.zepto`). -/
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
  | .ovfMul => .op2 (.cmp .ne) (.op2 .smulh a (.cst v)) (.op2 .sar (.op2 .mul a (.cst v)) (.cst 63))
  | o => .op2 o a (.cst v)

def mk2 (o : Op2) (a b : Term) : Term :=
  match a, b with
  | .cst u, .cst v => match fold2 o u v with
    | some r => .cst r
    | none => mk2c o a v
  | a, .cst v => mk2c o a v
  | a, b => match o with
    | .ovfMul => .op2 (.cmp .ne) (.op2 .smulh a b) (.op2 .sar (.op2 .mul a b) (.cst 63))
    | o => .op2 o a b

def mkLo (s : String) (o : Int) (t : Term) : Term := if t = .page s o then .sym s o else .lo s o t

/-- `subst f ew eh t` is t with the registers replaced by `f`, read in the memory after ew changes (eh for headers). -/
def subst (f : Nat → Option Term) (ew eh : Nat) : Term → Option Term
  | .reg r => f r
  | .res _ => none
  | .cst v => some (.cst v)
  | .sym s o => some (.sym s o)
  | .page s o => some (.page s o)
  | .lo s o t => do some (mkLo s o (← subst f ew eh t))
  | .op1 o a => do some (mk1 o (← subst f ew eh a))
  | .op2 o a b => do some (mk2 o (← subst f ew eh a) (← subst f ew eh b))
  | .op3 o a b c => do some (.op3 o (← subst f ew eh a) (← subst f ew eh b) (← subst f ew eh c))
  | .load _ size a => do some (.load ew size (← subst f ew eh a))
  | .hdr _ a => do some (.hdr eh (← subst f ew eh a))
  | .find _ m k => do some (.find ew (← subst f ew eh m) (← subst f ew eh k))

/-- The claim "the condition t is not 0" is the claim "u ≠ 0 is s" for `normCond t = (u, s)`: negations are taken off. -/
def normCond : Term → Term × Bool
  | .op2 (.cmp .ne) x (.cst 0) => match x with
    | .op2 (.cmp _) _ _ | .op2 (.fcmp _) _ _ => normCond x
    | x => (.op2 (.cmp .eq) x (.cst 0), false)
  | .op2 (.cmp .eq) x (.cst 0) => match x with
    | .op2 (.cmp _) _ _ | .op2 (.fcmp _) _ _ => let r := normCond x; (r.1, !r.2)
    | x => (.op2 (.cmp .eq) x (.cst 0), true)
  | .op2 (.cmp c) a b => match c with
    | .ne | .ge | .gt | .uge => (.op2 (.cmp c.neg) a b, false)
    | c => (.op2 (.cmp c) a b, true)
  | t => (t, true)

end Zepto
/-! The rules by which two terms are brought to one form. Every rule is a function here and a theorem: the new term has the value of the old one. -/
