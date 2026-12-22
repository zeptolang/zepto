import Zepto.CheckX86
import Zepto.Cases
/-! As `Cases.lean`, for the rules that the code for x86-64 needs: it computes one instruction of the source on several ways. -/
namespace Zepto.Cases

/-- How the target computes register 4: after some operations, or by a condition on one of two ways. -/
inductive Way | set (t : Term) (ops : List Op := []) | on (c : Term) (yes no : Way)
open Way

def Way.add : Way → Array Block → Array Block
  | .set t ops, bs => bs.push ⟨ops ++ [.set 4 t], .jmp 0⟩
  | .on c y n, bs => let l := y.add bs; let l' := n.add l; l'.push ⟨[], .br c (l.size - 1) (l'.size - 1)⟩

/-- The source sets register 4 to e, the target takes ways; both arrive before `rest` and the exit. -/
def pair (e : Term) (w : Way) (rest : List Op := []) (x : Exit := .ret [r 4]) : Prog × Prog × Claims :=
  let T : Prog := ⟨w.add #[⟨rest, x⟩], []⟩
  (prog [([.set 4 e] ++ rest, x)], T, [(0, { at_ := (0, 1), rel := same [4] }), (T.blocks.size - 1, { at_ := (0, 0), rel := same [0, 1, 2, 3] })])
def right (e : Term) (w : Way) (x : Nat := 1) : Bool := let (S, T, cs) := pair e w; ok S T cs && result S x == result T x && (result S x).isSome
def wrong (e : Term) (w : Way) (x : Nat := 1) : Bool := let (S, T, cs) := pair e w; bad S T cs x

-- floats, by their bits: 1.0, 2.0, 5.0, 1.5, 1e300, -0.0, not a number
def one1 := n 0x3FF0000000000000
def two := n 0x4000000000000000
def five := n 0x4014000000000000
def half3 := n 0x3FF8000000000000
def big := n 0x7E37E43C8800759C
def zero := n 0
def nan := n 0x7FF8000000000000
def minus (t : Term) : Term := .op2 .xor t (.cst minInt)
def rel (m : Mask) (a b : Term) : Term := .op2 (.frel m) a b
def or_ (a b : Term) : Term := .op2 .or a b
def plus (a b : Term) : Term := .op2 .fadd a b
def less (a b : Term) : Term := .op3 .sel (rel 1 a b) a b
def more (a b : Term) : Term := .op3 .sel (rel 4 a b) a b

/-! ## The smaller and the larger of two floats -/

def fmin (a b : Term) : Term := .op2 .fmin a b
def fmax (a b : Term) : Term := .op2 .fmax a b
#guard [(one1, two), (two, one1), (minus zero, zero), (zero, minus zero), (nan, one1), (one1, nan), (five, five), (nan, nan)].all fun (a, b) =>
  right (fmin a b) (on (rel 2 a b) (set (or_ a b)) (on (rel 8 a b) (set (plus a b)) (set (less a b)))) &&
  right (fmax a b) (on (rel 2 a b) (set (.op2 .and a b)) (on (rel 8 a b) (set (plus a b)) (set (more a b))))
-- `minsd` and `maxsd` alone: wrong for two zeros and for NaN; `or`, `and`, `add` alone: wrong for the others
#guard wrong (fmin (minus zero) zero) (on (rel 8 (minus zero) zero) (set (plus (minus zero) zero)) (set (less (minus zero) zero)))
#guard wrong (fmin nan one1) (on (rel 2 nan one1) (set (or_ nan one1)) (set (less nan one1)))
#guard wrong (fmin nan five) (on (rel 10 nan five) (set (or_ nan five)) (set (less nan five)))
#guard wrong (fmin one1 two) (on (rel 7 one1 two) (set (or_ one1 two)) (set (plus one1 two)))
#guard wrong (fmin one1 two) (set (plus one1 two))
#guard wrong (fmax zero (minus zero)) (on (rel 8 zero (minus zero)) (set (plus zero (minus zero))) (set (more zero (minus zero))))
#guard wrong (fmax nan one1) (on (rel 2 nan one1) (set (.op2 .and nan one1)) (set (more nan one1)))
#guard wrong (fmax nan five) (on (rel 10 nan five) (set (.op2 .and nan five)) (set (more nan five)))
#guard wrong (fmax one1 two) (on (rel 7 one1 two) (set (.op2 .and one1 two)) (set (plus one1 two)))
#guard wrong (fmax one1 two) (set (plus one1 two))

/-! ## What is known of two floats -/

-- a comparison with a third one says nothing
#guard wrong (fmin (minus zero) zero) (on (rel 1 (minus one1) zero) (set (less (minus zero) zero)) (set (fmin (minus zero) zero)))
#guard wrong (fmin (minus zero) zero) (on (rel 1 (minus zero) one1) (set (less (minus zero) zero)) (set (fmin (minus zero) zero)))
-- a condition that did not hold, and one that did
#guard wrong (fmin (minus zero) zero) (on (rel 5 (minus zero) zero) (set (less (minus zero) zero)) (set (less (minus zero) zero)))
#guard wrong (fmin one1 two) (on (rel 7 one1 two) (set (plus one1 two)) (set (plus one1 two)))
-- a float compared with itself is equal or NaN
#guard right (fmin nan nan) (on (rel 2 nan nan) (set (or_ nan nan)) (set (plus nan nan)))
-- a second question: open, answered no, answered yes
#guard wrong (fmin two one1) (on (rel 1 two one1) (set (fmin two one1)) (set (n 7)))
#guard wrong (fmin one1 two) (on (rel 1 one1 two) (on (rel 6 one1 two) (set (fmin one1 two)) (set (n 7))) (set (fmin one1 two)))
#guard wrong (fmin one1 one1) (on (rel 2 one1 one1) (on (rel 9 one1 one1) (set (fmin one1 one1)) (set (n 7))) (set (fmin one1 one1)))
#guard wrong (fmin five (minus five)) (on (rel 4 five (minus five)) (on (rel 9 five (minus five)) (set (fmin five (minus five))) (set (n 7))) (set (fmin five (minus five))))

/-! ## Division -/

def quo (a b : Term) : Term := .op2 .sdiv a b
def signOf (a : Term) : Term := .op2 .sar a (n 63)
/-- `idiv` with h in rdx: an exception, or the quotient. -/
def idiv (h l d : Term) : Way := set (quo l d) [.guard (.op3 .divBad h l d) "#DE" [] (0, 0)]
def division (l d : Term) (h : Term := signOf l) : Way := on (small d) (idiv h l d) (set (.op2 .mul l d))
def minus6 : Term := .cst (-6)
#guard [0, 1, 2 ^ 64 - 1, 2 ^ 64 - 2, 7].all fun x => right (quo minus6 (r 1)) (division minus6 (r 1)) x && right (quo (.cst minInt) (r 1)) (division (.cst minInt) (r 1)) x
#guard wrong (quo (r 1) (r 2)) (set (.op2 .mul (r 1) (r 2)))
#guard wrong (quo minus6 (r 1)) (idiv (signOf minus6) minus6 (r 1)) (2 ^ 64 - 1)
#guard wrong (quo minus6 (r 1)) (division minus6 (r 1) (n 0)) 0
#guard wrong (quo minus6 (r 1)) (on (small (r 1)) (on (.op3 .divBad (signOf minus6) minus6 (r 1)) (set (quo minus6 (r 1))) (set (n 7))) (set (quo minus6 (r 1))))
-- the question asked twice: the answer is known
#guard right (quo minus6 (r 1)) (on (.op3 .divBad (n 0) minus6 (r 1)) (on (.op3 .divBad (n 0) minus6 (r 1)) (set (quo minus6 (r 1))) (set (n 7))) (set (quo minus6 (r 1))))

/-! ## From float to int -/

def cvtt (a : Term) : Term := .op1 .cvtt a
def smallest (a : Term) : Term := .op2 .ovfSub (cvtt a) (n 1)
def ftoi (a : Term) : Term := .op1 .ftoi a
#guard [one1, half3, minus half3, zero, big, minus big, nan].all fun a =>
  right (ftoi a) (on (smallest a) (on (rel 8 a zero) (set zero) (on (rel 4 a zero) (set (.op1 .not (cvtt a))) (set (cvtt a)))) (set (cvtt a)))
#guard wrong (ftoi big) (set (cvtt big))
#guard wrong (ftoi half3) (on (rel 4 half3 zero) (set (.op1 .not (cvtt half3))) (set (ftoi half3)))
#guard wrong (ftoi big) (on (smallest big) (set zero) (set (cvtt big)))
#guard wrong (ftoi nan) (on (smallest nan) (on (rel 3 nan zero) (set (cvtt nan)) (set (.op1 .not (cvtt nan)))) (set (cvtt nan)))
#guard wrong (ftoi (minus big)) (on (smallest (minus big)) (on (rel 8 (minus big) zero) (set zero) (set (.op1 .not (cvtt (minus big))))) (set (cvtt (minus big))))
#guard wrong (ftoi nan) (on (smallest nan) (on (rel 4 nan zero) (set (.op1 .not (cvtt nan))) (set (cvtt nan))) (set (cvtt nan)))
#guard wrong (ftoi big) (on (smallest big) (on (rel 8 big zero) (set zero) (set (cvtt big))) (set (cvtt big)))

/-! ## Rounding down and up -/

def whole (a : Term) : Term := .op1 .itof (cvtt a)
def signed (a t : Term) : Term := or_ (.op2 .shl (.op2 .shr a (n 63)) (n 63)) t
def down (a : Term) : Term := .op1 .ffloor a
def up (a : Term) : Term := .op1 .fceil a
def below (a : Term) : Term := signed a (.op2 .fsub (whole a) one1)
def above (a : Term) : Term := signed a (plus (whole a) one1)
#guard [one1, half3, minus half3, zero, minus zero, big, minus big, nan].all fun a =>
  right (down a) (on (smallest a) (set a) (on (rel 4 (whole a) a) (set (below a)) (set (signed a (whole a))))) &&
  right (up a) (on (smallest a) (set a) (on (rel 1 (whole a) a) (set (above a)) (set (signed a (whole a)))))
#guard wrong (down half3) (set half3)
#guard wrong (down big) (on (rel 4 (whole big) big) (set (below big)) (set (signed big (whole big))))
#guard wrong (down (minus half3)) (on (smallest (minus half3)) (set (minus half3)) (set (signed (minus half3) (whole (minus half3)))))
#guard wrong (down half3) (on (smallest half3) (set half3) (set (below half3)))
#guard wrong (down (minus zero)) (on (smallest (minus zero)) (set (minus zero)) (on (rel 4 (whole (minus zero)) (minus zero)) (set (below (minus zero))) (set (whole (minus zero)))))

/-! ## Where the ways meet -/

-- the operation behind them is pure: the source must not run on
#guard let (S, T, cs) := pair (fmin (r 0) (r 1)) (on (rel 2 (r 0) (r 1)) (set (or_ (r 0) (r 1))) (set (fmin (r 0) (r 1)))) [.set 5 (.op2 .add (r 4) (n 1))] (.ret [r 5])
  good S T cs

/-! ## The runtime's `fma` -/

def fused (d : Nat) (a b c : Term) := plain [.set d (.op3 .fmadd a b c)] (.ret [r 3])
def fusedCall (a b c : Term) := plain [call "fma" [a, b, c] (some 3)] (.ret [r 3, r 50])
#guard bridge (fused 3 two five one1) (fusedCall two five one1) [50]
#guard apart (fused 4 two five one1) (fusedCall two five one1)
#guard apart (fused 3 one1 five one1) (fusedCall two five one1)
#guard apart (fused 3 two one1 one1) (fusedCall two five one1)
#guard apart (fused 3 two five two) (fusedCall two five one1)

/-! ## A whole function: `f(a, b) = a - b` -/

def ins (op : String) (dst a b : Option Nat) : Ins :=
  { op, dst, a, b, c := none, imm := 0, cond := .eq, size := 0, hdr := false, pos := (0, 0), sym := "", t := 0, e := 0, args := [] }
def code (o : String) (d a b : Nat) (ret : Nat := d) : Code := { blocks := #[#[ins o (some d) (some a) (some b), ins "ret" none (some ret) none]], float := Array.replicate 8 false }
/-- push rbp; mov rbp, rsp; mov rax, rdi; sub rax, rsi; pop rbp; ret. Register 2 lives in rax. -/
def minusFn (before after tidy : Code) (sub : Nat := 0x2b) : Fn :=
  { params := [0, 1], before, after, tidy, place := #[0], place2 := #[some 0], home := #[7, 6, 0, 3, -1, -1, -1, -1], at_ := #[4], insAt := #[4, 10]
    code := #[0x55, 0x48, 0x89, 0xe5, 0x48, 0x8b, 0xc7, 0x48, sub, 0xc6, 0x5d, 0xc3] }
def says (r : Except String Unit) (m : String) : Bool := match r with | .error e => e == m | .ok _ => false
def accepts (f : Fn) : Bool := match checkX86 f with | .ok _ => true | .error _ => false
def sub_ := code "sub" 2 0 1
def swapped := code "sub" 2 1 0
#guard accepts (minusFn sub_ sub_ sub_)
#guard !accepts (minusFn swapped sub_ sub_)  -- optimize
#guard !accepts (minusFn sub_ swapped swapped (sub := 0x2b))
#guard !accepts (minusFn swapped swapped sub_)  -- x86_tidy
#guard !accepts (minusFn sub_ sub_ sub_ (sub := 0x03))  -- the code: an addition
#guard says (checkX86 (lengthOf true false 0)) "a header is read through a register that may be null"
#guard says (checkX86 (framed 21 0 0 true)) "a write beside the words of the frame"
#guard says (checkCode (minusFn sub_ sub_ (code "sub" (keptReg 3) 0 1))) "the two readings of the instructions do not go together"

end Zepto.Cases
