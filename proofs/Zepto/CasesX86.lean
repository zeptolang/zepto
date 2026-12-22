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
def pair (e : Term) (w : Way) (rest : List Op := []) (x : Exit := ret [r 4]) : Prog × Prog × Claims :=
  let T : Prog := { blocks := w.add #[⟨rest, x⟩], killed := [] }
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
def idiv (h l d : Term) : Way := set (quo l d) [.guard (.op3 .divBad h l d) "#DE" [] {}]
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
#guard let (S, T, cs) := pair (fmin (r 0) (r 1)) (on (rel 2 (r 0) (r 1)) (set (or_ (r 0) (r 1))) (set (fmin (r 0) (r 1)))) [.set 5 (.op2 .add (r 4) (n 1))] (ret [r 5])
  good S T cs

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
#guard !accepts (minusFn swapped swapped sub_)  -- tidy
#guard !accepts (minusFn sub_ sub_ sub_ (sub := 0x03))  -- the code: an addition
#guard says (checkX86 (framed 21 0 0 true)) "a write beside the words of the frame"
/-- The same for ARM64: stp x29, x30, [sp, #-16]!; mov x29, sp; sub x0, x0, x1; ldp x29, x30, [sp], #16; ret. Register 2 lives in x0. -/
def armMinus (before after tidy : Code) (sub : Nat := 0xCB010000) : Fn :=
  { params := [0, 1], before, after, tidy, place := #[0], place2 := #[some 0], home := #[0, 1, 0, 3, -1, -1, -1, -1], at_ := #[2]
    code := #[0xA9BF7BFD, 0x910003FD, sub, 0xA8C17BFD, 0xD65F03C0] }
def acceptsArm (f : Fn) : Bool := match checkFn f with | .ok _ => true | .error _ => false
#guard acceptsArm (armMinus sub_ sub_ sub_)
#guard !acceptsArm (armMinus swapped sub_ sub_)  -- optimize
#guard !acceptsArm (armMinus sub_ swapped swapped)
#guard !acceptsArm (armMinus swapped swapped sub_)  -- tidy
#guard !acceptsArm (armMinus sub_ sub_ sub_ (sub := 0x8B010000))  -- the code: an addition
#guard says (checkFn (framed 21 0 0 true)) "a write beside the words of the frame"
#guard says (checkCode (minusFn sub_ sub_ (code "sub" (keptReg 3) 0 1)) {}) "a register that is none"
/-- `if a < 2 { return a }`, then what `more` says; the frame comes behind the branch: cmp x0, #2; b.ge 3; ret; `last`, the check of the stack
(adrp x16; ldr x16, [x16]; cmp sp, x16; b.lo), stp x29, x30, [sp, #-16]!; mov x29, sp; `first`; ldp x29, x30, [sp], #16; ret; the full stack. -/
def lateFrame (more : Array Ins) (last first : Nat) : Fn :=
  let c : Code := { float := #[false, false], blocks := #[#[{ ins "br" none (some 0) none with imm := 2, cond := .ge, t := 2, e := 1 }], #[ins "ret" none (some 0) none], more] }
  { params := [0], before := c, after := c, tidy := c, place := #[0, 1, 2], place2 := #[some 0, some 1, some 2], home := #[0, 0], at_ := #[0, 2, 3], enter := 4
    rels := #[⟨4, 1, "rt_stack_limit", 0⟩, ⟨5, 3, "rt_stack_limit", 0⟩, ⟨15, 0, "rt_stack_overflow", 0⟩]
    code := #[0xF100081F, 0x5400004A, 0xD65F03C0, last, 0x90000010, 0xF9400210, 0xEB3063FF, 0x540000C3, 0xA9BF7BFD, 0x910003FD, first, 0xA8C17BFD, 0xD65F03C0,
      0xA9BF7BFD, 0x910003FD, 0x94000000] }
def isTwo := #[{ ins "set" (some 1) (some 0) none with imm := 2 }, ins "ret" none (some 1) none]
#guard !acceptsArm (lateFrame isTwo 0xF100081F 0x9A9F17E0)                           -- cmp x0, #2 before it; cset x0, eq behind it
#guard !acceptsArm (lateFrame #[ins "ret" none (some 0) none] 0xAA0003F0 0xAA1003E0)  -- mov x16, x0 before it; mov x0, x16 behind it
#guard acceptsArm (lateFrame #[ins "ret" none (some 0) none] 0xAA0003F1 0xAA1103E0)   -- the same with x17

/-! Ways through the machine code that are none of the source. `small`: a function of one parameter, whose blocks begin at `at_`. -/
def small (blocks : Array (Array Ins)) (at_ : Array Nat) (enter : Nat) (words : Array Nat) (rels : Array Rel := #[]) (home : Array Int := #[0, 0]) : Fn :=
  let c : Code := { float := #[false, false], blocks }
  { params := [0], before := c, after := c, tidy := c, place := (List.range blocks.size).toArray, place2 := ((List.range blocks.size).map some).toArray
    home, at_, enter, rels, code := words, lines := #[(9, 7, 1)] }
def tells (f : Fn) (m : String) : Bool := match checkFn f with | .error e => (e.splitOn m).length > 1 | .ok _ => false
def goTo (cond : Cond) (imm : Int) (t e : Nat) : Ins := { ins "br" none (some 0) none with imm, cond, t, e }
def jump (t : Nat) : Ins := { ins "jmp" none none none with t }
-- `if a >= 2 {}; return a`: cmp x0, #2; b.ge; ret; an error with a record: stp; mov; brk; then stp; mov; and back to `ret`, with sp 16 too low
def comesBack (w : Array Nat) := small #[#[goTo .ge 2 2 1], #[ins "ret" none (some 0) none], #[jump 1]] #[0, 2, 6] 3
  (#[0xF100081F, 0x540000AA, 0xD65F03C0, 0xA9BF7BFD, 0x910003FD, 0xD4200020] ++ w)
#guard tells (comesBack #[0xA9BF7BFD, 0x910003FD, 0x17FFFFFA]) "a jump back from behind a frame record"
#guard acceptsArm (small #[#[goTo .ge 2 2 1], #[ins "ret" none (some 0) none], #[jump 1]] #[0, 2, 3] 4 #[0xF100081F, 0x5400004A, 0xD65F03C0, 0x17FFFFFF])  -- without the record
-- `while a != 0 {}; return a`: cbnz x0; ret. To itself, and to 1,000 words before the function; the same by `b`
def waits (w : Nat) := small #[#[goTo .ne 0 0 1], #[ins "ret" none (some 0) none]] #[0, 1] 2 #[w, 0xD65F03C0]
#guard acceptsArm (waits 0xB5000000) && tells (waits (0xB5000000 + 32 * (2 ^ 19 - 1000))) "a jump out of the function"
def rounds (n : Nat) := small #[#[goTo .eq 0 1 2], #[ins "ret" none (some 0) none], #[jump 0]] #[0, 1, 2] 3 #[0xB5000040, 0xD65F03C0, 0x14000000 + (2 ^ 26 - n)]
#guard acceptsArm (rounds 2) && tells (rounds 5000) "a jump out of the function"
-- a + 1: adds x0, x0, #1; b.vs; ret; then as above, and an error: to its record, and past it
def sum1 (b : Nat) := small #[#[{ ins "addv" (some 1) (some 0) none with imm := 1, pos := (7, 1) }, ins "ret" none (some 1) none]] #[0] 3
  #[0xB1000400, b, 0xD65F03C0, 0xA9BF7BFD, 0x910003FD, 0xD4200020, 0xA9BF7BFD, 0x910003FD, 0x94000000] #[⟨8, 0, "overflow", 0⟩]
#guard acceptsArm (sum1 (0x54000006 + 32 * 5)) && tells (sum1 (0x54000006 + 32 * 7)) "a jump past a frame record"
-- a register that the source reads before it sets it: it is not in x29, nor in x16 behind the check of the stack, as the caller left them
def unset (home : Int) (words : Array Nat) (rels : Array Rel) := small #[#[ins "ret" none (some 1) none]] #[words.size - 6] 0 words rels #[0, home]
def limit (w : Nat) := #[0x90000010, 0xF9400210, 0xEB3063FF, 0x540000C3, 0xA9BF7BFD, 0x910003FD, w, 0xA8C17BFD, 0xD65F03C0, 0xA9BF7BFD, 0x910003FD, 0x94000000]
def limits : Array Rel := #[⟨0, 1, "rt_stack_limit", 0⟩, ⟨1, 3, "rt_stack_limit", 0⟩, ⟨11, 0, "rt_stack_overflow", 0⟩]
#guard acceptsArm (unset 9 (limit 0xAA0903E0) limits) && !acceptsArm (unset 16 (limit 0xAA1003E0) limits)
#guard says (checkFn (unset 29 (limit 0xAA1D03E0) limits)) "x18 or x29 is read"
-- `while true {}`: no code, or none behind the beginning of the frame
#guard says (checkFn (small #[#[jump 0]] #[0] 0 #[])) "the frame is made behind the code"
#guard says (checkFn (small #[#[jump 0]] #[0] 0 #[0xA9BF7BFD, 0x910003FD])) "nothing behind the beginning of the frame"

end Zepto.Cases
