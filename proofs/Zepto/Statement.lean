import Zepto.X86
/-! What the main theorems of `CheckProof.lean` say, `checkFn_sound` and `checkX86_sound`. To know what they claim, read this file and what it
speaks of: `Term.lean` (values, operations, `Env`: the world outside and what is assumed of it), `Core.lean` (programs and their runs),
`IR.lean` (`Code.prog`: what the instructions of the compiler mean), `Arm.lean` and `X86.lean` (`armProg`, `x86Prog`: what the machine code
means). The rest, checker and proofs, need not be read: Lean has checked it. -/
namespace Zepto

variable {E : Env}

/-- A place in a run: the operations that are left in the block, its end, the state. -/
abbrev Conf (E : Env) := List Op × Exit × State E

def at_ (P : Prog) (j : Nat) (s : State E) : Conf E := (P.blocks[j]!.ops, P.blocks[j]!.exit, s)

/-- The beginning of a program whose last block is the entry. -/
def begin_ (P : Prog) (s : State E) : Conf E := at_ P (P.blocks.size - 1) s

/-- The program ends with r. -/
def EndsWith (P : Prog) (c : Conf E) (r : Result E) : Prop := ∃ n, run P n c.1 c.2.1 c.2.2 = some r

/-- The places that a run comes to. -/
inductive Reach (P : Prog) (c0 : Conf E) : Conf E → Prop
  | start : Reach P c0 c0
  | go {op ops x s s'} : Reach P c0 (op :: ops, x, s) → stepOp P op s = .go s' → Reach P c0 (ops, x, s')
  | catch_ {op ops x s s' h} : Reach P c0 (op :: ops, x, s) → stepOp P op s = .catch_ h s' → Reach P c0 (at_ P h s')
  | jmp {t s} : Reach P c0 ([], .jmp t, s) → Reach P c0 (at_ P t s)
  | br {e t f s} : Reach P c0 ([], .br e t f, s) → Reach P c0 (at_ P (if s.val e ≠ 0 then t else f) s)
  | enter {a pos t h s v w} : Reach P c0 ([], .enter a pos t h, s) → E.call s.world (some "rt_try_enter") [s.val a] pos = .ret v w →
      Reach P c0 (at_ P t ⟨killLocs w P.killed s.loc, w, (s.val a, h) :: s.tries⟩)

/-- An assumption on the instructions: every load that they mark as one of a header word reads the header of a list or string. -/
def HeadersOk (P : Prog) (c0 : Conf E) : Prop :=
  ∀ d e a ops x s, Reach P c0 (.set d (.hdr e a) :: ops, x, s) → E.hdr s.world (s.val a) = E.load s.world 8 (s.val a)

/-- The result with the registers that a function gives back besides. -/
def Result.with_ (l : List W) : Result E → Result E
  | .ret vs w => .ret (vs ++ l) w
  | r => r

/-! ## The two calling conventions -/

/-- Where the calling convention puts the parameters, and the registers that the function must leave as they were: location of the machine,
register of the source. -/
def armStart (f : Fn) : List (Nat × Nat) :=
  (argLocs inLoc (f.params.map fun p => f.after.float[p]!)).zip f.params ++ keptLocs.map fun l => (l, keptReg l)

/-- The same for x86-64. -/
def x86Start (f : Fn) : List (Nat × Nat) :=
  (xArgLocs inLoc (f.params.map fun p => f.tidy.float[p]!)).zip f.params ++ xKept.map fun l => (l, keptReg l)

/-! ## The claim -/

/-- The machine code T, entered at its block `entry`, does what S does. For every environment and every state of the machine at the entry there
is a state of S with the same memory, in which the parameters hold what the calling convention put into their places (`start`), and from
there on: S never ends `wrong`, and T ends with r if and only if S does, and besides it gives back the registers `kept` as it found them.
`HeadersOk` is the assumption on the instructions, `I`. -/
def Runs (I S T : Prog) (entry : Nat) (start : List (Nat × Nat)) (kept : List Nat) : Prop :=
  ∀ (E : Env) (m : State E), m.tries = [] →
    ∃ s : State E, s.world = m.world ∧ s.tries = [] ∧ (∀ l r, (l, r) ∈ start → s.loc r = m.loc l) ∧ ¬ EndsWith S (begin_ S s) .wrong ∧
      (HeadersOk I (begin_ I s) → ∀ r, EndsWith T (at_ T entry m) r ↔ ∃ r', EndsWith S (begin_ S s) r' ∧ r = r'.with_ (kept.map m.loc))

end Zepto
