import Zepto.X86
/-! What the main theorems of `CheckProof.lean` say, `checkFn_sound` and `checkX86_sound`. To know what they claim, read this file and what it
speaks of: `Term.lean` (values, operations, `Env`: the world outside and what is assumed of it), `Core.lean` (programs and their runs),
`IR.lean` (`Code.prog`: what the instructions of the compiler mean), `Arm.lean` and `X86.lean` (`armProg`, `x86Prog`: what the machine code
means). The rest, checker and proofs, need not be read: Lean has checked it. -/
namespace Zepto

variable {E : Env}

/-- The beginning of a program whose last block is the entry. -/
def begin_ (P : Prog) (s : State E) : Conf E := at_ P (P.blocks.size - 1) s

/-- The program ends with r. -/
def EndsWith (P : Prog) (c : Conf E) (r : Result E) : Prop := ∃ n, run P n c = some r

/-- The places that a run comes to. -/
inductive Reach (P : Prog) (c0 : Conf E) : Conf E → Prop
  | start : Reach P c0 c0
  | step {c c'} : Reach P c0 c → step P c = .ok c' → Reach P c0 c'

/-- In the text of the program a marked load at the address that is a now may follow: `a` follows the copies `d := q`, no register of it gets
another value before the load, and no branch looks at one: it may ask whether there is a list at all. -/
inductive Ahead (P : Prog) : Term → List Op → Exit → Prop
  | here {a op ops x} : .header a ∈ op.reads → Ahead P a (op :: ops) x
  | over {a op ops x} : (∀ r ∈ a.regs, op.dst? ≠ some r) → Ahead P a ops x → Ahead P a (op :: ops) x
  | copy {a d q ops x} : Ahead P a ops x → Ahead P (a.put d q) (.set d (.reg q) :: ops) x
  | into {a x t} : t ∈ x.ahead → (∀ r ∈ a.regs, r ∉ x.uses) → Ahead P a P.blocks[t]!.ops P.blocks[t]!.exit → Ahead P a [] x

/-- The assumption on what the translator marks: wherever the program comes, a register through which a marked load may follow holds a list, a
string or a map already. -/
def HeadersOk (P : Prog) (c0 : Conf E) : Prop :=
  ∀ a c, Reach P c0 c → Ahead P a c.1 c.2.1 → E.canRead c.2.2.world (.header (c.2.2.val a)) = true

/-- The result with the registers that a function gives back besides. -/
def Result.with_ (l : List W) : Result E → Result E
  | .ret k vs w => .ret k (vs ++ l) w
  | r => r

/-! ## The two calling conventions -/

/-- Where the calling convention puts the parameters, and the registers that the function must leave as they were: location of the machine,
register of the source. -/
def armStart (f : Fn) : List (Nat × Nat) :=
  (argLocs inLoc (f.params.map f.before.isFloat)).zip f.params ++ keptLocs.map fun l => (l, keptReg l)

/-- The same for x86-64. -/
def x86Start (f : Fn) : List (Nat × Nat) :=
  (xArgLocs inLoc (f.params.map f.before.isFloat)).zip f.params ++ xKept.map fun l => (l, keptReg l)

/-! ## The claim -/

/-- The machine code T, entered at its block `entry`, does what S does.

`place` says for every register of the source which location of the machine holds its value at the start: for the parameters the one of the
calling convention (`start`). Other registers matter only where the source reads one before it sets it; it finds then what lies in that place.
Then for every environment and every state of the machine at the entry, if the marks are right and S does not read or write where nothing is:
S does not end `wrong`, T ends with a result if and only if S does, with the same one, and it gives back the registers `kept` as it found them.
So T does not read or write where nothing is either, nor does it run on where no instruction is (`fault` and `wrong` are results, too).

A program that runs forever has no result, but the claim speaks of it, too: `E` may be a world that writes down all calls and ends the process
at any one of them (`Env.watch` in `Env.lean` makes one of every other), and up to there T did what S did. -/
def Runs (S T : Prog) (entry : Nat) (start : List (Nat × Nat)) (kept : List Nat) : Prop :=
  ∃ place : Nat → Nat, (∀ l r, (l, r) ∈ start → place r = l) ∧
    ∀ (E : Env) (m : State E), m.tries = [] →
      let s : State E := { m with loc := fun r => m.loc (place r) }
      HeadersOk S (begin_ S s) → ¬ EndsWith S (begin_ S s) .fault →
        ¬ EndsWith S (begin_ S s) .wrong ∧
        ∀ r, EndsWith T (at_ T entry m) r ↔ ∃ r', EndsWith S (begin_ S s) r' ∧ r = r'.with_ (kept.map m.loc)

end Zepto
