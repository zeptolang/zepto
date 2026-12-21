import Zepto.Term
namespace Zepto

/-- Right sides are terms: `reg r` is the present value of location r, loads read the present memory (their numbers are 0). -/
inductive Op
  | set (d : Nat) (e : Term)
  | store (size : Nat) (a v : Term)
  /-- If c is not 0, the function `sym` of the runtime is called, which does not return. -/
  | guard (c : Term) (sym : String) (args : List Term) (pos : Pos)
  /-- `f = none` calls the address that is the first argument. The locations in `Prog.killed` hold nothing known after it. -/
  | call (f : Option String) (args : List Term) (dst : Option Nat) (pos : Pos)
deriving Repr, Inhabited

inductive Exit
  | jmp (t : Nat)
  | br (c : Term) (t e : Nat)
  | ret (vs : List Term)
  | trap
deriving Repr, Inhabited

structure Block where
  ops : List Op := []
  exit : Exit := .trap
deriving Repr, Inhabited

structure Prog where
  blocks : Array Block
  killed : List Nat := []

structure State (E : Env) where
  loc : Nat → W
  world : E.World

inductive Result (E : Env)
  | ret (vs : List W) (w : E.World)
  | thrown (w : E.World)
  | trap (w : E.World)

/-- The value of a right side in a state: `Term.eval` with the present memory in all places. -/
def State.rho {E : Env} (s : State E) : Rho E := ⟨s.loc, [], [s.world]⟩

def State.val {E : Env} (s : State E) (t : Term) : Option W := t.eval s.rho

def vals {E : Env} (s : State E) (ts : List Term) : Option (List W) := ts.mapM s.val

def setLoc (f : Nat → W) (d : Nat) (v : W) : Nat → W := fun x => if x = d then v else f x

def killLocs {E : Env} (w : E.World) (ks : List Nat) (f : Nat → W) : Nat → W := fun x => if x ∈ ks then E.junk w x else f x

/-- One operation: the program ends (`inl`) or goes on. `none`: the program is not well formed. -/
def stepOp {E : Env} (P : Prog) (op : Op) (s : State E) : Option (Result E ⊕ State E) :=
  match op with
  | .set d e => do some (.inr { s with loc := setLoc s.loc d (← s.val e) })
  | .store size a v => do some (.inr { s with world := E.store s.world size (← s.val a) (← s.val v) })
  | .guard c sym args pos => do
    if (← s.val c) = 0 then some (.inr s) else
      match E.call s.world (some sym) (← vals s args) pos with
      | .thrown w => some (.inl (.thrown w))
      | .ret _ w => some (.inl (.trap w))
  | .call f args dst pos => do
    match E.call s.world f (← vals s args) pos with
    | .thrown w => some (.inl (.thrown w))
    | .ret v w =>
      let l := killLocs w P.killed s.loc
      some (.inr ⟨match dst with | some d => setLoc l d v | none => l, w⟩)

/-- What the program does from `ops` and `exit` on, within n steps. -/
def run {E : Env} (P : Prog) : Nat → List Op → Exit → State E → Option (Result E)
  | 0, _, _, _ => none
  | n + 1, op :: ops, x, s => match stepOp P op s with
    | none => none
    | some (.inl r) => some r
    | some (.inr s') => run P n ops x s'
  | n + 1, [], x, s => match x with
    | .jmp t => let b := P.blocks[t]!; run P n b.ops b.exit s
    | .br c t e => match s.val c with
      | none => none
      | some v => let b := P.blocks[if v ≠ 0 then t else e]!; run P n b.ops b.exit s
    | .ret vs => match vals s vs with
      | none => none
      | some l => some (.ret l s.world)
    | .trap => some (.trap s.world)

end Zepto
/-! The common language: the IR and the machine code are both read as programs of this form. -/
