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
  /-- `rt_try_enter(frame)`: on to block t; an error while this try is active leads to block h, with the message in `excLoc`. -/
  | enter (frame : Term) (pos : Pos) (t h : Nat)
deriving Repr, Inhabited

structure Block where
  ops : List Op := []
  exit : Exit := .trap
deriving Repr, Inhabited

structure Prog where
  blocks : Array Block
  killed : List Nat := []

/-- The address of the frame of a function, which only the function itself knows. -/
def frameSym : String := "$frame"

/-- Where an error finds its message. -/
def excLoc : Nat := 2000000

/-- `tries`: the active tries, the innermost first: the address of its frame, the block that catches. -/
structure State (E : Env) where
  loc : Nat → W
  world : E.World
  tries : List (W × Nat) := []

inductive Result (E : Env)
  | ret (vs : List W) (w : E.World)
  | thrown (v : W) (w : E.World)
  | trap (w : E.World)

/-- The value of a right side in a state: `Term.eval` with the present memory in all places. -/
def State.rho {E : Env} (s : State E) : Rho E := ⟨s.loc, [], [s.world]⟩

def State.val {E : Env} (s : State E) (t : Term) : Option W := t.eval s.rho

def vals {E : Env} (s : State E) (ts : List Term) : Option (List W) := ts.mapM s.val

def setLoc (f : Nat → W) (d : Nat) (v : W) : Nat → W := fun x => if x = d then v else f x

def killLocs {E : Env} (w : E.World) (ks : List Nat) (f : Nat → W) : Nat → W := fun x => if x ∈ ks then E.junk w x else f x

/-- What comes after one operation: the end, the next operation, or the block that catches an error. -/
inductive Next (E : Env)
  | done (r : Result E)
  | go (s : State E)
  | catch_ (h : Nat) (s : State E)

/-- An error with message v: to the innermost try, or out of the function. -/
def throw_ {E : Env} (P : Prog) (v : W) (w : E.World) (s : State E) : Next E :=
  match s.tries with
  | [] => .done (.thrown v w)
  | (_, h) :: r => .catch_ h ⟨setLoc (killLocs w P.killed s.loc) excLoc v, w, r⟩

/-- `rt_try_leave(frame)` ends the try with this frame and those inside it. -/
def leave (a : W) : List (W × Nat) → Option (List (W × Nat))
  | [] => none
  | (b, _) :: r => if a = b then some r else leave a r

def triesAfter (f : Option String) (args : List W) (tries : List (W × Nat)) : Option (List (W × Nat)) :=
  if f = some "rt_try_leave" then match args with | [a] => leave a tries | _ => none else some tries

/-- One operation. `none`: the program is not well formed. -/
def stepOp {E : Env} (P : Prog) (op : Op) (s : State E) : Option (Next E) :=
  match op with
  | .set d e => do some (.go { s with loc := setLoc s.loc d (← s.val e) })
  | .store size a v => do some (.go { s with world := E.store s.world size (← s.val a) (← s.val v) })
  | .guard c sym args pos => do
    let v ← s.val c
    let vs ← vals s args
    if v = 0 then some (.go s) else
      match E.call s.world (some sym) vs pos with
      | .thrown v w => some (throw_ P v w s)
      | .ret _ w => some (.done (.trap w))
  | .call f args dst pos => do
    let vs ← vals s args
    match E.call s.world f vs pos with
    | .thrown v w => some (throw_ P v w s)
    | .ret v w =>
      let l := killLocs w P.killed s.loc
      some (.go ⟨match dst with | some d => setLoc l d v | none => l, w, ← triesAfter f vs s.tries⟩)

/-- What the program does from `ops` and `exit` on, within n steps. A function must leave its tries before it returns. -/
def run {E : Env} (P : Prog) : Nat → List Op → Exit → State E → Option (Result E)
  | 0, _, _, _ => none
  | n + 1, op :: ops, x, s => match stepOp P op s with
    | none => none
    | some (.done r) => some r
    | some (.go s') => run P n ops x s'
    | some (.catch_ h s') => let b := P.blocks[h]!; run P n b.ops b.exit s'
  | n + 1, [], x, s => match x with
    | .jmp t => let b := P.blocks[t]!; run P n b.ops b.exit s
    | .br c t e => match s.val c with
      | none => none
      | some v => let b := P.blocks[if v ≠ 0 then t else e]!; run P n b.ops b.exit s
    | .ret vs => match vals s vs with
      | none => none
      | some l => if s.tries.isEmpty then some (.ret l s.world) else none
    | .trap => some (.trap s.world)
    | .enter a pos t h => match s.val a with
      | none => none
      | some a => match E.call s.world (some "rt_try_enter") [a] pos with
        | .ret _ w => let b := P.blocks[t]!; run P n b.ops b.exit ⟨killLocs w P.killed s.loc, w, (a, h) :: s.tries⟩
        | .thrown v w => some (.thrown v w)

end Zepto
