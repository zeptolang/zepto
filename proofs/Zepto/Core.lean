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
deriving DecidableEq, Repr, Inhabited

inductive Exit
  | jmp (t : Nat)
  | br (c : Term) (t e : Nat)
  | ret (vs : List Term)
  | trap
  /-- `rt_try_enter(frame)`: on to block t; an error while this try is active leads to block h, with the message in `excLoc`. -/
  | enter (frame : Term) (pos : Pos) (t h : Nat)
deriving DecidableEq, Repr, Inhabited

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
  | stopped (w : E.World)
  /-- A function returned inside a try, or left a try that was not active. -/
  | wrong

def State.val {E : Env} (s : State E) (t : Term) : W := t.val E s.loc s.world

def setLoc (f : Nat → W) (d : Nat) (v : W) : Nat → W := fun x => if x = d then v else f x

def setDst (f : Nat → W) (d : Option Nat) (v : W) : Nat → W := match d with | some d => setLoc f d v | none => f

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

def stepOp {E : Env} (P : Prog) (op : Op) (s : State E) : Next E :=
  match op with
  | .set d e => .go { s with loc := setLoc s.loc d (s.val e) }
  | .store size a v => .go { s with world := E.store s.world size (s.val a) (s.val v) }
  | .guard c sym args pos => if s.val c = 0 then .go s else
    match E.call s.world (some sym) (args.map s.val) pos with
    | .thrown v w => throw_ P v w s
    | .stop w => .done (.stopped w)
    | .ret _ w => .done (.trap w)
  | .call f args dst pos => match E.call s.world f (args.map s.val) pos with
    | .thrown v w => throw_ P v w s
    | .stop w => .done (.stopped w)
    | .ret v w => match triesAfter f (args.map s.val) s.tries with
      | some tries => .go ⟨setDst (killLocs w P.killed s.loc) dst v, w, tries⟩
      | none => .done .wrong

/-- What the program does from `ops` and `exit` on; `none`: it does not end within n steps. -/
def run {E : Env} (P : Prog) : Nat → List Op → Exit → State E → Option (Result E)
  | 0, _, _, _ => none
  | n + 1, op :: ops, x, s => match stepOp P op s with
    | .done r => some r
    | .go s' => run P n ops x s'
    | .catch_ h s' => run P n P.blocks[h]!.ops P.blocks[h]!.exit s'
  | n + 1, [], x, s => match x with
    | .jmp t => run P n P.blocks[t]!.ops P.blocks[t]!.exit s
    | .br c t e => if s.val c ≠ 0 then run P n P.blocks[t]!.ops P.blocks[t]!.exit s else run P n P.blocks[e]!.ops P.blocks[e]!.exit s
    | .ret vs => some (if s.tries.isEmpty then .ret (vs.map s.val) s.world else .wrong)
    | .trap => some (.trap s.world)
    | .enter a pos t h => match E.call s.world (some "rt_try_enter") [s.val a] pos with
      | .ret _ w => run P n P.blocks[t]!.ops P.blocks[t]!.exit ⟨killLocs w P.killed s.loc, w, (s.val a, h) :: s.tries⟩
      | .thrown v w => some (.thrown v w)
      | .stop w => some (.stopped w)

end Zepto
