import Zepto.Term
namespace Zepto

/-- Right sides are terms: `reg r` is the present value of location r, loads read the present memory (their numbers are 0). -/
inductive Op
  | set (d : Nat) (e : Term)
  /-- Location d holds anything from here on. -/
  | any (d : Nat)
  | store (size : Nat) (a v : Term)
  /-- If c is not 0, the function `sym` of the runtime is called, which does not return. -/
  | guard (c : Term) (sym : String) (args : List Term) (pos : Site)
  /-- `f = none` calls the address that is the first argument. The locations in `Prog.killed` hold nothing known after it. `seen`: locations in
  which the collector finds what the program still needs (`State.finds`). -/
  | call (f : Option String) (args : List Term) (dst : Option Nat) (pos : Site) (seen : List Nat)
deriving DecidableEq, Repr, Inhabited

inductive Exit
  /-- There is no program here. -/
  | nowhere
  | jmp (t : Nat)
  | br (c : Term) (t e : Nat)
  /-- `float`: whether the result is one; `none`: there is no result. -/
  | ret (float : Option Bool) (vs : List Term)
  | trap
  /-- `rt_try_enter(frame)`: on to block t; an error while this try is active leads to block h, with the message in `excLoc`. -/
  | enter (frame : Term) (pos : Site) (t h : Nat)
deriving DecidableEq, Repr, Inhabited

structure Block where
  ops : List Op := []
  exit : Exit := .nowhere
deriving Repr, Inhabited

/-- The functions of the maps read the map at their key. -/
def mapReads (f : Option String) (args : List Term) : List (Access Term) :=
  match f, args with
  | some "map_find", [m, k] | some "map_at", [m, k] | some "map_getOr", [m, k, _] | some "map_set", [m, k, _] => [.key m k]
  | _, _ => []

/-- What is read before an operation, or the exit, does anything. -/
def Op.reads : Op → List (Access Term)
  | .set _ e => e.reads
  | .any _ => []
  | .store _ a v => a.reads ++ v.reads
  | .guard c _ args _ => c.reads ++ args.flatMap Term.reads
  | .call f args _ _ _ => mapReads f args ++ args.flatMap Term.reads

def Exit.reads : Exit → List (Access Term)
  | .br c _ _ => c.reads
  | .ret _ vs => vs.flatMap Term.reads
  | .enter a _ _ _ => a.reads
  | _ => []

/-- The locations that an operation, or the exit, looks at. -/
def Op.uses : Op → List Nat
  | .set _ e => e.regs
  | .any _ => []
  | .store _ a v => a.regs ++ v.regs
  | .guard c _ args _ => c.regs ++ args.flatMap Term.regs
  | .call _ args _ _ _ => args.flatMap Term.regs

def Exit.uses : Exit → List Nat
  | .br c _ _ => c.regs
  | .ret _ vs => vs.flatMap Term.regs
  | .enter a _ _ _ => a.regs
  | _ => []

/-- The location that an operation sets. -/
def Op.dst? : Op → Option Nat
  | .set d _ | .any d => some d
  | .call _ _ d _ _ => d
  | _ => none

/-- With register q in place of d. -/
def Term.put (d q : Nat) : Term → Term
  | .reg r => .reg (if r = d then q else r)
  | .op1 o a => .op1 o (a.put d q)
  | .op2 o a b => .op2 o (a.put d q) (b.put d q)
  | .op3 o a b c => .op3 o (a.put d q) (b.put d q) (c.put d q)
  | .lo s o a => .lo s o (a.put d q)
  | .load e n a => .load e n (a.put d q)
  | .hdr e a => .hdr e (a.put d q)
  | .find e m k => .find e (m.put d q) (k.put d q)
  | t => t

/-- The blocks that come next, also after an error. -/
def Exit.next : Exit → List Nat
  | .jmp t => [t]
  | .br _ t e | .enter _ _ t e => [t, e]
  | _ => []

/-- The blocks that come next if no error comes in between. -/
def Exit.ahead : Exit → List Nat
  | .jmp t | .enter _ _ t _ => [t]
  | .br _ t e => [t, e]
  | _ => []

/-- `wanted`: for blocks that catch errors, locations in which the collector finds what they need. -/
structure Prog where
  blocks : Array Block
  killed : List Nat := []
  wanted : Array (List Nat) := #[]

/-- The address of the frame of a function, which only the function itself knows. -/
def frameSym : String := "$frame"

/-- Where an error finds its message. -/
def excLoc : Nat := 2000000

/-- `tries`: the active tries, the innermost first: the address of its frame, the block that catches. `clock`: how many locations
were left with something unknown so far. -/
structure State (E : Env) where
  loc : Nat → W
  world : E.World
  tries : List (W × Nat) := []
  clock : Nat := 0

inductive Result (E : Env)
  | ret (float : Option Bool) (vs : List W) (w : E.World)
  | thrown (v : W) (w : E.World)
  | trap (w : E.World)
  | stopped (w : E.World)
  /-- A load, a store or a look into a map where the environment has nothing: `Env.canRead`, `Env.canWrite`. -/
  | fault
  /-- The program came to a place where there is none, returned inside a try, left a try that was not active, or entered one that was. -/
  | wrong

def State.val {E : Env} (s : State E) (t : Term) : W := t.val E s.loc s.world

/-- All this can be read. -/
def State.fine {E : Env} (s : State E) (l : List (Access Term)) : Bool := l.all fun a => E.canRead s.world (a.map s.val)

def setLoc (f : Nat → W) (d : Nat) (v : W) : Nat → W := fun x => if x = d then v else f x

def setDst (f : Nat → W) (d : Option Nat) (v : W) : Nat → W := match d with | some d => setLoc f d v | none => f

/-- The locations after a call that left the world w: those in `ks` hold anything. -/
def State.kill {E : Env} (s : State E) (w : E.World) (ks : List Nat) : Nat → W := fun x => if x ∈ ks then E.junk s.clock w x else s.loc x

/-- What the collector finds while a function runs that is called here: the values in the locations `seen`, which the call names, and those that
the blocks need to which an error would lead. -/
def State.finds {E : Env} (P : Prog) (s : State E) (seen : List Nat) : List W :=
  (seen ++ s.tries.flatMap fun (_, h) => P.wanted[h]?.getD []).map s.loc

/-- A place in a run: the operations that are left in the block, its end, the state. -/
abbrev Conf (E : Env) := List Op × Exit × State E

/-- The beginning of block j. -/
def at_ {E : Env} (P : Prog) (j : Nat) (s : State E) : Conf E := (P.blocks[j]!.ops, P.blocks[j]!.exit, s)

/-- An error with message v: to the innermost try, or out of the function. -/
def throw_ {E : Env} (P : Prog) (v : W) (w : E.World) (s : State E) : Except (Result E) (Conf E) :=
  match s.tries with
  | [] => .error (.thrown v w)
  | (_, h) :: r => .ok (at_ P h ⟨setLoc (s.kill w P.killed) excLoc v, w, r, s.clock + P.killed.length⟩)

/-- `rt_try_leave(frame)` ends the try with this frame and those inside it. -/
def leave (a : W) : List (W × Nat) → Option (List (W × Nat))
  | [] => none
  | (b, _) :: r => if a = b then some r else leave a r

def triesAfter (f : Option String) (args : List W) (tries : List (W × Nat)) : Option (List (W × Nat)) :=
  if f = some "rt_try_leave" then match args with | [a] => leave a tries | _ => none else some tries

/-- What an operation or an exit does when everything it reads can be read: the end of the run, or the next place. -/
def act {E : Env} (P : Prog) : Conf E → Except (Result E) (Conf E)
  | (.set d e :: ops, x, s) => .ok (ops, x, { s with loc := setLoc s.loc d (s.val e) })
  | (.any d :: ops, x, s) => .ok (ops, x, { s with loc := setLoc s.loc d (E.junk s.clock s.world d), clock := s.clock + 1 })
  | (.store n a v :: ops, x, s) =>
    if E.canWrite s.world n (s.val a) then .ok (ops, x, { s with world := E.store s.world n (s.val a) (s.val v) }) else .error .fault
  | (.guard c sym args pos :: ops, x, s) => if s.val c = 0 then .ok (ops, x, s) else
    match E.call s.world (some sym) (args.map s.val) pos (s.finds P []) with
    | .thrown v w => throw_ P v w s
    | .stop w => .error (.stopped w)
    | .ret _ w => .error (.trap w)
  | (.call f args dst pos seen :: ops, x, s) => match E.call s.world f (args.map s.val) pos (s.finds P seen) with
    | .thrown v w => throw_ P v w s
    | .stop w => .error (.stopped w)
    | .ret v w => match triesAfter f (args.map s.val) s.tries with
      | some tries => .ok (ops, x, ⟨setDst (s.kill w P.killed) dst v, w, tries, s.clock + P.killed.length⟩)
      | none => .error .wrong
  | ([], .nowhere, _) => .error .wrong
  | ([], .jmp t, s) => .ok (at_ P t s)
  | ([], .br c t e, s) => .ok (at_ P (if s.val c ≠ 0 then t else e) s)
  | ([], .ret k vs, s) => .error (if s.tries.isEmpty then .ret k (vs.map s.val) s.world else .wrong)
  | ([], .trap, s) => .error (.trap s.world)
  | ([], .enter a pos t h, s) => if s.tries.any (fun (b, g) => b == s.val a || g == h) then .error .wrong else
    match E.call s.world (some "rt_try_enter") [s.val a] pos [] with
    | .ret _ w => .ok (at_ P t ⟨s.kill w P.killed, w, (s.val a, h) :: s.tries, s.clock + P.killed.length⟩)
    | .thrown v w => .error (.thrown v w)
    | .stop w => .error (.stopped w)

/-- What the next step reads. -/
def nextReads : List Op → Exit → List (Access Term)
  | op :: _, _ => op.reads
  | [], x => x.reads

/-- One step of a program: the end of the run, or the next place. -/
def step {E : Env} (P : Prog) (c : Conf E) : Except (Result E) (Conf E) :=
  if c.2.2.fine (nextReads c.1 c.2.1) then act P c else .error .fault

/-- What the program does from c on; `none`: it does not end within n steps. -/
def run {E : Env} (P : Prog) : Nat → Conf E → Option (Result E)
  | 0, _ => none
  | n + 1, c => match step P c with
    | .error r => some r
    | .ok c' => run P n c'

end Zepto
