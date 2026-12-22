import Zepto.Simp
import Zepto.Core
import Std.Data.HashMap
import Std.Data.HashSet
namespace Zepto
open Std (HashMap HashSet)

/-- What is known at a pair of places: the value of every location of the source (`reg r` itself if it is not in the map) and of the
target (nothing if it is not in the map), how often the memory changed (`ew`), the last change by a call (`eh`), how many calls gave
a result, conditions passed on the way: `(u, b)` says that u ≠ 0 is b; and the active tries, the innermost first: where the frame of
each is (`.sym frameSym` and this offset) and the block of the target that catches (the source has its block where that cut stands). -/
structure Sym where
  s : HashMap Nat Term := {}
  t : HashMap Nat Term := {}
  ew : Nat := 0
  eh : Nat := 0
  nr : Nat := 0
  facts : List (Term × Bool) := []
  tries : List (Int × Nat) := []

def Sym.getS (y : Sym) (r : Nat) : Option Term := some (y.s.getD r (.reg r))
def Sym.getT (y : Sym) (r : Nat) : Option Term := y.t[r]?
def Sym.ofS (y : Sym) (t : Term) : Option Term := subst y.getS y.ew y.eh t
def Sym.ofT (y : Sym) (t : Term) : Option Term := subst y.getT y.ew y.eh t

def Sym.ways (y : Sym) (a b : Term) : Mask := y.facts.foldl (fun r f => match f with
  | (.op2 (.frel m) a' b', k) => if a' = a ∧ b' = b then r &&& (if k then m else ~~~m) else r
  | _ => r) 15

/-- How a and b can compare, after all that is known: a mask as in `Op2.frel`. -/
def Sym.rel (y : Sym) (a b : Term) : Mask := if a = b then y.ways a b &&& 10 else if after a b then swapMask (y.ways b a) else y.ways a b

/-- d is known to be neither 0 nor -1. -/
def small (d : Term) : Term := mkOp2 (.cmp .ult) (.cst 1) (mkOp2 .add d (.cst 1))

def Sym.knows (y : Sym) (u : Term) (b : Bool) : Bool :=
  match u with
  | .cst v => (v != 0) == b
  | .op2 (.frel m) p q => y.rel p q &&& (if b then ~~~m else m) == 0
  | .op3 .divBad h l d => y.facts.contains (u, b) || (!b && h == mkOp2 .sar l (.cst 63) && y.facts.contains (small d, true))
  | _ => y.facts.contains (u, b)

/-- n is the smallest int, as the code asks: n - 1 overflows. -/
def isMin (n : Term) : Term := mkOp2 .ovfSub n (.cst 1)

/-- `Env.round` under the conditions passed. -/
def Sym.round (y : Sym) (r : FRel) (o : Op2) (a : Term) : Option Term :=
  let n := .op1 .cvtt a
  let w := .op1 .itof n
  let sign := mkOp2 .shl (mkOp2 .shr a (.cst 63)) (.cst 63)
  if y.knows (isMin n) true then some a else if !y.knows (isMin n) false then none
  else if y.rel w a &&& r.bit = 0 then some (mkOp2 .or sign w)
  else if y.rel w a &&& ~~~r.bit = 0 then some (mkOp2 .or sign (mkOp2 o w (.cst oneF))) else none

/-- What t is under the conditions passed: x86-64 has no instruction for these operations, its code computes each on several ways. -/
def Sym.reduce (y : Sym) (t : Term) : Term :=
  match t with
  | .op2 .sdiv a d => if y.knows (small d) false then mkOp2 .mul a d else t
  | .op2 .fmin a b =>
    let m := y.rel a b
    if m &&& 10 = 0 then mk3 .sel (mkRel 1 a b) a b else if m &&& 13 = 0 then mkOp2 .or a b else if m &&& 7 = 0 then mkOp2 .fadd a b else t
  | .op2 .fmax a b =>
    let m := y.rel a b
    if m &&& 10 = 0 then mk3 .sel (mkRel 4 a b) a b else if m &&& 13 = 0 then mkOp2 .and a b else if m &&& 7 = 0 then mkOp2 .fadd a b else t
  | .op1 .ftoi a =>
    let n := .op1 .cvtt a
    let m := y.rel a (.cst 0)
    if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t
    else if m &&& 7 = 0 then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t
  | .op1 .ffloor a => (y.round .gt .fsub a).getD t
  | .op1 .fceil a => (y.round .lt .fadd a).getD t
  | t => t

/-- `find m k ≠ 0` is known to be b. -/
def Sym.found (y : Sym) (m k : Term) (b : Bool) : Bool := y.knows (.op2 (.cmp .eq) (.find y.ew m k) (.cst 0)) (!b)

inductive SMove
  | no                                                   -- the operation is an event: the target must do it too
  | go (y : Sym)                                         -- it changes only what is known of the source
  | fails (sym : String) (args : List Term) (pos : Pos)  -- a guard whose condition is known to hold

def sMove (y : Sym) : Op → SMove
  | .set d e => match y.ofS e with
    | some v => .go { y with s := y.s.insert d v }
    | none => .no
  | .guard c sym args pos => match (y.ofS c).map normCond with
    | some (u, b) => if y.knows u (!b) then .go y else if y.knows u b && noret sym then .fails sym args pos else .no
    | none => .no
  | .call f args (some r) _ => match f, args.mapM y.ofS with
    | some "map_getOr", some [m, k, d] =>
      if y.found m k true then .go { y with s := y.s.insert r (.load y.ew 8 (.find y.ew m k)) }
      else if y.found m k false then .go { y with s := y.s.insert r d } else .no
    | some "map_at", some [m, k] => if y.found m k true then .go { y with s := y.s.insert r (.load y.ew 8 (.find y.ew m k)) } else .no
    | _, _ => .no
  | _ => .no

def eraseAll (m : HashMap Nat Term) : List Nat → HashMap Nat Term
  | [] => m
  | k :: ks => eraseAll (m.erase k) ks

def putDst (m : HashMap Nat Term) (dst : Option Nat) (v : Term) : HashMap Nat Term :=
  match dst with | some d => m.insert d v | none => m

/-- An error at an event in y: the block that catches, with what is known there. -/
def Sym.thrown (killed : List Nat) (y : Sym) : List (Nat × Sym) :=
  match y.tries with
  | [] => []
  | (_, h) :: r => [(h, { y with
      s := y.s.insert excLoc (.res y.nr), t := (eraseAll y.t killed).insert excLoc (.res y.nr), ew := y.ew + 1, eh := y.ew + 1, nr := y.nr + 1
      facts := (.op2 (.cmp .eq) (.res y.nr) (.cst 0), false) :: y.facts, tries := r })]

def Op.throws : Op → Bool
  | .store .. => false
  | _ => true

def sameOffset (a b : Int) : Bool := BitVec.ofInt 64 a == BitVec.ofInt 64 b

/-- The tries that are still active after a call that returned. -/
def Sym.leave (y : Sym) (f : Option String) (args : Option (List Term)) : Option (List (Int × Nat)) :=
  if f = some "rt_try_leave" then match args with
    | some [.sym s a] => if s = frameSym then go a y.tries else none
    | _ => none
  else some y.tries
where go (a : Int) : List (Int × Nat) → Option (List (Int × Nat))
  | [] => none
  | (b, _) :: r => if sameOffset a b then some r else go a r

/-- A call that does not come back. -/
def Sym.stops (y : Sym) (f : Option String) (args : Option (List Term)) : Bool :=
  match f, args with
  | some "map_at", some [m, k] => y.found m k false
  | some g, _ => noret g
  | none, _ => false

/-- Both programs do the same thing to the world. `ok none`: it does not return. -/
def sameEvent (killed : List Nat) (y : Sym) (s t : Op) : Except String (Option Sym) :=
  match s, t with
  | .store n a v, .store n' a' v' =>
    if n = n' ∧ (y.ofS a).isSome ∧ y.ofS a = y.ofT a' ∧ (y.ofS v).isSome ∧ y.ofS v = y.ofT v' then .ok (some { y with ew := y.ew + 1 })
    else .error s!"store differs: {repr (y.ofS a)} := {repr (y.ofS v)} / {repr (y.ofT a')} := {repr (y.ofT v')}"
  | .call (some "map_set") [m, k, v] none _, .store n' a' v' => match y.ofS m, y.ofS k, y.ofS v with
    | some m, some k, some v =>
      if n' = 8 ∧ y.found m k true ∧ y.ofT a' = some (.find y.ew m k) ∧ y.ofT v' = some v then .ok (some { y with ew := y.ew + 1 })
      else .error "map_set against a store: not the slot that was found"
    | _, _, _ => .error "map_set: unknown value"
  | .guard c sym args pos, .guard c' sym' args' pos' => match y.ofS c, y.ofT c' with
    | some v, some v' =>
      let (u, b) := normCond v
      if normCond v' = (u, b) ∧ sym = sym' ∧ pos = pos' ∧ (args.mapM y.ofS).isSome ∧ args.mapM y.ofS = args'.mapM y.ofT then
        .ok (some { y with facts := (u, !b) :: y.facts })
      else .error s!"check differs: {sym} {repr v} {repr pos} / {sym'} {repr v'} {repr pos'}"
    | _, _ => .error "check: unknown value"
  | .call f args dst pos, .call f' args' dst' pos' =>
    if f = f' ∧ pos = pos' ∧ (args.mapM y.ofS).isSome ∧ args.mapM y.ofS = args'.mapM y.ofT then
      if y.stops f (args.mapM y.ofS) then .ok none else match y.leave f (args.mapM y.ofS) with
        | none => .error "rt_try_leave: not a try that is active"
        | some tries => .ok (some { y with
          s := putDst y.s dst (.res y.nr), t := putDst (eraseAll y.t killed) dst' (.res y.nr)
          ew := y.ew + 1, eh := y.ew + 1, nr := y.nr + 1, tries })
    else .error s!"call differs: {repr f} {repr (args.mapM y.ofS)} {repr pos} / {repr f'} {repr (args'.mapM y.ofT)} {repr pos'}"
  | s, t => .error s!"not the same: {repr s} / {repr t}"

/-- What is known of an operation of the target: `some false`: a guard that cannot fail, as the same was checked before; `some true`:
one that fails. -/
def tGuard (y : Sym) : Op → Option Bool
  | .guard c sym _ _ => match (y.ofT c).map normCond with
    | some (u, b) => if y.knows u (!b) then some false else if y.knows u b && noret sym then some true else none
    | none => none
  | _ => none

/-- A guard that fails is a call of its function. -/
def Op.failing : Op → Op
  | .guard _ sym args pos => .call (some sym) args none pos
  | op => op

/-- Where the source stands: before the operations `ops` and the exit `x`, which are those of block i from p on; `moved`: it made a step since
the last cut point (it must: a target that only turns in a circle is not the same as anything). -/
structure Src where
  moved : Bool
  i : Nat
  p : Nat
  ops : List Op
  x : Exit

def Src.at_ (S : Prog) (i : Nat) : Src := ⟨true, i, 0, S.blocks[i]!.ops, S.blocks[i]!.exit⟩

/-- One step of the source that the target need not make; `none`: it stands before an event or at an end that both must reach. -/
def alone (S : Prog) (y : Sym) (c : Src) : Option (Sym × Src) :=
  match c.ops with
  | op :: r => match sMove y op with
    | .no => none
    | .go y' => some (y', ⟨true, c.i, c.p + 1, r, c.x⟩)
    -- it is nowhere in the program then: `moved` is false, so that this cannot count as an arrival
    | .fails sym args pos => some (y, ⟨false, c.i, c.p, [.call (some sym) args none pos], .trap⟩)
  | [] => match c.x with
    | .jmp t => some (y, .at_ S t)
    | .br e t f => match (y.ofS e).map normCond with
      | some (u, b) => if y.knows u b then some (y, .at_ S t) else if y.knows u (!b) then some (y, .at_ S f) else none
      | none => none
    | _ => none

abbrev Ends := Except String (List (Nat × Sym))

def both (a b : Ends) : Ends := match a, b with
  | .ok l, .ok l' => .ok (l ++ l')
  | .error m, _ => .error m
  | _, .error m => .error m

/-- `walk` gives the cut points at which both programs arrive, with what is known there, or an error. Where `stay` holds the source waits
when the target branches on something new: a cut stands for this place, behind an instruction for which the target takes several ways. -/
def walk (S T : Prog) (cut : Nat → Option (Nat × Nat)) (stay : Nat × Nat → Bool) : Nat → Sym → Src → List Op → Exit → Ends
  | 0, _, _, _, _ => .error "too long"
  | n + 1, y, c, .set d e :: r, tx => walk S T cut stay n { y with t := match y.ofT e with | some v => y.t.insert d v | none => y.t.erase d } c r tx
  | n + 1, y, c, op :: r, tx => match tGuard y op with
    | some false => walk S T cut stay n y c r tx
    | some true => walk S T cut stay n y c [op.failing] .trap
    | none => match alone S y c with
      | some (y', c') => walk S T cut stay n y' c' (op :: r) tx
      | none => match c.ops with
        | [] => .error s!"block {c.i} of the source ends, the target goes on with {repr op}"
        | sop :: sr => match sameEvent T.killed y sop op with
          | .error e => .error e
          | .ok none => .ok (y.thrown T.killed)
          | .ok (some y') => both (.ok (if op.throws then y.thrown T.killed else [])) (walk S T cut stay n y' ⟨true, c.i, c.p + 1, sr, c.x⟩ r tx)
  | n + 1, y, c, [], .jmp j => match cut j with
    | none => walk S T cut stay n y c T.blocks[j]!.ops T.blocks[j]!.exit
    | some q => if c.moved ∧ q = (c.i, c.p) then .ok [(j, y)] else match alone S y c with
      | some (y', c') => walk S T cut stay n y' c' [] (.jmp j)
      | none => .error s!"the target goes to its block {j}, the source stands at {c.i}:{c.p}"
  | n + 1, y, c, [], .br e t f => match (y.ofT e).map normCond with
    | none => .error s!"branch on an unknown value {repr e}"
    | some (u, b) =>
      -- only the target branches: on both ways the source is where it was
      let split (_ : Unit) := both (walk S T cut stay n { y with facts := (u, b) :: y.facts } c [] (.jmp t))
                                   (walk S T cut stay n { y with facts := (u, !b) :: y.facts } c [] (.jmp f))
      if y.knows u b then walk S T cut stay n y c [] (.jmp t)
      else if y.knows u (!b) then walk S T cut stay n y c [] (.jmp f)
      else if c.moved && stay (c.i, c.p) then split ()
      else match alone S y c with
      | some (y', c') => walk S T cut stay n y' c' [] (.br e t f)
      | none => match c.ops, c.x with
        | [], .br e' t' f' => match (y.ofS e').map normCond with
          | none => .error "branch of the source on an unknown value"
          | some (u', b') =>
            if u = u' then both (walk S T cut stay n y (.at_ S (if b = b' then t' else f')) [] (.jmp t))
                                (walk S T cut stay n y (.at_ S (if b = b' then f' else t')) [] (.jmp f))
            else split ()
        | _, _ => split ()
  | n + 1, y, c, [], x => match alone S y c with
    | some (y', c') => walk S T cut stay n y' c' [] x
    | none => match c.ops, c.x, x with
      | [], .ret vs', .ret vs =>
        if !y.tries.isEmpty then .error "a return inside a try"
        else if (vs.mapM y.ofT).isSome ∧ vs'.mapM y.ofS = vs.mapM y.ofT then .ok []
        else .error s!"result differs: {repr (vs'.mapM y.ofS)} / {repr (vs.mapM y.ofT)}"
      | [], .trap, .trap => .ok []
      | [], .enter a' pos' t' h', .enter a pos t h => match y.ofT a with
        | some (.sym s o) =>
          if s = frameSym ∧ y.ofS a' = some (.sym s o) ∧ pos' = pos ∧ cut h = some (h', 0) ∧ y.tries.all (fun (b, _) => !sameOffset o b) then
            walk S T cut stay n { y with t := eraseAll y.t T.killed, ew := y.ew + 1, eh := y.ew + 1, tries := (o, h) :: y.tries } (.at_ S t') [] (.jmp t)
          else .error s!"rt_try_enter differs: {repr (y.ofS a')} / {repr (y.ofT a)}"
        | _ => .error "rt_try_enter: not a frame of the function"
      | _, sx, x => .error s!"the target ends with {repr x}, the source stands at {c.i}:{c.p} before {repr sx}"

/-- What holds whenever the target enters a block: where the source stands, and values of locations in both programs as terms over the
registers of the source and the present memory, the active tries, and that the message of an error is not null (a block that catches). -/
structure Cut where
  at_ : Nat × Nat
  facts : List (Nat × Term) := []
  rel : List (Nat × Term) := []
  tries : List (Int × Nat) := []
  catches : Bool := false

abbrev Cuts := Array (Option Cut)

def Cuts.pos (cs : Cuts) (j : Nat) : Option (Nat × Nat) := match cs[j]? with
  | some (some c) => some c.at_
  | _ => none

def Cut.start (c : Cut) : Sym :=
  let s : HashMap Nat Term := c.facts.foldl (fun m (r, t) => match subst (fun r => some (.reg r)) 0 0 t with | some t => m.insert r t | none => m) {}
  let y : Sym := { s, tries := c.tries, facts := if c.catches then [(.op2 (.cmp .eq) (.reg excLoc) (.cst 0), false)] else [] }
  { y with t := c.rel.foldl (fun m (l, t) => match y.ofS t with | some v => m.insert l v | none => m) {} }

/-- What a cut point claims holds in the state that `walk` ends in. -/
def Cut.holds (c : Cut) (y : Sym) : Bool :=
  c.tries == y.tries && (!c.catches || (y.getS excLoc).any fun m => y.knows (.op2 (.cmp .eq) m (.cst 0)) false) &&
  c.facts.all (fun (r, t) => y.ofS t == y.getS r) &&
  c.rel.all (fun (l, t) => (y.ofS t).isSome && (y.ofS t == y.getT l || (y.ofS t).map y.reduce == y.getT l))

/-- The cuts inside of blocks. -/
def Cuts.stay (cs : Cuts) : Nat × Nat → Bool :=
  let ps : HashSet (Nat × Nat) := cs.foldl (fun s c => match c with | some c => if c.at_.2 = 0 then s else s.insert c.at_ | none => s) {}
  ps.contains

def fuel : Nat := 1000000

/-- The source at a cut point. -/
def Cut.src (S : Prog) (c : Cut) : Src := ⟨false, c.at_.1, c.at_.2, S.blocks[c.at_.1]!.ops.drop c.at_.2, S.blocks[c.at_.1]!.exit⟩

def checkCut (S T : Prog) (cs : Cuts) (stay : Nat × Nat → Bool) (j : Nat) (c : Cut) : Except String Unit := do
  let es ← walk S T cs.pos stay fuel c.start (c.src S) T.blocks[j]!.ops T.blocks[j]!.exit
  if es.all (fun (j', y) => match cs[j']? with | some (some c') => c'.holds y | _ => false) then pure () else
    let wrong := es.filterMap fun (j', y) => match cs[j']? with
      | some (some c') => if c'.holds y then none else
        let f := c'.facts.filter fun (r, t) => y.ofS t != y.getS r
        let l := c'.rel.filter fun (l, t) => (y.ofS t).isNone || y.ofS t != y.getT l && (y.ofS t).map y.reduce != y.getT l
        some s!"at block {j'} (source {c'.at_}): tries {repr y.tries} {repr c'.tries}, facts {repr (f.map fun (r, t) => (r, t, y.getS r))}, locations {repr (l.map fun (l, t) => (l, t, y.getT l, y.ofS t))}"
      | _ => some s!"block {j'} is no cut"
    throw s!"block {j}: does not hold {wrong}"

end Zepto
/-! The checker: it walks through a source and a target program side by side, from one cut point to the next, on terms instead of
values. A cut point is a block of the target together with the place in the source that it stands for. -/
