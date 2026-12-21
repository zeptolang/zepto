import Zepto.Simp
import Zepto.Core
import Std.Data.HashMap
namespace Zepto
open Std (HashMap)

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
def Sym.knows (y : Sym) (u : Term) (b : Bool) : Bool :=
  match u with
  | .cst v => (v != 0) == b
  | _ => y.facts.contains (u, b)

/-- `find m k ≠ 0` is known to be b. -/
def Sym.found (y : Sym) (m k : Term) (b : Bool) : Bool := y.knows (.op2 (.cmp .eq) (.find y.ew m k) (.cst 0)) (!b)

inductive SMove
  | no                                    -- the operation is an event: the target must do it too
  | go (y : Sym)                          -- it changes only what is known of the source
  | fails (sym : String) (args : List Term) (pos : Pos)  -- a guard whose condition is known to hold

def sMove (y : Sym) : Op → SMove
  | .set d e => match y.ofS e with
    | some v => .go { y with s := y.s.insert d v }
    | none => .no
  | .guard c sym args pos => match y.ofS c with
    | some v =>
      let (u, b) := normCond v
      if y.knows u (!b) then .go y else if y.knows u b && noret sym then .fails sym args pos else .no
    | none => .no
  | .call (some "map_getOr") [m, k, d] (some r) _ => match y.ofS m, y.ofS k, y.ofS d with
    | some m, some k, some d =>
      if y.found m k true then .go { y with s := y.s.insert r (.load y.ew 8 (.find y.ew m k)) }
      else if y.found m k false then .go { y with s := y.s.insert r d } else .no
    | _, _, _ => .no
  | .call (some "map_at") [m, k] (some r) _ => match y.ofS m, y.ofS k with
    | some m, some k => if y.found m k true then .go { y with s := y.s.insert r (.load y.ew 8 (.find y.ew m k)) } else .no
    | _, _ => .no
  | _ => .no

def eraseAll (m : HashMap Nat Term) : List Nat → HashMap Nat Term
  | [] => m
  | k :: ks => eraseAll (m.erase k) ks

def setDst (m : HashMap Nat Term) (dst : Option Nat) (v : Term) : HashMap Nat Term :=
  match dst with | some d => m.insert d v | none => m

/-- An error at an event in y: the block that catches, with what is known there. -/
def Sym.thrown (killed : List Nat) (y : Sym) : List (Nat × Sym) :=
  match y.tries with
  | [] => []
  | (_, h) :: r => [(h, { y with
      s := y.s.insert excLoc (.res y.nr), t := (eraseAll y.t killed).insert excLoc (.res y.nr), ew := y.ew + 1, eh := y.ew + 1, nr := y.nr + 1
      facts := (.op2 (.cmp .eq) (.res y.nr) (.cst 0), false) :: y.facts, tries := r })]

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
      let stops := match f, args.mapM y.ofS with
        | some "map_at", some [m, k] => y.found m k false
        | some g, _ => noret g
        | none, _ => false
      if stops then .ok none else match y.leave f (args.mapM y.ofS) with
        | none => .error "rt_try_leave: not a try that is active"
        | some tries => .ok (some { y with
          s := setDst y.s dst (.res y.nr), t := setDst (eraseAll y.t killed) dst' (.res y.nr)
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

/-- `walk` gives the cut points at which both programs arrive, with what is known there, or an error. The source stands at
operation p of block i with `sops` and `sx` before it; `moved`: it made a step since the last cut point (it must: a target that only turns
in a circle is not the same as anything). -/
def walk (S T : Prog) (cut : Nat → Option (Nat × Nat)) : Nat → Bool → Sym → (i p : Nat) → List Op → Exit → List Op → Exit →
    Except String (List (Nat × Sym))
  | 0, _, _, _, _, _, _, _, _ => .error "too long"
  | n + 1, moved, y, i, p, sops, sx, tops, tx =>
    -- the source alone goes one step; `none`: it stands before an event or at an end that both must reach
    let alone : Unit → Option (Except String (List (Nat × Sym))) := fun _ =>
      match sops with
      | op :: r => match sMove y op with
        | .no => none
        | .go y' => some (walk S T cut n true y' i (p + 1) r sx tops tx)
        -- it is nowhere in the program then: `moved` is false, so that this cannot count as an arrival
        | .fails sym args pos => some (walk S T cut n false y i p [.call (some sym) args none pos] .trap tops tx)
      | [] => match sx with
        | .jmp i' => some (walk S T cut n true y i' 0 S.blocks[i']!.ops S.blocks[i']!.exit tops tx)
        | .br c t e => match (y.ofS c).map normCond with
          | some (u, b) =>
            if y.knows u b then some (walk S T cut n true y t 0 S.blocks[t]!.ops S.blocks[t]!.exit tops tx)
            else if y.knows u (!b) then some (walk S T cut n true y e 0 S.blocks[e]!.ops S.blocks[e]!.exit tops tx)
            else none
          | none => none
        | _ => none
    match tops with
    | .set d e :: r =>
      walk S T cut n moved { y with t := match y.ofT e with | some v => y.t.insert d v | none => y.t.erase d } i p sops sx r tx
    | op :: r => match tGuard y op with
      | some false => walk S T cut n moved y i p sops sx r tx
      | some true => walk S T cut n moved y i p sops sx [op.failing] .trap
      | none => match alone () with
      | some x => x
      | none => match sops with
        | [] => .error s!"block {i} of the source ends, the target goes on with {repr op}"
        | sop :: sr => match sameEvent T.killed y sop op with
          | .error e => .error e
          | .ok none => .ok (y.thrown T.killed)
          | .ok (some y') => match walk S T cut n true y' i (p + 1) sr sx r tx with
            | .error m => .error m
            | .ok l => .ok (l ++ match sop with | .store .. => [] | _ => y.thrown T.killed)
    | [] => match tx with
      | .jmp j => match cut j with
        | some c =>
          if moved && c = (i, p) then .ok [(j, y)] else match alone () with
            | some x => x
            | none => .error s!"the target goes to its block {j}, the source stands at {i}:{p}"
        | none => walk S T cut n moved y i p sops sx T.blocks[j]!.ops T.blocks[j]!.exit
      | .br c t e => match (y.ofT c).map normCond with
        | none => .error s!"branch on an unknown value {repr c}"
        | some (u, b) =>
          if y.knows u b then walk S T cut n moved y i p sops sx [] (.jmp t)
          else if y.knows u (!b) then walk S T cut n moved y i p sops sx [] (.jmp e)
          else match alone () with
          | some x => x
          | none => match sops, sx with
            | [], .br c' t' e' => match (y.ofS c').map normCond with
              | none => .error "branch of the source on an unknown value"
              | some (u', b') =>
                if u = u' then
                  let (t', e') := if b = b' then (t', e') else (e', t')
                  match walk S T cut n true y t' 0 S.blocks[t']!.ops S.blocks[t']!.exit [] (.jmp t) with
                  | .error m => .error m
                  | .ok l => match walk S T cut n true y e' 0 S.blocks[e']!.ops S.blocks[e']!.exit [] (.jmp e) with
                    | .error m => .error m
                    | .ok l' => .ok (l ++ l')
                else .error s!"branch differs: {repr (y.ofS c')} / {repr (y.ofT c)}"
            | _, _ =>
              match walk S T cut n moved { y with facts := (u, b) :: y.facts } i p sops sx [] (.jmp t) with
              | .error m => .error m
              | .ok l => match walk S T cut n moved { y with facts := (u, !b) :: y.facts } i p sops sx [] (.jmp e) with
                | .error m => .error m
                | .ok l' => .ok (l ++ l')
      | .ret vs => match alone () with
        | some x => x
        | none => match sops, sx with
          | [], .ret vs' =>
            if !y.tries.isEmpty then .error "a return inside a try"
            else if (vs.mapM y.ofT).isSome ∧ vs.mapM y.ofT = vs'.mapM y.ofS then .ok []
            else .error s!"result differs: {repr (vs'.mapM y.ofS)} / {repr (vs.mapM y.ofT)}"
          | _, _ => .error s!"the target returns, the source stands at {i}:{p}"
      | .trap => match alone () with
        | some x => x
        | none => match sops, sx with
          | [], .trap => .ok []
          | _, _ => .error s!"the target stops, the source stands at {i}:{p}"
      | .enter a pos t h => match alone () with
        | some x => x
        | none => match sops, sx with
          | [], .enter a' pos' t' h' => match y.ofT a with
            | some (.sym s o) =>
              if s = frameSym ∧ y.ofS a' = some (.sym s o) ∧ pos = pos' ∧ cut h = some (h', 0) ∧ y.tries.all (fun (b, _) => !sameOffset o b) then
                walk S T cut n true { y with t := eraseAll y.t T.killed, ew := y.ew + 1, eh := y.ew + 1, tries := (o, h) :: y.tries }
                  t' 0 S.blocks[t']!.ops S.blocks[t']!.exit [] (.jmp t)
              else .error s!"rt_try_enter differs: {repr (y.ofS a')} / {repr (y.ofT a)}"
            | _ => .error "rt_try_enter: not a frame of the function"
          | _, _ => .error s!"the target enters a try, the source stands at {i}:{p}"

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
  let s : HashMap Nat Term := c.facts.foldl (fun m (r, t) => m.insert r t) {}
  let y : Sym := { s, tries := c.tries, facts := if c.catches then [(.op2 (.cmp .eq) (.reg excLoc) (.cst 0), false)] else [] }
  { y with t := c.rel.foldl (fun m (l, t) => match y.ofS t with | some v => m.insert l v | none => m) {} }

/-- What a cut point claims holds in the state that `walk` ends in. -/
def Cut.holds (c : Cut) (y : Sym) : Bool :=
  c.tries == y.tries && (!c.catches || (y.getS excLoc).any fun m => y.knows (.op2 (.cmp .eq) m (.cst 0)) false) &&
  c.facts.all (fun (r, t) => y.ofS t == y.getS r) && c.rel.all (fun (l, t) => (y.ofS t).isSome && y.ofS t == y.getT l)

def fuel : Nat := 1000000

def checkCut (S T : Prog) (cs : Cuts) (j : Nat) (c : Cut) : Except String Unit := do
  let b := S.blocks[c.at_.1]!
  let es ← walk S T cs.pos fuel false c.start c.at_.1 c.at_.2 (b.ops.drop c.at_.2) b.exit T.blocks[j]!.ops T.blocks[j]!.exit
  if es.all (fun (j', y) => match cs[j']? with | some (some c') => c'.holds y | _ => false) then pure () else
    let wrong := es.filterMap fun (j', y) => match cs[j']? with
      | some (some c') => if c'.holds y then none else
        let f := c'.facts.filter fun (r, t) => y.ofS t != y.getS r
        let l := c'.rel.filter fun (l, t) => (y.ofS t).isNone || y.ofS t != y.getT l
        some s!"at block {j'} (source {c'.at_}): tries {repr y.tries} {repr c'.tries}, facts {repr f}, locations {repr (l.map fun (l, t) => (l, t, y.getT l, y.ofS t))}"
      | _ => some s!"block {j'} is no cut"
    throw s!"block {j}: does not hold {wrong}"

end Zepto
/-! The checker: it walks through a source and a target program side by side, from one cut point to the next, on terms instead of
values. A cut point is a block of the target together with the place in the source that it stands for. -/
