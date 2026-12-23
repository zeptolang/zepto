import Zepto.Simp
import Zepto.Statement
import Std.Data.HashMap
import Std.Data.HashSet
/-! The checker: it walks through a source and a target program side by side, from one cut point to the next, on terms instead of
values. A cut point is a block of the target together with the place in the source that it stands for. -/
namespace Zepto
open Std (HashMap HashSet)

/-- For every block addresses of headers that the source may read from its beginning on, each with a number: it is read in this block, or in
one that follows, where the number is smaller. -/
abbrev Heads := Array (List (Term × Nat))

/-- The address a behind an operation is this one before it. -/
def Op.back (op : Op) (a : Term) : Option Term := match op with
  | .set d (.reg q) => some (a.put d q)
  | _ => if a.regs.any (op.dst? == some ·) then none else some a

/-- An exit that looks at no register of the address a. -/
def Exit.passes (x : Exit) (a : Term) : Bool := !a.regs.any x.uses.contains

/-- The addresses that a program may read headers at from here on, in block b (`Ahead`). -/
def Heads.from_ (hs : Heads) (b : Block) : List Op → List (Term × Nat)
  | op :: r => op.reads.filterMap (fun | .header a => some (a, 0) | _ => none) ++ (hs.from_ b r).filterMap fun (a, n) => (op.back a).map (·, n)
  | [] => (b.next.flatMap fun t => if b.exit.ahead.contains t then (hs[t]?.getD []).map fun (a, n) => (a, n + 1) else []).filter fun (a, _) => b.exit.passes a

def headsOk (S : Prog) (hs : Heads) : Bool :=
  (List.range hs.size).all fun i => let l := hs.from_ S.blocks[i]! S.blocks[i]!.ops; (hs[i]?.getD []).all fun (a, n) => l.any fun (b, m) => b == a && m ≤ n

/-- Two programs side by side. `cut`: the blocks of T that are cut points, and the places of S they stand for. Where `stay` holds the
source waits when the target branches on something new: a cut stands for this place, behind an instruction for which the target takes several
ways. `heads`: the addresses of headers that S may still read from the beginning of a block on (`headsOk`), if the target may read them
earlier than S.
`pure`: see `Op.pure`. -/
structure Pair where
  S : Prog
  T : Prog
  cut : Nat → Option (Nat × Nat)
  stay : Nat × Nat → Bool := fun _ => false
  heads : Option Heads := none
  pure : Bool := false

/-- What is known at a pair of places: the value of every location of the source (`reg r` itself if it is not in the map) and of the
target (nothing if it is not in the map), how often the memory changed (`ew`), the last change by a call (`eh`), how many calls gave
a result, conditions passed on the way: `(u, b)` says that u ≠ 0 is b; and the active tries, the innermost first: where the frame of
each is (`.sym frameSym` and this offset) and the block of the target that catches (the source has its block where that cut stands);
and what the source has read since the last call: it can still be read. -/
structure Sym where
  s : HashMap Nat Term := {}
  t : HashMap Nat Term := {}
  ew : Nat := 0
  eh : Nat := 0
  nr : Nat := 0
  facts : List (Term × Bool) := []
  tries : List (Int × Nat) := []
  touched : List (Access Term) := []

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
  | fails (sym : String) (args : List Term) (pos : Site)  -- a guard whose condition is known to hold

/-- `map_find` only looks (`native/rt/map.c`) and `fma` only computes: where calls change no locations they are operations like others. -/
def Op.pure : Op → Op
  | o@(.call (some "map_find") [m, k] (some d) pos _) => if pos.words 2 then .set d (.find 0 m k) else o
  | o@(.call (some "fma") [a, b, c] (some d) pos _) => if pos.floats 3 then .set d (.op3 .fmadd a b c) else o
  | o => o

def Prog.pure (P : Prog) : Prog := { P with blocks := P.blocks.map fun b => { b with ops := b.ops.map Op.pure } }

/-- What the source read is known by the terms of the addresses. -/
def Sym.touch (y : Sym) (l : List (Access Term)) : List (Access Term) := l.filterMap (Access.mapM y.ofS) ++ y.touched

def sMove (y : Sym) : Op → SMove
  | .set d e => match y.ofS e with
    | some v => .go { y with s := y.s.insert d v, touched := y.touch e.reads }
    | none => .no
  | .guard c sym args pos => match (y.ofS c).map normCond with
    | some (u, b) => if y.knows u (!b) then .go y else if y.knows u b && noret sym then .fails sym args pos else .no
    | none => .no
  | .call f args (some r) pos _ => match f, args.mapM y.ofS with
    | some "map_getOr", some [m, k, d] =>
      let slot := Term.find y.ew m k
      if !pos.words 3 then .no
      else if y.found m k true then .go { y with s := y.s.insert r (.load y.ew 8 slot), touched := .bytes 8 slot :: .key m k :: y.touched }
      else if y.found m k false then .go { y with s := y.s.insert r d, touched := .key m k :: y.touched } else .no
    | some "map_at", some [m, k] =>
      let slot := Term.find y.ew m k
      if pos.words 2 && y.found m k true then .go { y with s := y.s.insert r (.load y.ew 8 slot), touched := .bytes 8 slot :: .key m k :: y.touched } else .no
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
      facts := (.op2 (.cmp .eq) (.res y.nr) (.cst 0), false) :: y.facts, tries := r, touched := [] })]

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
def Sym.stops (y : Sym) (f : Option String) (args : Option (List Term)) (pos : Site) : Bool :=
  match f, args with
  | some "map_at", some [m, k] => pos.words 2 && y.found m k false
  | some g, _ => noret g
  | none, _ => false

/-- The same values are known to be in the locations l of the source and l' of the target. -/
def Sym.sameLocs (y : Sym) (l l' : List Nat) : Bool := l.map y.getS == l'.map y.getT

/-- The collector finds the same values at a call of both, with an error that leads out of the tries in mind (`State.finds`). -/
def Sym.sameFinds (w : Pair) (y : Sym) (seen seen' : List Nat) : Bool :=
  y.sameLocs seen seen' && y.tries.all fun (_, h) => (w.cut h).all fun (h', _) => y.sameLocs (w.S.wanted[h']?.getD []) (w.T.wanted[h]?.getD [])

/-- Both programs do the same thing to the world. `ok none`: it does not return. -/
def sameEvent (w : Pair) (y : Sym) (s t : Op) : Except String (Option Sym) :=
  match s, t with
  | .store n a v, .store n' a' v' =>
    if n = n' ∧ (y.ofS a).isSome ∧ y.ofS a = y.ofT a' ∧ (y.ofS v).isSome ∧ y.ofS v = y.ofT v' then .ok (some { y with ew := y.ew + 1 })
    else .error s!"store differs: {repr (y.ofS a)} := {repr (y.ofS v)} / {repr (y.ofT a')} := {repr (y.ofT v')}"
  | .call (some "map_set") [m, k, v] none pos _, .store n' a' v' => match y.ofS m, y.ofS k, y.ofS v with
    | some m, some k, some v =>
      if n' = 8 ∧ pos.words 3 ∧ y.found m k true ∧ y.ofT a' = some (.find y.ew m k) ∧ y.ofT v' = some v then .ok (some { y with ew := y.ew + 1 })
      else .error "map_set against a store: not the slot that was found"
    | _, _, _ => .error "map_set: unknown value"
  | .guard c sym args pos, .guard c' sym' args' pos' => match y.ofS c, y.ofT c' with
    | some v, some v' =>
      let (u, b) := normCond v
      if !y.sameFinds w [] [] then .error "check: the collector does not find what a block that catches needs"
      else if normCond v' = (u, b) ∧ sym = sym' ∧ pos = pos' ∧ (args.mapM y.ofS).isSome ∧ args.mapM y.ofS = args'.mapM y.ofT then
        .ok (some { y with facts := (u, !b) :: y.facts })
      else .error s!"check differs: {sym} {repr v} {repr pos} / {sym'} {repr v'} {repr pos'}"
    | _, _ => .error "check: unknown value"
  | .call f args dst pos seen, .call f' args' dst' pos' seen' =>
    if !y.sameFinds w seen seen' then
      .error s!"call of {repr f} {repr pos}: the collector does not find what is needed later: {repr (seen.zip (seen.map y.getS))} / {repr (seen'.zip (seen'.map y.getT))}"
    else if f = f' ∧ (pos = pos' ∨ dst' = none ∧ { pos with dst := none } = pos') ∧ (args.mapM y.ofS).isSome ∧ args.mapM y.ofS = args'.mapM y.ofT then
      if y.stops f (args.mapM y.ofS) pos then .ok none else match y.leave f (args.mapM y.ofS) with
        | none => .error "rt_try_leave: not a try that is active"
        | some tries => .ok (some { y with
          s := putDst y.s dst (.res y.nr), t := putDst (eraseAll y.t w.T.killed) dst' (.res y.nr)
          ew := y.ew + 1, eh := y.ew + 1, nr := y.nr + 1, tries, touched := [] })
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
  | .guard _ sym args pos => .call (some sym) args none pos []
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
def alone (w : Pair) (y : Sym) (c : Src) : Option (Sym × Src) :=
  match c.ops with
  | op :: r => match sMove y (if w.pure then op.pure else op) with
    | .no => none
    | .go y' => some (y', ⟨true, c.i, c.p + 1, r, c.x⟩)
    -- it is nowhere in the program then: `moved` is false, so that this cannot count as an arrival
    | .fails sym args pos => some (y, ⟨false, c.i, c.p, [.call (some sym) args none pos []], .trap⟩)
  | [] => match c.x with
    | .jmp t => some (y, .at_ w.S t)
    | .br e t f => match (y.ofS e).map normCond with
      | some (u, b) => if y.knows u b then some (y, .at_ w.S t) else if y.knows u (!b) then some (y, .at_ w.S f) else none
      | none => none
    | _ => none

/-- Whether the target can read this without a fault: the source did so since the last call, or is about to, or it is a header that the source
may still read. -/
def Pair.mayRead (w : Pair) (y : Sym) (c : Src) (l : List (Access Term)) : Bool := l.all fun a => match a.mapM y.ofT with
  | none => false
  | some a => y.touched.contains a || (nextReads c.ops c.x).any (fun b => b.mapM y.ofS == some a) || match a with
    | .header a => w.heads.any fun h => (h.from_ { w.S.blocks[c.i]! with exit := c.x } c.ops).any fun (b, _) => y.ofS b == some a
    | _ => false

/-- Why it does not go on, and where, if it is an event. -/
structure Stop where
  msg : String
  here : Option (Sym × Src × List Op × Exit) := none

abbrev Ends := Except Stop (List (Nat × Sym))

@[simp] def stop (msg : String) : Ends := .error { msg }

def both (a b : Ends) : Ends := match a, b with
  | .ok l, .ok l' => .ok (l ++ l')
  | .error m, _ => .error m
  | _, .error m => .error m

/-- One step of the target, which can read what it needs. `go` goes on from there. (Inlined, `walk` is a loop.) -/
@[inline] def walkOne (w : Pair) (go : Sym → Src → List Op → Exit → Ends) (y : Sym) (c : Src) : List Op → Exit → Ends
  | .set d e :: r, tx => go { y with t := match y.ofT e with | some v => y.t.insert d v | none => y.t.erase d } c r tx
  | .any d :: r, tx => go { y with t := y.t.erase d } c r tx
  | op :: r, tx => match tGuard y op with
    | some false => go y c r tx
    | some true => go y c [op.failing] .trap
    | none => match alone w y c with
      | some (y', c') => go y' c' (op :: r) tx
      | none => match c.ops with
        | [] => stop s!"block {c.i} of the source ends, the target goes on with {repr op}"
        | sop :: sr => match sameEvent w y sop op with
          | .error e => .error { msg := e, here := some (y, c, op :: r, tx) }
          | .ok none => .ok (y.thrown w.T.killed)
          | .ok (some y') => both (.ok (if op.throws then y.thrown w.T.killed else [])) (go y' ⟨true, c.i, c.p + 1, sr, c.x⟩ r tx)
  | [], .jmp j => match w.cut j with
    | none => go y c w.T.blocks[j]!.ops w.T.blocks[j]!.exit
    | some q => if c.moved ∧ q = (c.i, c.p) then .ok [(j, y)] else match alone w y c with
      | some (y', c') => go y' c' [] (.jmp j)
      | none => stop s!"the target goes to its block {j}, the source stands at {c.i}:{c.p}"
  | [], .br e t f => match (y.ofT e).map normCond with
    | none => stop s!"branch on an unknown value {repr e}"
    | some (u, b) =>
      let yes := { y with facts := (u, b) :: y.facts }
      let no := { y with facts := (u, !b) :: y.facts }
      -- only the target branches: on both ways the source is where it was
      let split (_ : Unit) := both (go yes c [] (.jmp t)) (go no c [] (.jmp f))
      if y.knows u b then go y c [] (.jmp t)
      else if y.knows u (!b) then go y c [] (.jmp f)
      else if w.stay (c.i, c.p) then split ()
      else match alone w y c with
      | some (y', c') => go y' c' [] (.br e t f)
      | none => match c.ops, c.x with
        | [], .br e' t' f' => match (y.ofS e').map normCond with
          | none => stop "branch of the source on an unknown value"
          | some (u', b') =>
            if u = u' then both (go yes (.at_ w.S (if b = b' then t' else f')) [] (.jmp t)) (go no (.at_ w.S (if b = b' then f' else t')) [] (.jmp f))
            else split ()
        | _, _ => split ()
  | [], x => match alone w y c with
    | some (y', c') => go y' c' [] x
    | none => match c.ops, c.x, x with
      | [], .ret k' vs', .ret k vs =>
        if !y.tries.isEmpty then stop "a return inside a try"
        else if k' = k ∧ (vs.mapM y.ofT).isSome ∧ vs'.mapM y.ofS = vs.mapM y.ofT then .ok []
        else stop s!"result differs: {repr k'} {repr (vs'.mapM y.ofS)} / {repr k} {repr (vs.mapM y.ofT)}"
      | [], .trap, .trap => .ok []
      | [], .enter a' pos' t' h', .enter a pos t h => match y.ofT a with
        | some (.sym s o) =>
          if s = frameSym ∧ y.ofS a' = some (.sym s o) ∧ pos' = pos ∧ w.cut h = some (h', 0) ∧
              y.tries.all (fun (b, g) => !sameOffset o b && w.cut g != w.cut h) then
            go { y with t := eraseAll y.t w.T.killed, ew := y.ew + 1, eh := y.ew + 1, tries := (o, h) :: y.tries, touched := [] } (.at_ w.S t') [] (.jmp t)
          else stop s!"rt_try_enter differs: {repr (y.ofS a')} {repr pos'} / {repr (y.ofT a)} {repr pos}, or it is active"
        | _ => stop "rt_try_enter: not a frame of the function"
      | _, sx, x => stop s!"the target ends with {repr x}, the source stands at {c.i}:{c.p} before {repr sx}"

/-- `walk` gives the cut points at which both programs arrive, with what is known there, or an error. -/
def walk (w : Pair) : Nat → Sym → Src → List Op → Exit → Ends
  | 0, _, _, _, _ => stop "too long"
  | n + 1, y, c, tops, tx =>
    if w.mayRead y c (nextReads tops tx) then walkOne w (walk w n) y c tops tx
    else match alone w y c with
      | some (y', c') => walk w n y' c' tops tx
      | none => stop s!"the target reads what the source, at {c.i}:{c.p}, does not: {repr ((nextReads tops tx).map (·.mapM y.ofT))}"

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

def checkCut (w : Pair) (cs : Cuts) (j : Nat) (c : Cut) : Except String Unit := do
  let es ← (walk w fuel c.start (c.src w.S) w.T.blocks[j]!.ops w.T.blocks[j]!.exit).mapError (·.msg)
  if es.all (fun (j', y) => match cs[j']? with | some (some c') => c'.holds y | _ => false) then pure () else
    let wrong := es.filterMap fun (j', y) => match cs[j']? with
      | some (some c') => if c'.holds y then none else
        let f := c'.facts.filter fun (r, t) => y.ofS t != y.getS r
        let l := c'.rel.filter fun (l, t) => (y.ofS t).isNone || y.ofS t != y.getT l && (y.ofS t).map y.reduce != y.getT l
        some s!"at block {j'} (source {c'.at_}): tries {repr y.tries} {repr c'.tries}, facts {repr (f.map fun (r, t) => (r, t, y.getS r))}, locations {repr (l.map fun (l, t) => (l, t, y.getT l, y.ofS t))}"
      | _ => some s!"block {j'} is no cut"
    throw s!"block {j}: does not hold {wrong}"

end Zepto
