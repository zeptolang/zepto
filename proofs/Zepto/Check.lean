import Zepto.Gen
import Zepto.Statement
/-! What `zcheck` does with one function. -/
namespace Zepto
open Std (HashMap HashSet)

/-- The first cut point that does not hold. -/
def badCut (w : Pair) (cs : Cuts) : Option String :=
  (List.range cs.size).findSome? fun j => match cs[j]? with
    | some (some c) => match checkCut w cs j c with
      | .ok _ => none
      | .error m => some s!"cut {j}: {m}"
    | _ => none

/-- The registers of the source whose value at the start the claims take from another register: read before they are written. -/
def Cut.given (c : Cut) (r : Nat) : Bool := c.facts.any (·.1 == r)

/-- Where the claims at the start find the value of register r (any place, if they do not speak of r). -/
def Cut.place (c : Cut) (r : Nat) : Nat :=
  let at_ (r : Nat) : Nat := match c.rel.find? (·.2 == .reg r) with | some (l, _) => l | none => 0
  match c.facts.find? (·.1 == r) with | some (_, .reg r') => at_ r' | _ => at_ r

/-- At the start the claims are no more than names for the locations of the target, `start` among them: whatever these hold, the claims
are true if every register of the source has the value of its `place`. -/
def entryOk (S : Prog) (c : Cut) (start : List (Nat × Nat)) : Bool :=
  c.at_ == (S.blocks.size - 1, 0) && c.tries.isEmpty && !c.catches && start.all (fun (l, r) => c.rel.contains (l, .reg r)) &&
  c.rel.all (fun (l, t) => match t with | .reg r => !c.given r && c.rel.find? (·.2 == .reg r) == some (l, .reg r) | _ => false) &&
  c.facts.all (fun (r, t) => match t with | .reg r' => !c.given r' && c.facts.find? (·.1 == r) == some (r, t) | _ => false)

/-- The pair that is checked. `hs`: see `Pair.heads`. -/
def pairOf (S T : Prog) (cs : Cuts) (hs : Option Heads := none) (pure stays : Bool := false) : Pair :=
  { S, T, cut := cs.pos, stay := if stays then cs.stay else fun _ => false, heads := hs, pure }

/-- Everything that the theorems need (`CheckProof.lean`); how the claims were found does not matter. -/
def accept (S T : Prog) (cs : Cuts) (entry : Nat) (start : List (Nat × Nat)) (hs : Option Heads := none) (pure stays : Bool := false) :
    Except String Unit :=
  match (cs[entry]?).join with
  | none => .error "no entry"
  | some c =>
    if !S.killed.isEmpty then .error "calls change locations of the source"
    else if !entryOk S c start then .error "the claims at the start are too strong"
    else if !(hs.all (headsOk S)) then .error "the claims on headers"
    else match badCut (pairOf S T cs hs pure stays) cs with
      | some m => .error m
      | none => .ok ()

/-- P with marks (loads of headers, values known to be a list, a string or a map), Q without: otherwise the same (`Ins.ops`). -/
def sameOp : Op → Op → Bool
  | .set d (.hdr _ a), .set d' (.load _ 8 a') => d == d' && a == a'
  | .set d (.op1 .known a), .set d' a' => d == d' && a == a'
  | o, o' => o == o'

def sameOps : List Op → List Op → Bool
  | [], [] => true
  | a :: r, b :: r' => sameOp a b && sameOps r r'
  | _, _ => false

def sameExit (kept : List Nat) : Exit → Exit → Bool
  | .ret k vs, x => x == .ret k (vs ++ kept.map .reg)
  | x, x' => x' == x

/-- The two readings of the instructions after `optimize` go together, and none of them writes the registers `kept`, which Q gives back
in addition. -/
def bridge (P Q : Prog) (kept : List Nat) : Bool :=
  P.killed.isEmpty && Q.killed.isEmpty && !kept.contains excLoc && P.wanted == Q.wanted && P.blocks.size == Q.blocks.size &&
  (List.range P.blocks.size).all fun i =>
    let p := P.blocks[i]!
    let q := Q.blocks[i]!
    sameOps p.ops q.ops && p.ops.all (fun o => o.dst?.all fun d => !kept.contains d) &&
    sameExit kept p.exit q.exit

/-- What is needed before `ops`, the rest of block b, if `needs` is what the blocks need and `caught` what those need that catch errors; and whether the calls among them name what is needed
behind them, except what is `apart`, and always `callers`. -/
def shownOps (apart : Nat → Bool) (callers : List Nat) (needs : Array (HashSet Nat)) (caught : HashSet Nat) (b : Block) : List Op → HashSet Nat × Bool
  | [] => (b.need needs, true)
  | op :: r =>
    let (l, ok) := shownOps apart callers needs caught b r
    let ok := ok && match op with
      | .call f _ d pos seen => looksUp f pos || callers.all seen.contains && l.toList.all fun q => d == some q || apart q || seen.contains q
      | _ => true
    (op.need caught l, ok)

/-- `Constants`. -/
def constantsOk (P : Prog) (params : List Nat) (c : HashSet Nat) : Bool :=
  c.toList.all (fun r => r < hidden && !params.contains r) &&
  P.blocks.all fun b => b.ops.all fun op => match op.dst? with
    | some d => !c.contains d || match op with
      | .set _ (.cst _) | .set _ (.sym ..) => true
      | .set _ (.reg q) => c.contains q
      | _ => false
    | none => true

/-- `Shown`, given what the blocks need, and constants. -/
def shownOk (P : Prog) (params : List Nat) (float : Nat → Bool) (callers : List Nat) (needs : Array (HashSet Nat)) (caught c : HashSet Nat) :
    Bool :=
  let apart (r : Nat) : Bool := float r || c.contains r || r == excLoc
  constantsOk P params c && (List.range P.blocks.size).all fun i =>
    let b := P.blocks[i]!
    let (l, ok) := shownOps apart callers needs caught b b.ops
    ok && l.toList.all needs[i]!.contains &&
    match b.exit with
    | .enter _ _ _ h =>
      let seen := P.wanted[h]?.getD []
      callers.all seen.contains && needs[h]!.toList.all fun q => caught.contains q && (apart q || seen.contains q)
    | _ => true

/-- The registers that a program needs from operation p of block k on, if `live` is what the blocks need. -/
def liveAt (S : Prog) (live : Array (HashSet Nat)) (k p : Nat) : List Nat :=
  let b := S.blocks[k]!
  if p = 0 then live[k]!.toList else
    ((b.ops.drop p).foldr (fun o l => (o.dst?.elim l l.erase).insertMany o.uses)
      ((HashSet.ofList b.exit.uses).insertMany (b.all.flatMap fun t => live[t]!.toList))).toList

/-- Where the target's blocks begin in the source. Block k is block `place[k]`; of those that `fuse_map_updates` made, the one behind
an update stands behind the `map_set` that became a store or stayed: they are counted on the way there. -/
def placesOf (S T : Prog) (place : Array Nat) : Array (Option (Nat × Nat)) := Id.run do
  let mut out : Array (Option (Nat × Nat)) := Array.replicate T.blocks.size none
  for k in [0:place.size] do out := out.set! place[k]! (some (k, 0))
  for k in [0:place.size] do
    let mut found : List Nat := []  -- the registers that map_find gave
    let mut sets := 0
    let mut j := place[k]!
    for _ in [0:T.blocks.size] do
      let b := T.blocks[j]!
      for o in b.ops do match o with
        | .set d (.find ..) => found := d :: found
        | .call (some "map_set") .. => sets := sets + 1
        | .store _ (.op2 .add (.reg p) (.cst 0)) _ => if found.contains p then sets := sets + 1
        | _ => pure ()
      match b.exit with
      | .br _ t _ => if (out[t]!).isSome || found.isEmpty then break else j := t
      | .jmp t =>
        if (out[t]!).isSome then break
        if b.ops.getLast?.any (fun | .store .. => true | _ => false) then
          let mut seen := 0
          let mut p := 0
          for o in S.blocks[k]!.ops do
            if seen < sets then p := p + 1
            if let .call (some "map_set") .. := o then seen := seen + 1
          out := out.set! t (some (k, p))
        j := t
      | _ => break
  return out

/-- The claims for a step from the instructions `before` to `after`: `at_` says which place of S each block of `after` is, `hs` are the
blocks of S that catch errors and are still there. No instruction touches the registers of the caller. -/
def stepCuts (f : Fn) (before after : Code) (callers : List Nat) (w : Pair) (at_ : Array (Option (Nat × Nat))) (hs : List Nat) : Except String Cuts := do
  let (S, T) := (w.S, w.T)
  let entryT := T.blocks.size - 1
  let mut places := at_.set! entryT (some (S.blocks.size - 1, 0))
  for (h, h') in hs.zip T.handlers do places := places.set! h' (some (h, 0))
  let one := oneDefs before f.params
  let oneT := oneDefs after f.params
  let ls := liveIn S
  let lt := liveIn T
  -- in a try the blocks that catch may need more: it does no harm to look at too much
  let more := (S.handlers.flatMap fun h => ls[h]!.toList) ++ T.handlers.flatMap fun h => lt[h]!.toList
  let with_ (l : List Nat) : List Nat := if more.isEmpty then l else ((HashSet.ofList l).insertMany more).toList
  let entry := (HashSet.ofList (with_ lt[0]!.toList ++ f.params)).toList.map fun p => (p, Term.reg p)  -- both start from the same registers
  let cs ← findCuts { w with cut := fun j => (places[j]?).join } places (fun j => match places[j]! with | some (k, p) => with_ (liveAt S ls k p) | none => []) (fun j => with_ lt[j]!.toList)
    one oneT before.float.size entryT entry
  return cs.map (·.map fun c => { c with rel := callers.map (fun r => (r, .reg r)) ++ c.rel })

/-- A step from instructions to instructions, `S` and `T` with marked loads, started with the same registers. `cuts` finds the claims. Given the
lists of S for the collector it gives those of T. `float`: which registers of T are floats. -/
def checkStep (S : Prog) (l : Lists) (T : Prog) (float : Nat → Bool) (hs : Option Heads) (cuts : Pair → Except String Cuts) : Except String Lists := do
  if !T.killed.isEmpty then throw "calls change locations of the target"
  let w := pairOf S T.pure #[] hs true
  let cs ← cuts w
  let w := pairOf S T.pure cs hs true
  let l' ← namesOf w l T float cs
  if !((cs[T.blocks.size - 1]?).join.any fun c => c.facts.isEmpty && c.rel.all fun (l, t) => t == .reg l) then throw "the claims at the start"
  accept (S.show l) (T.show l').pure cs (T.blocks.size - 1) [] hs true
  return l'

/-- Step 1: the instructions before `optimize` and after it mean the same. It may read headers earlier than the program. The program names what
the collector must find, `regs` are the registers in which it looks. -/
def checkOpt (f : Fn) (regs : List Nat) : Except String Lists := do
  let S ← f.before.prog true []
  let T ← f.after.prog true []
  if f.place.size ≠ f.before.blocks.size || f.place[0]? ≠ some 0 then throw "no places for the blocks"
  let callers := regs.map keptReg
  let (needs, caught) := needsOf S
  let c := constantsOf S f.params
  let l := listsOf S (fun r => f.before.isFloat r || c.contains r || r == excLoc) needs caught callers
  if !shownOk (S.show l) f.params f.before.isFloat callers needs caught c then throw "the lists do not name what the program needs"
  checkStep S l T f.after.isFloat (some (headsOf S)) fun w => stepCuts f f.before f.after callers w (placesOf S w.T f.place) S.handlers

/-- Where the code keeps the values: the registers that calls keep, and where the prologue saves them; the homes of the registers of the IR;
the parameters and the kept registers at the start; and the places behind an instruction whose code takes several ways: block and
operation of the source, block of the target, the location and the register of its result. -/
structure Homes where
  kept : List Nat
  saved : Nat → Option Nat
  home : Nat → Nat
  start : List (Nat × Nat)
  inner : List ((Nat × Nat) × Nat × Nat × Nat) := []

/-- Where the value of location l is for the block that catches the errors of the try at `site`. -/
def Homes.snap (h : Homes) (site l : Nat) : Nat := if h.kept.contains l then snapLoc site l else l

/-- Where the code keeps register r of the instructions, or what the caller had in a register (`keptReg`). -/
def Homes.of (h : Homes) (r : Nat) : Nat := if r < hidden then h.home r else (h.saved (r - hidden)).getD (r - hidden)

/-- The claims for step 2. A cut is a block of the IR; there every register of the IR
that is needed is in its home, and what the function must keep is where the prologue put it. In a try, what the block that catches needs is
where it will find it: in the frame, or among the registers that `rt_try_enter` kept. -/
def homeCuts (f : Fn) (code : Code) (S T : Prog) (live : Array (HashSet Nat)) (entryT : Nat) (sites : List (Nat × Nat)) (h : Homes) :
    Except String Cuts := do
  let n := code.blocks.size
  let keptLocs := h.kept
  let home := h.home
  -- a value in a register that calls keep, or in the frame; `at_`: where the kept registers are
  let kept (at_ : Nat → Nat) : List (Nat × Term) := keptLocs.map fun l => match h.saved l with
    | some k => (k, Term.reg (keptReg l))
    | none => (at_ l, Term.reg (keptReg l))
  -- the address of a try in the frame, assigned once, is known wherever it is needed
  let frames := (oneDefs code f.params).filter fun _ t => match t with | .sym s _ => s = frameSym | _ => false
  let homes (at_ : Nat → Nat) (l : List Nat) : List (Nat × Term) := (l.filter (· < f.home.size)).map fun r => (at_ (home r), frames[r]?.getD (.reg r))
  let factsAt (l : List Nat) : List (Nat × Term) := l.filterMap fun r => frames[r]?.map fun t => (r, t)
  let snap := h.snap
  let place (j : Nat) : Option (Nat × Option Nat) :=  -- of a block of the target: the block of the source, and the site of a block that catches
    match (sites.zip S.handlers).find? fun ((h, _), _) => h = j with
    | some ((_, site), k) => some (k, some site)
    | none => none
  let mut cuts : Cuts := Array.replicate T.blocks.size none
  for j in [0:n] do cuts := cuts.set! f.at_[j]! (some { at_ := (j, 0) })  -- of blocks that begin at the same word the last: those before it have no code
  for ((h, _), k) in sites.zip S.handlers do cuts := cuts.set! h (some { at_ := (k, 0), catches := true })
  for (at_, j, _) in h.inner do cuts := cuts.set! j (some { at_ })
  let stay := cuts.stay
  let mut rel := h.start.map fun (l, r) => (l, Term.reg r)
  -- a register that is read before it is written holds whatever its home holds
  let junk := live[0]!.toList.filter fun r => r < f.home.size && !f.params.contains r
  for r in junk do if (rel.lookup (home r)).isNone then rel := (home r, .reg r) :: rel
  let entry : Cut := { at_ := (S.blocks.size - 1, 0), rel }
  cuts := cuts.set! entryT (some entry)
  let go (cuts : Cuts) (j : Nat) (c : Cut) : Ends :=
    walk { S, T, cut := cuts.pos, stay } fuel c.start (c.src S) T.blocks[j]!.ops T.blocks[j]!.exit
  if !junk.isEmpty then  -- that is, after the parameters went to their homes
    if let .ok ((_, y) :: _) := go cuts entryT entry then
      let facts := junk.filterMap fun r => match y.getT (home r) with | some t => if t = .reg r then none else some (r, t) | none => none
      cuts := cuts.set! entryT (some { entry with facts, rel := rel.filter fun (_, t) => facts.all fun (r, _) => t ≠ .reg r })
  -- from the entry on, so that the active tries of every block are known
  let mut seen : HashSet Nat := HashSet.ofList [entryT]
  let mut todo := [entryT]
  while !todo.isEmpty do
    let j :: rest := todo | break
    todo := rest
    let some c := cuts[j]!.map id | throw "no cut"
    match go cuts j c with
    | .error m => throw s!"block {j} (source {c.at_.1}): {m.msg}"
    | .ok es => for (k, y) in es do
      if !seen.contains k then
        let some d := cuts[k]!.map id | throw "no cut"
        let need := liveAt S live d.at_.1 d.at_.2
        let result := (h.inner.find? (·.2.1 == k)).map (·.2.2)  -- not yet in its home
        let rest (l : List Nat) : List Nat := l.filter fun r => (result.map (·.2)) ≠ some r
        let own := match place k with
          | some (_, some site) => kept (snap site) ++ homes (snap site) need ++ [(excLoc, .reg excLoc)]
          | _ => (result.map fun (l, r) => (l, Term.reg r)).toList ++ kept id ++ homes id (rest need)
        let outer := y.tries.flatMap fun (_, h) => match place h with
          | some (k', some site) => kept (snap site) ++ homes (snap site) (rest live[k']!.toList)
          | _ => []
        let outerFacts := y.tries.flatMap fun (_, h) => match place h with | some (k', _) => factsAt live[k']!.toList | none => []
        seen := seen.insert k
        todo := k :: todo
        cuts := cuts.set! k (some { d with facts := (factsAt need ++ outerFacts).eraseDups, rel := own ++ outer, tries := y.tries })
  return cuts.mapIdx fun j c => if seen.contains j then c else none

def armHomes (f : Fn) : Homes where
  kept := keptLocs
  start := armStart f
  saved := fun l => (f.saved.idxOf? l).map fun k => slotLoc (f.out + f.slots + f.frameWords + k)
  home := fun r =>
    let h := f.home[r]!
    if h < 0 then slotLoc (f.out + (-h - 1).toNat) else if f.after.float[r]! then 32 + h.toNat else h.toNat

/-- The machine code T means what the instructions `code` mean, and the collector finds what these name in the lists l. `kept`: the registers that a
function gives back as they were, `regs`: those in which the collector looks. `stays`: see `Pair.stay`. -/
def checkMachine (f : Fn) (code : Code) (l : Lists) (T : Prog) (entryT : Nat) (sites : List (Nat × Nat)) (kept regs : List Nat)
    (start : List (Nat × Nat)) (homes : Prog → Homes) (stays : Bool) : Except String Unit := do
  let P ← code.prog true []
  let S ← code.prog false (kept.map fun l => .reg (keptReg l))
  let h := homes S
  let l' := listsOfCode S T l f.at_ sites h.of h.snap
  if !bridge (P.show l) (S.show l) (kept.map keptReg) then throw "the two readings of the instructions do not go together"
  if !Rooted (T.show l') regs then throw "a list names a place where the collector does not look"
  let cs ← homeCuts f code (S.show l) (T.show l') (liveIn S) entryT sites h
  accept (S.show l) (T.show l') cs entryT start none false stays

def checkArm (f : Fn) (l : Lists) : Except String Unit := do
  let (T, entryT, sites) ← armProg f
  checkMachine f f.after l T entryT sites keptLocs armRoots (armStart f) (fun _ => armHomes f) false

/-- Words of a frame that `rt_try_enter` writes (`TryFrame`, native/rt/core.c). -/
def tryWords : Nat := 22

/-- **A test, not a part of the theorem.** In the meaning of this proof the places of registers in the frame are no memory, so no store
can hit them, and neither is what `rt_try_enter` keeps. On the machine they stand beside the words that `frame` gives the address of: what is
written there directly, or by `rt_try_enter`, must stay within these words, and nothing else may use those of a try, no other try either.
(What other functions of the runtime do with such an address is not looked at.) -/
def framesOk (f : Fn) : Bool :=
  let at_ : HashMap Nat Int := f.before.blocks.foldl (init := {}) fun m b => b.foldl (init := m) fun m i =>
    match i.op, i.dst with | "frame", some d => m.insert d i.imm | _, _ => m
  let within (k n : Int) : Bool := 0 ≤ k && k + n ≤ 8 * f.frameWords
  let ofTry (i : Ins) : Bool := i.op == "call" && (i.sym == "rt_try_enter" || i.sym == "rt_try_leave")
  let all := f.before.blocks.toList.flatMap (·.toList)
  let tries := (all.filterMap fun i => if ofTry i then i.args.head?.bind (at_[·]?) else none).eraseDups  -- the words where one begins
  let free (k n : Int) : Bool := tries.all fun t => k + n ≤ 8 * t || 8 * (t + tryWords) ≤ k
  tries.all (fun t => within (8 * t) (8 * tryWords) && tries.all fun u => t == u || t + tryWords ≤ u || u + tryWords ≤ t) &&
  all.all fun i => match i.op, i.a.bind (at_[·]?) with
    | "load", some k | "store", some k => if i.b.isSome then tries.isEmpty else within (8 * k + i.imm) i.size && free (8 * k + i.imm) i.size
    | "call", _ => ofTry i || i.args.all fun a => (at_[a]?).all fun k => free (8 * k) 8
    | _, _ => true

/-- Both steps: `zcheck` says nothing about a function for which this is `ok`. -/
def checkFn (f : Fn) : Except String Unit := do
  if !framesOk f then throw "a write beside the words of the frame"
  checkArm f (← checkOpt f armRoots)

end Zepto
