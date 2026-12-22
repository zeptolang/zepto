import Zepto.Gen
import Zepto.Arm
/-! What `zcheck` does with one function. -/
namespace Zepto
open Std (HashMap HashSet)

/-- The first cut point that does not hold. -/
def badCut (S T : Prog) (cs : Cuts) (stay : Nat × Nat → Bool) : Option String :=
  (List.range cs.size).findSome? fun j => match cs[j]? with
    | some (some c) => match checkCut S T cs stay j c with
      | .ok _ => none
      | .error m => some s!"cut {j}: {m}"
    | _ => none

/-- The registers of the source whose value at the start the claims take from another register: read before they are written. -/
def Cut.given (c : Cut) (r : Nat) : Bool := c.facts.any (·.1 == r)

/-- At the start the claims are no more than names for the locations of the target, `start` among them: whatever these hold, there are
values for the registers of the source with which the claims are true. -/
def entryOk (S : Prog) (c : Cut) (start : List (Nat × Nat)) : Bool :=
  c.at_ == (S.blocks.size - 1, 0) && c.tries.isEmpty && !c.catches && start.all (fun (l, r) => c.rel.contains (l, .reg r)) &&
  c.rel.all (fun (l, t) => match t with | .reg r => !c.given r && c.rel.find? (·.2 == .reg r) == some (l, .reg r) | _ => false) &&
  c.facts.all (fun (r, t) => t.regs.all (fun r => !c.given r) && c.facts.find? (·.1 == r) == some (r, t))

/-- Everything that the theorems need (`CheckProof.lean`); how the claims were found does not matter. -/
def accept (S T : Prog) (cs : Cuts) (entry : Nat) (start : List (Nat × Nat)) (stay : Nat × Nat → Bool := fun _ => false) : Except String Unit :=
  match (cs[entry]?).join with
  | none => .error "no entry"
  | some c =>
    if !S.killed.isEmpty then .error "calls change locations of the source"
    else if !entryOk S c start then .error "the claims at the start are too strong"
    else match badCut S T cs stay with
      | some m => .error m
      | none => .ok ()

/-- P with loads of headers and `map_find`, Q with plain loads and calls: otherwise the same (`Ins.ops`). -/
def sameOp : Op → Op → Bool
  | .set d (.hdr _ a), .set d' (.load _ 8 a') => d == d' && a == a'
  | .set d (.find _ m k), .call (some "map_find") [m', k'] (some d') _ => d == d' && m == m' && k == k'
  | .set d (.op3 .fmadd a b c), .call (some "fma") [a', b', c'] (some d') _ => d == d' && a == a' && b == b' && c == c'
  | o, o' => o == o'

def sameOps : List Op → List Op → Bool
  | [], [] => true
  | a :: r, b :: r' => sameOp a b && sameOps r r'
  | _, _ => false

def sameExit (kept : List Nat) : Exit → Exit → Bool
  | .ret vs, x => x == .ret (vs ++ kept.map .reg)
  | x, x' => x' == x

/-- The two readings of the instructions after `optimize` go together, and none of them writes the registers `kept`, which Q gives back
in addition. -/
def bridge (P Q : Prog) (kept : List Nat) : Bool :=
  P.killed.isEmpty && Q.killed.isEmpty && !kept.contains excLoc && P.blocks.size == Q.blocks.size &&
  (List.range P.blocks.size).all fun i =>
    let p := P.blocks[i]!
    let q := Q.blocks[i]!
    sameOps p.ops q.ops && p.ops.all (fun o => o.dst?.all fun d => !kept.contains d) &&
    sameExit kept p.exit q.exit

/-- The registers that a program needs from operation p of block k on, if `live` is what the blocks need. -/
def liveAt (S : Prog) (live : Array (HashSet Nat)) (k p : Nat) : List Nat :=
  let b := S.blocks[k]!
  if p = 0 then live[k]!.toList else
    ((b.ops.drop p).foldr (fun o l => (o.dst?.elim l l.erase).insertMany o.uses)
      ((HashSet.ofList b.exit.uses).insertMany (b.exit.next.flatMap fun t => live[t]!.toList))).toList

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
blocks of S that catch errors and are still there. -/
def stepCuts (f : Fn) (before after : Code) (S T : Prog) (at_ : Array (Option (Nat × Nat))) (hs : List Nat) : Except String Cuts := do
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
  let entry := (HashSet.ofList (lt[0]!.toList ++ f.params)).toList.map fun p => (p, Term.reg p)  -- both start from the same registers
  findCuts S T places (fun j => match places[j]! with | some (k, p) => with_ (liveAt S ls k p) | none => []) (fun j => with_ lt[j]!.toList)
    one oneT before.float.size entryT entry

/-- The claims for step 1. -/
def optCuts (f : Fn) (S T : Prog) : Except String Cuts := do
  if f.place.size ≠ f.before.blocks.size || f.place[0]? ≠ some 0 then throw "no places for the blocks"
  stepCuts f f.before f.after S T (placesOf S T f.place) S.handlers

/-- Step 1: the instructions before `optimize` and after it mean the same, started with the same registers. -/
def checkOpt (f : Fn) : Except String Unit := do
  let S ← f.before.prog false []
  let T ← f.after.prog false []
  let cs ← optCuts f S T
  if !((cs[T.blocks.size - 1]?).join.any fun c => c.facts.isEmpty && c.rel.all fun (l, t) => t == .reg l) then throw "the claims at the start"
  accept S T cs (T.blocks.size - 1) []

/-- Where the calling convention puts the parameters, and the registers that the function must leave as they were: location of the machine,
register of the source. -/
def armStart (f : Fn) : List (Nat × Nat) :=
  (argLocs inLoc (f.params.map fun p => f.after.float[p]!)).zip f.params ++ keptLocs.map fun l => (l, keptReg l)

/-- Where the code keeps the values: the registers that calls keep, and where the prologue saves them; the homes of the registers of the IR;
the parameters and the kept registers at the start; and the places behind an instruction whose code takes several ways: block and
operation of the source, block of the target, the location and the register of its result. -/
structure Homes where
  kept : List Nat
  saved : Nat → Option Nat
  home : Nat → Nat
  start : List (Nat × Nat)
  inner : List ((Nat × Nat) × Nat × Nat × Nat) := []

/-- The claims for step 2. A cut is a block of the IR; there every register of the IR
that is needed is in its home, and what the function must keep is where the prologue put it. In a try, what the block that catches needs is
where it will find it: in the frame, or among the registers that `rt_try_enter` kept. -/
def homeCuts (f : Fn) (code : Code) (S T : Prog) (entryT : Nat) (sites : List (Nat × Nat)) (h : Homes) : Except String Cuts := do
  let n := code.blocks.size
  let live := liveIn S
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
  let snap (site l : Nat) : Nat := if keptLocs.contains l then snapLoc site l else l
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
  let go (cuts : Cuts) (j : Nat) (c : Cut) : Except String (List (Nat × Sym)) :=
    walk S T cuts.pos stay fuel c.start (c.src S) T.blocks[j]!.ops T.blocks[j]!.exit
  if !junk.isEmpty then  -- that is, after the parameters went to their homes
    if let (_, y) :: _ ← go cuts entryT entry then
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
    | .error m => throw s!"block {j} (source {c.at_.1}): {m}"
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

def armCuts (f : Fn) (S T : Prog) (entryT : Nat) (sites : List (Nat × Nat)) : Except String Cuts :=
  homeCuts f f.after S T entryT sites
    { kept := keptLocs, start := armStart f, saved := fun l => (f.saved.idxOf? l).map fun k => slotLoc (f.out + f.slots + f.frameWords + k)
      home := fun r =>
        let h := f.home[r]!
        if h < 0 then slotLoc (f.out + (-h - 1).toNat) else if f.after.float[r]! then 32 + h.toNat else h.toNat }

/-- The machine code means what the instructions after `optimize` mean. -/
def checkArm (f : Fn) : Except String Unit := do
  let P ← f.after.prog false []
  let S ← f.after.prog true (keptLocs.map fun l => .reg (keptReg l))
  if !bridge P S (keptLocs.map keptReg) then throw "the two readings of the instructions do not go together"
  let (T, entryT, sites) ← armProg f
  let cs ← armCuts f S T entryT sites
  accept S T cs entryT (armStart f)

/-- **A test, not a part of the theorem.** In the meaning of this proof a load always gives something; on the machine one through a null
pointer ends the program. Header loads are the only loads that `optimize` does earlier than the program asks for them. That is right for a
list, which is never null, and wrong for the value of `xs: [int]?` before `if xs != none`: the translator marks the copy behind the question
(`mov` with `hdr`). So every header is read through a register, or a plain copy of one, through which the source reads headers too. -/
def basesOk (f : Fn) : Bool := Id.run do
  let mut defs : HashMap Nat Nat := {}
  for p in f.params do defs := defs.insert p 1
  for b in f.before.blocks do for i in b do if let some d := i.dst then defs := defs.insert d (defs.getD d 0 + 1)
  let mut copy : HashMap Nat Nat := {}
  for b in f.before.blocks do for i in b do
    if let (some d, some a) := (i.dst, i.a) then
      if i.op == "mov" && !i.hdr && d ≠ a && defs.getD d 0 == 1 && defs.getD a 0 == 1 then copy := copy.insert d a
  let root (r : Nat) : Nat := Id.run do
    let mut x := r
    for _ in [0:copy.size + 1] do match copy[x]? with | some y => x := y | none => return x
    return x
  let bases (c : Code) : List Nat := c.blocks.toList.flatMap fun b => b.toList.filterMap fun i => if i.op == "load" && i.hdr then i.a.map root else none
  let known := HashSet.ofList (bases f.before)
  return (bases f.after ++ bases f.tidy).all known.contains

/-- Words of a frame that `rt_try_enter` writes (`TryFrame`, native/rt/core.c). -/
def tryWords : Nat := 22

/-- **Another test, not a part of the theorem.** In the meaning of this proof the places of registers in the frame are no memory, so no store
can hit them. On the machine they stand beside the words that `frame` gives the address of: what is written there directly, or by
`rt_try_enter`, must stay within these words. (What other functions of the runtime do with such an address is not looked at.) -/
def framesOk (f : Fn) : Bool :=
  let at_ : HashMap Nat Int := f.before.blocks.foldl (init := {}) fun m b => b.foldl (init := m) fun m i =>
    match i.op, i.dst with | "frame", some d => m.insert d i.imm | _, _ => m
  let within (k n : Int) : Bool := 0 ≤ k && k + n ≤ 8 * f.frameWords
  f.before.blocks.all fun b => b.all fun i =>
    match i.op, (i.a.bind (at_[·]?)), i.args.map (at_[·]?) with
    | "load", some k, _ | "store", some k, _ => i.b.isSome || within (8 * k + i.imm) i.size
    | "call", _, some k :: _ => i.sym != "rt_try_enter" || within (8 * k) (8 * tryWords)
    | _, _, _ => true

/-- Both steps: `zcheck` says nothing about a function for which this is `ok`. -/
def checkFn (f : Fn) : Except String Unit := do
  if !basesOk f then throw "a header is read through a register that may be null"
  if !framesOk f then throw "a write beside the words of the frame"
  checkOpt f
  checkArm f

end Zepto
