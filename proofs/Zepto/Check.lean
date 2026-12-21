import Zepto.Gen
import Zepto.Arm
/-! What `zcheck` does with one function. -/
namespace Zepto
open Std (HashMap HashSet)

/-- All cut points hold, and the first one claims no more than `entryRel`. -/
def checkAll (S T : Prog) (cs : Cuts) : Except String Unit := do
  for h : j in [0:cs.size] do
    match cs[j] with
    | some c => match checkCut S T cs j c with
      | .ok _ => pure ()
      | .error m => throw s!"cut {j}: {m}"
    | none => pure ()

/-- The registers that a program needs from operation p of block k on (or more), if `live` is what the blocks need. -/
def liveAt (S : Prog) (live : Array (HashSet Nat)) (k p : Nat) : List Nat :=
  let b := S.blocks[k]!
  if p = 0 then live[k]!.toList else
    (((HashSet.ofList b.exit.uses).insertMany (b.exit.next.flatMap fun t => live[t]!.toList)).insertMany ((b.ops.drop p).flatMap Op.uses)).toList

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

/-- Step 1: the instructions before `optimize` and after it mean the same. -/
def checkOpt (f : Fn) : Except String Unit := do
  let S ← f.before.prog false []
  let T ← f.after.prog false []
  if f.place.size ≠ f.before.blocks.size || f.place[0]? ≠ some 0 then throw "no places for the blocks"
  let entryT := T.blocks.size - 1
  let mut places := (placesOf S T f.place).set! entryT (some (S.blocks.size - 1, 0))
  for (h, h') in S.handlers.zip T.handlers do places := places.set! h' (some (h, 0))
  let one := oneDefs f.before f.params
  let oneT := oneDefs f.after f.params
  let ls := liveIn S
  let lt := liveIn T
  -- in a try the blocks that catch may need more: it does no harm to look at too much
  let more := (S.handlers.flatMap fun h => ls[h]!.toList) ++ T.handlers.flatMap fun h => lt[h]!.toList
  let with_ (l : List Nat) : List Nat := if more.isEmpty then l else ((HashSet.ofList l).insertMany more).toList
  let entry := (lt[0]!.toList ++ f.params).map fun p => (p, Term.reg p)  -- both start from the same registers
  let cs ← findCuts S T places (fun j => match places[j]! with | some (k, p) => with_ (liveAt S ls k p) | none => []) (fun j => with_ lt[j]!.toList)
    one oneT f.before.float.size entryT entry
  checkAll S T cs

/-- Step 2: the machine code means what the instructions after `optimize` mean. A cut is a block of the IR; there every register of the IR
that is needed is in its home, and what the function must keep is where the prologue put it. In a try, what the block that catches needs is
where it will find it: in the frame, or among the registers that `rt_try_enter` kept. -/
def checkArm (f : Fn) : Except String Unit := do
  let S ← f.after.prog true (keptLocs.map fun l => .reg (keptReg l))
  let (T, entryT, sites) ← armProg f
  let n := f.after.blocks.size
  let live := liveIn S
  let home (r : Nat) : Nat :=
    let h := f.home[r]!
    if h < 0 then slotLoc (f.out + (-h - 1).toNat) else if f.after.float[r]! then 32 + h.toNat else h.toNat
  let saveAt := f.out + f.slots + f.frameWords
  -- a value in a register that calls keep, or in the frame; `at_`: where the kept registers are
  let kept (at_ : Nat → Nat) : List (Nat × Term) := keptLocs.map fun l => match f.saved.idxOf? l with
    | some k => (slotLoc (saveAt + k), Term.reg (keptReg l))
    | none => (at_ l, Term.reg (keptReg l))
  -- the address of a try in the frame, assigned once, is known wherever it is needed
  let frames := (oneDefs f.after f.params).filter fun _ t => match t with | .sym s _ => s = frameSym | _ => false
  let homes (at_ : Nat → Nat) (k : Nat) : List (Nat × Term) :=
    (live[k]!.toList.filter (· < f.home.size)).map fun r => (at_ (home r), frames[r]?.getD (.reg r))
  let factsAt (k : Nat) : List (Nat × Term) := live[k]!.toList.filterMap fun r => frames[r]?.map fun t => (r, t)
  let snap (site l : Nat) : Nat := if keptLocs.contains l then snapLoc site l else l
  let place (j : Nat) : Option (Nat × Option Nat) :=  -- of a block of the target: the block of the source, and the site of a block that catches
    match (sites.zip S.handlers).find? fun ((h, _), _) => h = j with
    | some ((_, site), k) => some (k, some site)
    | none => none
  let mut cuts : Cuts := Array.replicate T.blocks.size none
  for j in [0:n] do cuts := cuts.set! f.at_[j]! (some { at_ := (j, 0) })  -- of blocks that begin at the same word the last: those before it have no code
  for ((h, _), k) in sites.zip S.handlers do cuts := cuts.set! h (some { at_ := (k, 0), catches := true })
  let mut rel := (argLocs inLoc (f.params.map fun p => f.after.float[p]!)).zip (f.params.map Term.reg) ++ keptLocs.map fun l => (l, Term.reg (keptReg l))
  -- a register that is read before it is written holds whatever its home holds
  let junk := live[0]!.toList.filter fun r => r < f.home.size && !f.params.contains r
  for r in junk do if (rel.lookup (home r)).isNone then rel := (home r, .reg r) :: rel
  let entry : Cut := { at_ := (S.blocks.size - 1, 0), rel }
  cuts := cuts.set! entryT (some entry)
  let go (cuts : Cuts) (j : Nat) (c : Cut) : Except String (List (Nat × Sym)) :=
    walk S T cuts.pos fuel false c.start c.at_.1 0 S.blocks[c.at_.1]!.ops S.blocks[c.at_.1]!.exit T.blocks[j]!.ops T.blocks[j]!.exit
  if !junk.isEmpty then  -- that is, after the parameters went to their homes
    if let (_, y) :: _ ← go cuts entryT entry then
      let facts := junk.filterMap fun r => match y.getT (home r) with | some t => if t = .reg r then none else some (r, t) | none => none
      cuts := cuts.set! entryT (some { entry with facts })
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
        let own := match place k with
          | some (_, some site) => kept (snap site) ++ homes (snap site) d.at_.1 ++ [(excLoc, .reg excLoc)]
          | _ => kept id ++ homes id d.at_.1
        let outer := y.tries.flatMap fun (_, h) => match place h with
          | some (k', some site) => kept (snap site) ++ homes (snap site) k'
          | _ => []
        seen := seen.insert k
        todo := k :: todo
        cuts := cuts.set! k (some { d with facts := factsAt d.at_.1, rel := own ++ outer, tries := y.tries })
  checkAll S T (cuts.mapIdx fun j c => if seen.contains j then c else none)

end Zepto
