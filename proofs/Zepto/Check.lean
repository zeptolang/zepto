import Zepto.Gen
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
def liveAt (S : Prog) (live : Array (HashSet Nat)) (k p : Nat) : List Nat := Id.run do
  let b := S.blocks[k]!
  let next : List Nat := match b.exit with | .jmp t => [t] | .br _ t e => [t, e] | _ => []
  let mut out : HashSet Nat := {}
  for t in next do out := out.insertMany live[t]!
  for o in b.ops.drop p do out := out.insertMany (match o with
    | .set _ e => e.regs
    | .store _ a v => a.regs ++ v.regs
    | .guard c _ args _ => c.regs ++ args.flatMap Term.regs
    | .call _ args _ _ => args.flatMap Term.regs)
  return (out.insertMany (match b.exit with | .br c _ _ => c.regs | .ret vs => vs.flatMap Term.regs | _ => [])).toList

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
  if f.place.size ≠ S.blocks.size || f.place[0]? ≠ some 0 then throw "no places for the blocks"
  let places := placesOf S T f.place
  let one := oneDefs f.before f.params
  let oneT := oneDefs f.after f.params
  let ls := liveIn f.before
  let lt := liveIn f.after
  let entry := (lt[0]!.toList ++ f.params).map fun p => (p, Term.reg p)  -- both start from the same registers
  let cs ← findCuts S T places (fun j => match places[j]! with | some (k, 0) => ls[k]!.toList | some (k, p) => liveAt S ls k p | none => []) (fun j => lt[j]!.toList) one oneT f.before.float.size 0 entry
  checkAll S T cs

end Zepto
