import Zepto.Gen
/-! What `zcheck` does with one function. -/
namespace Zepto
open Std (HashMap)

/-- All cut points hold, and the first one claims no more than `entryRel`. -/
def checkAll (S T : Prog) (cs : Cuts) : Except String Unit := do
  for h : j in [0:cs.size] do
    match cs[j] with
    | some c => match checkCut S T cs j c with
      | .ok _ => pure ()
      | .error m => throw s!"cut {j}: {m}"
    | none => pure ()

/-- Step 1: the instructions before `optimize` and after it mean the same. -/
def checkOpt (f : Fn) : Except String Unit := do
  let S ← f.before.prog false []
  let T ← f.after.prog false []
  -- the blocks of the source that begin somewhere in the target: without fuse_map_updates block k is block k
  let places : Array (Option (Nat × Nat)) ← if S.blocks.size = T.blocks.size then .ok ((Array.range S.blocks.size).map fun k => some (k, 0))
    else .error "blocks differ"
  let one := oneDefs f.before f.params
  let oneT := oneDefs f.after f.params
  let ls := liveIn f.before
  let lt := liveIn f.after
  let entry := (lt[0]!.toList ++ f.params).map fun p => (p, Term.reg p)  -- both start from the same registers
  let cs ← findCuts S T places (fun j => ls[j]!.toList) (fun j => lt[j]!.toList) one oneT f.before.float.size 0 entry
  checkAll S T cs

end Zepto
