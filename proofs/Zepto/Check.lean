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
  if f.place.size ≠ f.before.blocks.size || f.place[0]? ≠ some 0 then throw "no places for the blocks"
  let entryT := f.after.blocks.size
  let places := (placesOf S T f.place).set! entryT (some (f.before.blocks.size, 0))
  let one := oneDefs f.before f.params
  let oneT := oneDefs f.after f.params
  let ls := liveIn f.before
  let lt := liveIn f.after
  let entry := (lt[0]!.toList ++ f.params).map fun p => (p, Term.reg p)  -- both start from the same registers
  let cs ← findCuts S T places (fun j => match places[j]! with | some (k, 0) => ls[k]!.toList | some (k, p) => if k < ls.size then liveAt S ls k p else [] | none => []) (fun j => (lt[j]?.getD {}).toList) one oneT f.before.float.size entryT entry
  checkAll S T cs

/-- Step 2: the machine code means what the instructions after `optimize` mean. A cut is a block of the IR; there every register of the IR
that is needed is in its home, and what the function must keep is where the prologue put it. -/
def checkArm (f : Fn) : Except String Unit := do
  let S ← f.after.prog true (keptLocs.map fun l => .reg (keptReg l))
  let (T, entryT) ← armProg f
  let n := f.after.blocks.size
  let live := liveIn f.after
  let home (r : Nat) : Nat :=
    let h := f.home[r]!
    if h < 0 then slotLoc (f.out + (-h - 1).toNat) else if f.after.float[r]! then 32 + h.toNat else h.toNat
  let saveAt := f.out + f.slots + f.frameWords
  let kept := keptLocs.map fun l => match f.saved.idxOf? l with
    | some k => (slotLoc (saveAt + k), Term.reg (keptReg l))
    | none => (l, Term.reg (keptReg l))
  let mut cuts : Cuts := Array.replicate T.blocks.size none
  for j in [0:n] do  -- of blocks that begin at the same word the last: those before it have no code
    cuts := cuts.set! f.at_[j]! (some { at_ := (j, 0), rel := kept ++ live[j]!.toList.map fun r => (home r, Term.reg r) })
  let params := (argLocs inLoc (f.params.map fun p => f.after.float[p]!)).zip (f.params.map Term.reg)
  -- a register that is read before it is written holds whatever its home holds
  let mut rel := params ++ keptLocs.map fun l => (l, Term.reg (keptReg l))
  let junk := live[0]!.toList.filter fun r => !f.params.contains r
  for r in junk do if (rel.lookup (home r)).isNone then rel := (home r, .reg r) :: rel
  let entry : Cut := { at_ := (n, 0), rel }
  cuts := cuts.set! entryT (some entry)
  if !junk.isEmpty then  -- that is, after the parameters went to their homes
    let es ← walk S T cuts.pos fuel false entry.start n 0 [] (.jmp 0) [] T.blocks[entryT]!.exit
    let facts := match es with
      | (_, y) :: _ => junk.filterMap fun r => match y.getT (home r) with | some t => if t = .reg r then none else some (r, t) | none => none
      | [] => []
    cuts := cuts.set! entryT (some { entry with facts })
  checkAll S T cuts

end Zepto
