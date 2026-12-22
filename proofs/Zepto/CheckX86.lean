import Zepto.Check
import Zepto.Statement
/-! What `zcheck` does with a function for x86-64: after `optimize` come `x86_tidy` and `x86_lower` (IR to IR), then the bytes. -/
namespace Zepto
open Std (HashMap HashSet)

/-- The blocks of P that its beginning can lead to. -/
def Prog.reached (p : Prog) : HashSet Nat := Id.run do
  let mut seen : HashSet Nat := HashSet.ofList [p.blocks.size - 1]
  let mut todo := [p.blocks.size - 1]
  for _ in [0:2 * p.blocks.size] do
    let j :: rest := todo | break
    todo := rest
    for t in p.blocks[j]!.exit.next do if !seen.contains t then seen := seen.insert t; todo := t :: todo
  return seen

/-- The claims for step 2. -/
def tidyCuts (f : Fn) (w : Pair) : Except String Cuts := do
  let (S, T) := (w.S, w.T)
  if f.place2.size ≠ f.after.blocks.size || f.place2[0]? ≠ some (some 0) then throw "no places for the blocks"
  let mut at_ : Array (Option (Nat × Nat)) := Array.replicate T.blocks.size none
  for h : k in [0:f.place2.size] do if let some j := f.place2[k] then at_ := at_.set! j (some (k, 0))
  let alive := S.reached
  let hs := (List.range S.blocks.size).filterMap fun k => if alive.contains k then match S.blocks[k]!.exit with | .enter _ _ _ h => some h | _ => none else none
  stepCuts f f.after f.tidy w at_ hs

/-- Step 2: the instructions after `optimize` and those that the code is made of mean the same. -/
def checkTidy (f : Fn) : Except String Unit := do
  let S ← f.after.prog true []
  let T ← f.tidy.prog true []
  checkStep S T none (tidyCuts f)

/-- Where the ways of the code of one instruction meet again: the place behind it in the source, the block, where its result is. -/
def x86Inner (f : Fn) (S T : Prog) : List ((Nat × Nat) × Nat × Nat × Nat) := Id.run do
  let mut preds : HashMap Nat Nat := {}
  for b in T.blocks do for t in b.exit.next do preds := preds.insert t (preds.getD t 0 + 1)
  let mut out := []
  let mut n := 0
  for h : k in [0:f.tidy.blocks.size] do
    let mut p := 0
    let mut whole := true  -- no rt_try_enter before it, behind which the block of the source has another number
    for x in f.tidy.blocks[k] do
      let lo := f.insAt[n]!
      let hi := f.insAt[n + 1]?.getD f.code.size
      n := n + 1
      if x.isEnter then whole := false
      p := p + (match x.ops false f.tidy.isFloat with | .ok l => l.length | _ => 0)
      let result := match x.op with | "sdiv" | "ftoi" => some 0 | "ffloor" | "fceil" => some 46 | "fmin" | "fmax" => some 47 | _ => none
      if let (some l, some d, true) := (result, x.dst, whole) then
        if let some j := ((List.range (hi - lo)).map (· + lo)).reverse.find? fun j => j > lo && preds.getD j 0 ≥ 2 then
          if p ≤ S.blocks[k]!.ops.length then out := ((k, p), j, l, d) :: out
  return out

def x86Cuts (f : Fn) (S T : Prog) (entryT : Nat) (sites : List (Nat × Nat)) : Except String Cuts :=
  let out := T.killed.countP fun l => l ≥ slotLoc 0
  let words := (f.saved.length + f.slots + f.frameWords + out + 1) / 2 * 2
  homeCuts f f.tidy S T entryT sites
    { kept := xKept, start := x86Start f, saved := fun l => (f.saved.idxOf? l).map fun k => slotLoc (words - 1 - k), inner := x86Inner f S T
      home := fun r =>
        let h := f.home[r]!
        if h < 0 then slotLoc (words - f.saved.length - (-h).toNat) else if f.tidy.float[r]! then 32 + h.toNat else h.toNat }

/-- Step 3: the machine code means what the instructions that it was made of mean. -/
def checkCode (f : Fn) : Except String Unit := do
  let P ← f.tidy.prog true []
  let S ← f.tidy.prog false (xKept.map fun l => .reg (keptReg l))
  if !bridge P S (xKept.map keptReg) then throw "the two readings of the instructions do not go together"
  let (T, entryT, sites) ← x86Prog f
  let cs ← x86Cuts f S T entryT sites
  accept S T cs entryT (x86Start f) none false true

/-- All steps for x86-64. -/
def checkX86 (f : Fn) : Except String Unit := do
  if !framesOk f then throw "a write beside the words of the frame"
  if !rootsOk f then throw "a value where the collector does not look"
  checkOpt f
  checkTidy f
  checkCode f

end Zepto
