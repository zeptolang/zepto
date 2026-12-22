import Zepto.Check
import Zepto.Statement
/-! What `zcheck` does with a function for x86-64: after `optimize` come `tidy` and `x86_lower` (IR to IR), then the bytes. -/
namespace Zepto
open Std (HashMap HashSet)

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

def x86Homes (f : Fn) (T S : Prog) : Homes :=
  let out := T.killed.countP fun l => l ≥ slotLoc 0
  let words := (f.saved.length + f.slots + f.frameWords + out + 1) / 2 * 2
  { kept := xKept, start := x86Start f, saved := fun l => (f.saved.idxOf? l).map fun k => slotLoc (words - 1 - k), inner := x86Inner f S T
    home := fun r =>
      let h := f.home[r]!
      if h < 0 then slotLoc (words - f.saved.length - (-h).toNat) else if f.tidy.float[r]! then 32 + h.toNat else h.toNat }

/-- Step 3: the machine code means what the instructions that it was made of mean. -/
def checkCode (f : Fn) (l : Lists) : Except String Unit := do
  let (T, entryT, sites) ← x86Prog f
  checkMachine f f.tidy l T entryT sites xKept xKept (x86Start f) (x86Homes f T) true

/-- All steps for x86-64. -/
def checkX86 (f : Fn) : Except String Unit := do
  if !framesOk f then throw "a write beside the words of the frame"
  checkCode f (← checkTidy f xKept (← checkOpt f xKept))

end Zepto
