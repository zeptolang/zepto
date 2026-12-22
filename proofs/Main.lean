import Zepto.CheckX86
open Zepto

/-- The verdict on a function, and its steps: a dump for x86-64 has one more. -/
def parts (f : Fn) : Except String Unit × List (String × (Unit → Except String Unit)) :=
  if f.place2.isEmpty then (checkFn f, [("optimizer", fun _ => checkOpt f), ("machine code", fun _ => checkArm f)])
  else (checkX86 f, [("optimizer", fun _ => checkOpt f), ("tidy", fun _ => checkTidy f), ("machine code", fun _ => checkCode f)])

def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let mut tries := 0
  for path in args do
    let text ← IO.FS.readFile path
    match parseDump text with
    | .error m => IO.println s!"{path}: {m}"; bad := bad + 1
    | .ok fs =>
      for f in fs do
        if f.hasTry then tries := tries + 1
        n := n + 1
        -- the verdict is that of `checkFn` or `checkX86`, which the theorems are about; the steps one by one only say more about a refusal
        let (all, steps) := parts f
        if let .error m := all then
          bad := bad + 1
          let said := steps.filterMap fun (step, r) => match r () with
            | .error m => some s!"{step}: {(m.take 1500).toString}"
            | .ok _ => none
          for m in if said.isEmpty then [m] else said do IO.println s!"{path}: {f.name}: {m}"
  IO.println s!"{n} functions, {bad} not accepted, {tries} with try"
  return if bad = 0 then 0 else 1
