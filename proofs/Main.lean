import Zepto.Check
open Zepto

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
        -- the verdict is that of `checkFn`, which `checkFn_sound` is about; the steps one by one only say more about a refusal
        if let .error m := checkFn f then
          bad := bad + 1
          let steps := [("optimizer", checkOpt f), ("machine code", checkArm f)].filterMap fun (step, r) => match r with
            | .error m => some s!"{step}: {(m.take 1500).toString}"
            | .ok _ => none
          for m in if steps.isEmpty then [m] else steps do IO.println s!"{path}: {f.name}: {m}"
  IO.println s!"{n} functions, {bad} not accepted, {tries} with try"
  return if bad = 0 then 0 else 1
