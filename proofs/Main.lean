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
        let mut ok := true
        for (step, r) in [("optimizer", checkOpt f), ("machine code", checkArm f)] do
          if let .error m := r then IO.println s!"{path}: {f.name}: {step}: {(m.take 1500).toString}"; ok := false
        if !ok then bad := bad + 1
  IO.println s!"{n} functions, {bad} not accepted, {tries} with try"
  return if bad = 0 then 0 else 1
