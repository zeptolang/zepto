import Zepto.CheckX86
open Zepto

/-- The verdict on a function, and its steps: a dump for x86-64 has one more. -/
def parts (f : Fn) : Except String Unit × List (String × (Unit → Except String Unit)) :=
  -- a step gets the lists for the collector from the one before it, and is not looked at if that is refused
  let after {α β} (a : Except String α) (g : α → Except String β) : Except String Unit := match a with | .ok l => (g l).map fun _ => () | .error _ => .ok ()
  if f.insAt.isEmpty then
    let opt := checkOpt f armRoots
    (checkFn f, [("optimizer", fun _ => opt.map fun _ => ()), ("tidy", fun _ => after opt (checkTidy f armRoots)),
      ("machine code", fun _ => after opt fun l => after (checkTidy f armRoots l) (checkArm f))])
  else
    let opt := checkOpt f xKept
    (checkX86 f, [("optimizer", fun _ => opt.map fun _ => ()), ("tidy", fun _ => after opt (checkTidy f xKept)),
      ("machine code", fun _ => after opt fun l => after (checkTidy f xKept l) (checkCode f))])

/-- For `tests/flips.py`: a change of one or two bits in the code of f that is accepted nevertheless, found in so many attempts; the random
numbers begin with x. Places that the linker fills in are left alone. Gives the word (for x86-64 the byte) and its new value. -/
def change (f : Fn) (tries x : Nat) : Option (Nat × Nat) := Id.run do
  let fixed (w : Nat) : Bool := f.rels.any fun r => if f.insAt.isEmpty then r.at_ = w else r.at_ ≤ w && w < r.at_ + 4
  let bits := if f.insAt.isEmpty then 32 else 8
  let mut x := x
  for _ in [0:tries] do
    x := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    let (w, b, b') := (x >>> 33 % f.code.size, x >>> 20 % bits, x >>> 26 % bits)
    if fixed w then continue
    let v := f.code[w]! ^^^ (1 <<< b) ^^^ (if x >>> 31 % 4 = 0 && b ≠ b' then 1 <<< b' else 0)
    if (parts { f with code := f.code.set! w v }).1.toBool then return some (w, v)
  return none

def main (args : List String) : IO UInt32 := do
  if let ["--flips", seed, tries, path] := args then
    let fs ← match parseDump (← IO.FS.readFile path) with | .ok fs => pure fs | .error m => IO.println m; return 1
    for f in fs, k in [0:fs.size] do
      if let some (w, v) := change f tries.toNat! (seed.toNat! * 1000003 + k) then IO.println s!"{f.name} {w} {v}"
    return 0
  let mut bad := 0
  let mut n := 0
  let mut tries := 0
  for path in args do
    let text ← IO.FS.readFile path
    match parseDump text with
    | .error m => IO.println s!"{path}: {m}"; bad := bad + 1
    | .ok fs =>
      if fs.isEmpty then IO.println s!"{path}: no function"; bad := bad + 1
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
          (← IO.getStdout).flush  -- should the next one take too long
  IO.println s!"{n} functions, {bad} not accepted, {tries} with try"
  return if bad = 0 ∧ n > 0 then 0 else 1
