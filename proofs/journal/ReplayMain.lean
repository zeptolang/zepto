import Replay
open Journal

/-- Reads a trace of `tie/drive.c` from the standard input. Exit code 1: the model and the C code differ, or something is wrong
in a state of the model with all fixes that has no failed fsync behind it. -/
def main : IO UInt32 := do
  let input ← IO.getStdin
  let first := (← input.getLine).trimAscii.toString
  let fx := if first == "variant fixed" then fixed else today
  let mut run : Run := {}
  let mut (runs, events, sysCalls, no) := (0, 0, 0, 0)
  let mut failed : Std.TreeMap String Nat := {}
  let mut steps : Std.TreeMap String Nat := {}
  let mut wrong : Std.TreeMap String (Nat × String) := {}
  repeat
    let l := (← input.getLine).dropEndWhile (· == '\n') |>.toString
    if l == "end" then break
    match l.splitOn "\t" with
    | [head, tables] =>
      let [_, seed, ordered] := head.splitOn " " | IO.println s!"DIFFERENT: {l}"; return 1
      runs := runs + 1; no := 0
      run := { seed, ordered := ordered == "1", texts := {([], tables)} }
    | what :: e =>
      let what := what.splitOn " "
      events := events + 1; no := no + 1
      if e.length != 8 then IO.println s!"DIFFERENT, run {run.seed}, event {no}: a line of {e.length} parts: {l}"; return 1
      match run.step fx what e.toArray with
      | .error m =>
        IO.println s!"DIFFERENT, run {run.seed}, event {no} ({" ".intercalate what}): {m}\n    {l.replace "\t" " | "}\n    before it: {run.s.j.text} | {run.s.disk.main.text}"
        return 1
      | .ok r =>
        for b in r.found.drop run.found.length do wrong := wrong.alter b fun x => some (((x.map (·.1)).getD 0) + 1, (x.map (·.2)).getD s!"run {r.seed}, event {no}")
        run := r
        steps := steps.alter (what.head!) fun n => some (n.getD 0 + 1)
        if e[1]! == "killed" || e[1]! == "exit" then steps := steps.alter e[1]! fun n => some (n.getD 0 + 1)
        for c in (if e[0]! == "" then [] else e[0]!.splitOn ",") do
          sysCalls := sysCalls + 1
          if c.endsWith "-" || c.endsWith "/" then failed := failed.alter ((c.splitOn " ").head!.takeWhile Char.isAlpha).toString fun n => some (n.getD 0 + 1)
    | [] => IO.println "DIFFERENT: the trace stops before its end"; return 1
  let list (m : Std.TreeMap String Nat) := ", ".intercalate (m.toList.map fun (k, n) => s!"{n} {k}")
  IO.println s!"{first}: {runs} runs, {events} events ({list steps}), {sysCalls} system calls, failed: {list failed}; no difference"
  for (k, n, at_) in wrong do IO.println s!"    {n} times {k} (first: {at_})"
  -- only what follows from an fsync that failed is allowed
  let allowed (k : String) := fx == today || k.startsWith "DOUBT" || (k.splitOn ", after").length > 1
  if wrong.toList.any (!allowed ·.1) then IO.println "NOT ALLOWED with the fixes"; return 1
  return 0
