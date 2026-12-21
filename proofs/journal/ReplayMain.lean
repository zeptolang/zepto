import Replay
open Journal

/-- Reads a trace of `tie/drive.c` from the standard input. Exit code 1: the model and the C code differ, or a promise is broken
for no known reason; with all fixes also for a reason that they should have taken away. -/
def main : IO UInt32 := do
  let input ← IO.getStdin
  let first := (← input.getLine).trimAscii.toString
  let fx := if first == "variant fixed" then fixed else today
  let mut run : Run := {}
  let mut (runs, events, sysCalls, no) := (0, 0, 0, 0)
  let mut (left, gaps) := (false, 0) -- runs that are not followed to their end
  let mut excused := 0 -- runs in which a program ended with a file that lies: nothing is promised after that
  let mut failed : Std.TreeMap String Nat := {}
  let mut steps : Std.TreeMap String Nat := {}
  let mut wrong : Std.TreeMap String (Nat × String) := {}
  repeat
    let l := (← input.getLine).dropEndWhile (· == '\n') |>.toString
    if l == "end" then break
    if l == "" then IO.println "DIFFERENT: the trace stops before its end"; return 1
    match l.splitOn "\t" with
    | [head, tables] =>
      let [_, seed, ordered] := head.splitOn " " | IO.println s!"DIFFERENT: {l}"; return 1
      runs := runs + 1; no := 0; left := false
      run := { seed, ordered := ordered == "1", texts := {([], tables)} }
    | what :: e =>
      let what := what.splitOn " "
      no := no + 1
      if e.length != 8 then IO.println s!"DIFFERENT, run {run.seed}, event {no}: a line of {e.length} parts: {l}"; return 1
      if left then continue
      match run.step fx what e.toArray with
      | .error "LIES" => left := true; gaps := gaps + 1
      | .error m =>
        IO.println s!"DIFFERENT, run {run.seed}, event {no} ({" ".intercalate what}): {m}"
        IO.println s!"    {l.replace "\t" " | "}\n    before it: {run.s.j.text} | {run.s.disk.main.text}"
        return 1
      | .ok r =>
        for b in r.found.drop run.found.length do
          wrong := wrong.alter b fun x => let (n, at_) := x.getD (0, s!"run {r.seed}, event {no}"); some (n + 1, at_)
        if r.why.any (· < 2) && !run.why.any (· < 2) then excused := excused + 1
        run := r
        events := events + 1
        steps := steps.alter (what.head!) fun n => some (n.getD 0 + 1)
        if e[1]! == "killed" || e[1]! == "exit" then steps := steps.alter e[1]! fun n => some (n.getD 0 + 1)
        for c in (if e[0]! == "" then [] else e[0]!.splitOn ",") do
          sysCalls := sysCalls + 1
          if c.endsWith "-" || c.endsWith "/" then
            failed := failed.alter (c.takeWhile Char.isAlpha).toString fun n => some (n.getD 0 + 1)
    | [] => pure ()
  let list (m : Std.TreeMap String Nat) := ", ".intercalate (m.toList.map fun (k, n) => s!"{n} {k}")
  IO.println s!"{first}: {runs} runs, {events} events ({list steps}), {sysCalls} system calls (failed: {list failed}), 0 differences"
  IO.println s!"    {excused} runs in which the program ended with a file that lies after a failed fsync; in the others nothing is excused"
  if gaps > 0 then IO.println s!"    {gaps} runs left at a cut after which the model takes a file for honest that still lies (Sys.on, .cut)"
  for (k, n, at_) in wrong do IO.println s!"    {n} times {k} (first: {at_})"
  let allowed (k : String) := k.startsWith "DOUBT" || (if fx == today then causes else causes.take 2).any (k.endsWith ·)
  if let some (k, _) := wrong.toList.find? (!allowed ·.1) then IO.println s!"NOT ALLOWED: {k}"; return 1
  return 0
