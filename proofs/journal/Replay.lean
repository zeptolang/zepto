import Small
/-!
# The real journal.c against the model

`tie/drive.c` plays random runs of the C code on a simulated disk and writes one line per step. Here the model runs with the
same choices: its code has to ask for the same system calls in the same order, and afterwards the variables, the disk, the
returned number, the answers and the tables have to be the same. `Small.bad` looks at every state besides.
-/
namespace Journal

def Sys.text : Sys Nat → String
  | .write t => s!"write {t}" | .cut n => s!"cut {n}" | .sync => "sync" | .newOpen => "newOpen" | .newWrite _ => "newWrite"
  | .newSync => "newSync" | .newDrop => "newDrop" | .rename => "rename" | .dirSync => "dirSync" | .reopen => "reopen"

/-- Lines as the C side can see them: pieces that stand side by side are one. -/
def cellsText : List (Cell Nat) → List String
  | [] => []
  | .line t :: r => toString t :: cellsText r
  | .half :: r => match cellsText r with | "h" :: r => "h" :: r | "b" :: r => "b" :: r | r => "h" :: r
  | .bad :: r => "b" :: cellsText r

def FOp.text : FOp Nat → String
  | .app (.line t) => s!"+{t}" | .app .half => "+h" | .app .bad => "+b" | .cut n => s!"-{n}"

def File.text (f : File Nat) : String :=
  let b (x : Bool) := if x then "1" else "0"
  ";".intercalate [",".intercalate (cellsText f.cells), ",".intercalate (cellsText f.base), ",".intercalate (f.pend.map FOp.text), b f.lies, b f.safe]

def J.text (j : J Nat) : String :=
  s!"{j.size} {j.seq} {j.done} {j.doneSize} {j.lostFrom} {j.lostTo} {if j.broken then 1 else 0} {j.losses} {j.kept.length} {if j.keptLost then 1 else 0}"

def result (w : String) : Option Res :=
  if w.endsWith "+" then some .ok else if w.endsWith "-" then some (.no false) else if w.endsWith "/" then some (.no true) else none

/-- The system calls of the trace beside those of the model: `!` stands for a kill before the call. What the code returns. -/
def follow (killed : Bool) (show' : α → String) : Code Nat α → Disk Nat → List String → Except String String
  | .ret a, _, [] => .ok (show' a)
  | .sys s _, _, [] => if killed then .ok "killed" else .error s!"the model calls {s.text}, the C code nothing more"
  | .ret _, _, w :: _ => .error s!"the model calls nothing more, the C code {w}"
  | .sys s k, d, w :: ws =>
    if w == s.text ++ "!" then .ok "killed" else
    match result w with
    | some r => if (w.dropEnd 1).toString != s.text then .error s!"the model calls {s.text}, the C code {w}"
      else follow killed show' (k (r == .ok)) (s.on d r) ws
    | none => .error s!"the model calls {s.text}, the C code {w}"

structure Run where
  seed : String := ""
  ordered : Bool := true
  s : S Nat := init
  /-- the text of the tables after these changes -/
  texts : Std.HashMap (List Nat) String := {}
  /-- which of `causes` have happened, in their order -/
  why : List Nat := []
  /-- changes that were in doubt when the program ended -/
  doubt : List Nat := []
  found : List String := []

/-- What a violation is put down to. After the first two nothing is promised, not even with all fixes: they are what `Repaired`
(Model.lean) excludes. -/
def causes := #["the program ended between a failed fsync and its repair", "a start ended itself because its fsync failed",
  "an fsync failed in tx_commit while other lines waited", "the old file came back", "a start without fsync",
  "a cut that no fsync has made last"]

/-- One step in both; `e`: calls, end, variables, file, old file, answers, tables before and now. -/
def Run.step (fx : Fixes) (r : Run) (what : List String) (e : Array String) : Except String Run := do
  let s := r.s
  let same (name model c : String) : Except String Unit := if model == c then .ok () else .error s!"{name}: the model has {model}, the C code {c}"
  let calls := if e[0]! == "" then [] else e[0]!.splitOn ","
  let rs := calls.filterMap result
  let go {α} (c : Code Nat α) (show' : α → String) := follow (e[1]! == "killed") show' c s.disk calls
  let h := s.mem.getD []
  let mut texts := r.texts
  let mut inWrite := false -- killed in the middle of writing what is kept, where nothing else would have followed in `tx_commit`: that is this step and a kill
  let (a, ends) ← match what with
    | ["commit", t] =>
      texts := texts.insert (h ++ [t.toNat!]) e[6]!
      -- which way the C code went is seen from its calls: the theorems hold for each
      let way : Way := if calls.any (fun c => (c.dropEnd 1).toString == s!"write {t}") then .direct else if calls.any (·.startsWith "write") then .flush else .keep
      let ends ← go (journalWrite fx s.j t.toNat! way) (toString ·.2)
      inWrite := e[1]! == "killed" && ends == "-2" && way == .flush && (calls.getLast?.getD "").endsWith "/"
      pure (Act.commit t.toNat! way rs, if inWrite then "killed" else ends)
    | ["compact"] => pure (.compact rs, ← go (Journal.compact fx s.j h) fun j => if j.isSome then "ok" else "exit")
    | ["sync"] => pure (.sync rs, ← go (dataSync fx s.j) (toString ·.2))
    | ["read"] => pure (.read, "ok")
    | ["kill"] => pure (.kill, "ok")
    | [w] => if w != "start" && w != "startNew" then throw "no such step" else match read s.disk.main.cells with
      | some l =>
        let c := if w == "start" then dataOpen fx l.length else dataOpenNew fx (s.disk.main.start ++ l)
        pure (if w == "start" then .start rs else .startNew rs, ← go c fun j => if j.isSome then "ok" else "exit")
      | none => do same "end" "exit" e[1]!; same "calls" "" e[0]!; same "file" s.disk.main.text e[3]!; return r
    | ["power", f, o] => pure (.power (f.toList.map fun c => if c == 'd' then .done else if c == 't' then .torn else .bad) o.toNat!, "ok")
    | _ => throw "no such step"
  same "end" ends e[1]!
  let some s' := (Journal.step fx s a).bind (fun s => if inWrite then Journal.step fx s .kill else some s) | throw "the model does not accept the step"
  same "variables" (if s'.mem.isSome then s'.j.text else "-") e[2]!
  same "file" s'.disk.main.text e[3]!
  same "old files" (if s'.disk.old.isEmpty then "-" else " ".intercalate (s'.disk.old.map File.text)) e[4]!
  if what == ["sync"] && s'.mem.isSome then
    let lost (w : Wait Nat) := ends == "-1" && s'.j.lostFrom < w.no && w.no ≤ s'.j.lostTo
    same "answers" (",".intercalate (s.waiting.map fun w => s!"{w.no}{if lost w then "-" else "+"}")) e[5]!
    if s'.told != s.told ++ (s.waiting.filter (!lost ·)).map (·.seen) then throw "answers: not as the model tells them"
  match s'.mem with
  | none => same "tables" "-" e[7]!
  | some h => match texts[h]? with
    | some t => same s!"tables after the changes {h}" t e[7]!
    | none => throw s!"tables: the model has the changes {h}, which never were together"
  -- what is wrong, also if both agree; each kind once in a run
  let ended := s'.mem.isNone
  let starts := what.head!.startsWith "start"
  let why := [ended && s'.disk.main.lies && !starts, ended && s'.disk.main.lies && starts,
    what.head! == "commit" && calls.contains "sync-" && s.j.done < s.j.seq, what.head! == "power" && what.getLast! != "0",
    what == ["start"] && !ended && !s'.disk.main.pend.isEmpty && !fx.openSyncs, !fx.cutSyncs]
  let why := (r.why ++ (why.zipIdx.filter (·.1)).map (·.2)).mergeSort
  let doubt := if ended && s.mem.isSome then s.doubt ++ r.doubt else r.doubt
  let kinds := [{ s' with refused := [] }, { s' with told := [] }].filterMap fun s =>
    (bad { ordered := r.ordered } (s, {})).map fun b => (b.splitOn ":").head!
  let kinds := if (s'.mem.getD []).any doubt.contains then "DOUBT" :: kinds else kinds
  let new := kinds.eraseDups.filter fun k => !r.found.any (·.startsWith k)
  let cause (k : String) := match why.find? fun i => if k == "LOST" then i < 5 else k == "BACK" && (i < 2 || i == 5) with
    | some i => causes[i]! | none => "for no known reason"
  let say (k : String) := if k == "DOUBT" then "DOUBT, lost while the disk was in doubt, and there after a kill or power loss"
    else s!"{k}, {cause k}"
  return { r with s := s', texts, why, doubt, found := r.found ++ new.map say }

end Journal
