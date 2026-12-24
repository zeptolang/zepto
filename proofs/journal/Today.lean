import Theorems
/-!
# What today's code does not keep

Each run switches off one of the four fixes and ends in a state in which a promise is broken, so each fix is needed. All of
them are possible with today's `journal.c` (the C code is made to do them by `tie/`), and `fetch.c` for the last.
-/
namespace Journal

/-- A run, step by step. -/
def play (fx : Fixes) (s : S Nat) : List (Act Nat) → Option (S Nat)
  | [] => some s
  | a :: as => (step fx s a).bind (play fx · as)

theorem play_reach {fx : Fixes} {s s' : S Nat} {as : List (Act Nat)} (h : Reach fx (fun _ _ => True) s) (hp : play fx s as = some s') :
    Reach fx (fun _ _ => True) s' := by
  induction as generalizing s with
  | nil => simp only [play, Option.some.injEq] at hp; exact hp ▸ h
  | cons a as ih =>
    simp only [play, Option.bind_eq_some_iff] at hp
    obtain ⟨s₁, h1, h2⟩ := hp
    exact ih (.step a h trivial h1) h2

/-- Somebody was told of a change that the tables do not have. -/
def Lost (fx : Fixes) : Prop := ∃ (s : S Nat) (m : List Nat), Reach fx (fun _ _ => True) s ∧ s.mem = some m ∧ ∃ t : List Nat, t ∈ s.told ∧ ¬ t <+: m
/-- A change is there whose request was told that it did not happen. -/
def Back (fx : Fixes) : Prop := ∃ (s : S Nat) (m : List Nat), Reach fx (fun _ _ => True) s ∧ s.mem = some m ∧ ∃ t, t ∈ s.refused ∧ t ∈ m

theorem lost {fx : Fixes} (as : List (Act Nat)) (m t : List Nat)
    (h : (play fx init as).any (fun s => s.mem = some m ∧ t ∈ s.told ∧ t.isPrefixOf m = false) = true) : Lost fx := by
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp h
  simp only [decide_eq_true_eq] at h2
  exact ⟨s, m, play_reach .init h1, h2.1, t, h2.2.1, fun hp => by have := List.isPrefixOf_iff_prefix.mpr hp; simp [h2.2.2] at this⟩

theorem back {fx : Fixes} (as : List (Act Nat)) (m : List Nat) (t : Nat)
    (h : (play fx init as).any (fun s => s.mem = some m ∧ t ∈ s.refused ∧ t ∈ m) = true) : Back fx := by
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp h
  simp only [decide_eq_true_eq] at h2
  exact ⟨s, m, play_reach .init h1, h2.1, t, h2.2⟩

/-- The first start in an empty folder, all calls succeed. -/
def first : Act Nat := .startNew [.ok, .ok, .ok, .ok, .ok, .ok, .ok, .ok]

/-- The start does not make last what it has read: a line, kill -9 before its fsync, a new start, a reader, a power loss. -/
theorem without_openSyncs : Lost { fixed with openSyncs := false } :=
  lost ([first, .commit 1 .direct [.ok], .kill, .start [.ok], .read, .sync [], .power [] 0, .start [.ok]]) ([]) ([1]) (by decide)

/-- The cut after a failed fsync is not made last: a line, its fsync fails, 500, a power loss. -/
theorem without_cutSyncs : Back { fixed with cutSyncs := false } :=
  back ([first, .commit 1 .keep [], .sync [.ok, .no false, .ok], .power [.done] 0, .start [.ok, .ok, .ok]]) ([1]) (1) (by decide)

/-- An fsync that fails for one line is not reported to the others: a line; a write that fails and cannot be cut off; one more line, whose
own fsync fails; the fsync of the turn, which says "stored"; a power loss. -/
theorem without_cutSyncs' : Lost { fixed with cutSyncs := false } :=
  lost ([first, .commit 1 .keep [], .commit 2 .direct [.ok, .no true, .no false], .commit 3 .keep [.ok, .ok, .no false, .ok], .sync [.ok], .power [] 0, .start [.ok, .ok, .ok]])
    ([]) ([1]) (by decide)

/-- The fsync of the folder fails after the file was written anew, and nobody says so: a power loss brings the old file back. -/
theorem without_dirSyncs : Lost { fixed with dirSyncs := false } :=
  lost ([first, .commit 1 .keep [], .compact [.ok, .ok, .ok, .ok, .no false, .ok], .sync [], .power [] 1, .start [.ok, .ok, .ok]])
    ([]) ([1]) (by decide)

/-- `fetch` on a connection that is open already writes before the fsync of the turn. -/
theorem without_fetchWaits : Lost { fixed with fetchWaits := false } :=
  lost ([first, .commit 1 .keep [], .fetch, .power [] 0, .start [.ok, .ok, .ok]]) ([]) ([1]) (by decide)

/-- The assumption `Repaired` is needed as well: killed between a failed fsync and the cut, on a system that forgets that the lines are not
stored (Linux): the next start believes its own fsync. -/
theorem without_repaired : Lost fixed :=
  lost [first, .commit 1 .keep [], .sync [.ok, .no false], .start [.ok, .ok, .ok], .read, .sync [], .power [] 0, .start [.ok, .ok, .ok]] [] [1] (by decide)

/-- The same without a kill at the wrong moment: killed with a line that waits for its fsync; the fsync of the next start fails, the program
ends itself, a service manager starts it again. -/
theorem without_repaired' : Lost fixed :=
  lost [first, .commit 1 .direct [.ok], .kill, .start [.ok, .no false], .start [.ok, .ok, .ok], .read, .sync [], .power [] 0, .start [.ok, .ok, .ok]] [] [1] (by decide)

/-- And as long as the disk is bad: the cut behind the failed fsync fails, too, and the program is killed before a later one works. -/
theorem without_repaired'' : Lost fixed :=
  lost [first, .commit 1 .keep [], .sync [.ok, .no false, .no false], .kill, .start [.ok, .ok, .ok], .read, .sync [], .power [] 0, .start [.ok, .ok, .ok]] [] [1] (by decide)

/-- And `FrontToBack` for `starts_again`: if a later write of the file reaches the disk without the one before it, the program does not start. Nothing
is lost then, but somebody has to repair the file. -/
theorem out_of_order : ∃ s : S Nat, Reach fixed (fun _ _ => True) s ∧ s.mem = none ∧ read s.disk.main.cells = none := by
  have : (play fixed init [first, .commit 1 .direct [.ok], .commit 2 .direct [.ok], .power [.torn, .done] 0]).any (fun s => s.mem = none ∧ read s.disk.main.cells = none) = true := by decide
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp this
  exact ⟨s, play_reach .init h1, of_decide_eq_true h2⟩

/-- `Repaired` and `FrontToBack`, computed for one step. -/
def fair (s : S Nat) (a : Act Nat) : Bool :=
  (match step fixed s a with | some s' => s'.mem.isSome || !s'.disk.main.lies | none => true) && (match a with | .power fs _ => inOrder fs | _ => true)

theorem fair_ok {s : S Nat} {a : Act Nat} (h : fair s a = true) : Repaired fixed s a ∧ FrontToBack a := by
  simp only [fair, Bool.and_eq_true] at h
  refine ⟨fun s' hs hm => ?_, fun fs o ha => by subst ha; exact h.2⟩
  have := h.1
  rw [hs] at this
  simpa [hm] using this

def playFair (s : S Nat) : List (Act Nat) → Option (S Nat)
  | [] => some s
  | a :: as => if fair s a then (step fixed s a).bind (playFair · as) else none

theorem playFair_reach {s s' : S Nat} {as : List (Act Nat)} (h : RunInOrder s) (hp : playFair s as = some s') : RunInOrder s' := by
  induction as generalizing s with
  | nil => simp only [playFair, Option.some.injEq] at hp; exact hp ▸ h
  | cons a as ih =>
    simp only [playFair] at hp
    split at hp
    · rename_i hf
      obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.mp hp
      exact ih (.step a h (fair_ok hf) h1) h2
    · simp at hp

/-- The theorems are not about nothing: a stored change; two of one turn whose fsync fails, and the fsync after the cut too (both requests are
told so, 500); a change that comes when the disk works again; the file is written anew, with the line that is still kept, and the program killed between the
rename and the fsync of the folder; the power fails, the old file comes back; a new start, one more change, an answer.
At the end the tables hold what was told, in its order, and nothing that was refused. -/
theorem something_happens : ∃ s : S Nat, RunInOrder s ∧ s.mem = some [1, 5] ∧ s.told = [[1], [1, 5]] ∧ s.refused = [2, 3] := by
  have : (playFair init [first, .commit 1 .keep [], .sync [.ok, .ok], .commit 2 .keep [], .commit 3 .keep [], .sync [.ok, .ok, .no false, .ok, .no false], .commit 4 .keep [.ok, .ok],
      .compact [.ok, .ok, .ok, .ok], .power [] 1, .start [.ok, .ok, .ok], .commit 5 .keep [], .sync [.ok, .ok]]).any
      (fun s => s.mem = some [1, 5] ∧ s.told = [[1], [1, 5]] ∧ s.refused = [2, 3]) = true := by decide
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp this
  exact ⟨s, playFair_reach .init h1, of_decide_eq_true h2⟩

/-- A turn with three changes whose one write ends in the middle of the second line: the first one is in the file already, and nevertheless all three requests
hear that nothing happened, and nothing did, also after a power loss. An answer of a request that came before them has left. -/
theorem short_write : ∃ s : S Nat, RunInOrder s ∧ s.mem = some [1, 5] ∧ s.told = [[1], [1], [1, 5]] ∧ s.refused = [2, 3, 4] := by
  have : (playFair init [first, .commit 1 .keep [], .sync [.ok, .ok], .read, .commit 2 .keep [], .commit 3 .keep [], .commit 4 .keep [], .sync [.ok, .no true, .ok, .ok],
      .power [] 0, .start [.ok, .ok, .ok], .commit 5 .keep [], .sync [.ok, .ok]]).any
      (fun s => s.mem = some [1, 5] ∧ s.told = [[1], [1], [1, 5]] ∧ s.refused = [2, 3, 4]) = true := by decide
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp this
  exact ⟨s, playFair_reach .init h1, of_decide_eq_true h2⟩

/-- `kill -9` in the middle of that write: the lines that had reached the file are there after the next start, though nobody was told of them. So a request
whose connection ends without an answer may have happened. -/
theorem killed_in_the_write : ∃ s : S Nat, RunInOrder s ∧ s.mem = some [1, 2] ∧ s.told = [[1]] ∧ s.refused = [] := by
  have : (playFair init [first, .commit 1 .keep [], .sync [.ok, .ok], .commit 2 .keep [], .commit 3 .keep [], .sync [.ok, .no true], .start [.ok, .ok, .ok]]).any
      (fun s => s.mem = some [1, 2] ∧ s.told = [[1]] ∧ s.refused = []) = true := by decide
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp this
  exact ⟨s, playFair_reach .init h1, of_decide_eq_true h2⟩

end Journal

#print axioms Journal.without_openSyncs
#print axioms Journal.without_cutSyncs
#print axioms Journal.without_cutSyncs'
#print axioms Journal.without_dirSyncs
#print axioms Journal.without_fetchWaits
#print axioms Journal.without_repaired
#print axioms Journal.without_repaired'
#print axioms Journal.without_repaired''
#print axioms Journal.out_of_order
#print axioms Journal.something_happens
#print axioms Journal.short_write
#print axioms Journal.killed_in_the_write
