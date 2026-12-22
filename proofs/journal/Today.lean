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

/-- The start does not make last what it has read: a line, kill -9 before its fsync, a new start, a reader, a power loss. -/
theorem without_openSyncs : Lost { fixed with openSyncs := false } :=
  lost ([.commit 1 [.ok], .kill, .start [.ok], .read, .sync [], .power [] false, .start [.ok]]) ([]) ([1]) (by decide)

/-- The cut after a failed fsync is not made last: a line, its fsync fails, 500, a power loss. -/
theorem without_cutSyncs : Back { fixed with cutSyncs := false } :=
  back ([.commit 1 [.ok], .sync [.no false, .ok], .power [.done] false, .start [.ok, .ok, .ok]]) ([1]) (1) (by decide)

/-- An fsync that fails for one line is not reported to the others: a line; a write that fails and cannot be cut off; one more line, whose
own fsync fails; the fsync of the turn, which says "stored"; a power loss. -/
theorem without_cutSyncs' : Lost { fixed with cutSyncs := false } :=
  lost ([.commit 1 [.ok], .commit 2 [.no true, .no false], .commit 3 [.ok, .ok, .no false, .ok], .sync [.ok], .power [] false, .start [.ok, .ok, .ok]])
    ([]) ([1]) (by decide)

/-- The fsync of the folder fails after the file was written anew, and nobody says so: a power loss brings the old file back. -/
theorem without_dirSyncs : Lost { fixed with dirSyncs := false } :=
  lost ([.commit 1 [.ok], .compact [.ok, .ok, .ok, .ok, .no false, .ok], .sync [], .power [] true, .start [.ok, .ok, .ok]])
    ([]) ([1]) (by decide)

/-- `fetch` on a connection that is open already writes before the fsync of the turn. -/
theorem without_fetchWaits : Lost { fixed with fetchWaits := false } :=
  lost ([.commit 1 [.ok], .fetch, .power [] false, .start [.ok, .ok, .ok]]) ([]) ([1]) (by decide)

/-- The assumption `Fair` (1) is needed as well: killed between a failed fsync and the cut, on a system that forgets that the lines are
not stored (Linux): the next start believes its own fsync. -/
theorem without_fair : Lost fixed :=
  lost [.commit 1 [.ok], .sync [.no false], .start [.ok, .ok, .ok], .read, .sync [], .power [] false, .start [.ok, .ok, .ok]] [] [1] (by decide)

/-- And (2) for `starts_again`: if a later write of the file reaches the disk without the one before it, the program does not start. Nothing
is lost then, but somebody has to repair the file. -/
theorem out_of_order : ∃ s : S Nat, Reach fixed (fun _ _ => True) s ∧ s.mem = none ∧ read s.disk.main.cells = none := by
  have : (play fixed init [.commit 1 [.ok], .commit 2 [.ok], .power [.torn, .done] false]).any (fun s => s.mem = none ∧ read s.disk.main.cells = none) = true := by decide
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp this
  exact ⟨s, play_reach .init h1, of_decide_eq_true h2⟩

/-- `Fair True`, computed for one step. -/
def fair (s : S Nat) (a : Act Nat) : Bool :=
  (match step fixed s a with | some s' => s'.mem.isSome || !s'.disk.main.lies | none => true) && (match a with | .power fs _ => inOrder fs | _ => true)

theorem fair_ok {s : S Nat} {a : Act Nat} (h : fair s a = true) : Fair True s a := by
  simp only [fair, Bool.and_eq_true] at h
  refine ⟨fun s' hs hm => ?_, fun _ fs o ha => by subst ha; exact h.2⟩
  have := h.1
  rw [hs] at this
  simpa [hm] using this

def playFair (s : S Nat) : List (Act Nat) → Option (S Nat)
  | [] => some s
  | a :: as => if fair s a then (step fixed s a).bind (playFair · as) else none

theorem playFair_reach {s s' : S Nat} {as : List (Act Nat)} (h : Reach fixed (Fair True) s) (hp : playFair s as = some s') : Reach fixed (Fair True) s' := by
  induction as generalizing s with
  | nil => simp only [playFair, Option.some.injEq] at hp; exact hp ▸ h
  | cons a as ih =>
    simp only [playFair] at hp
    split at hp
    · rename_i hf
      obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.mp hp
      exact ih (.step a h (fair_ok hf) h1) h2
    · simp at hp

/-- The theorems are not about nothing: a stored change; two more whose fsync fails, and the fsync after the cut too (both requests are
told so, 500); a change that comes when the disk works again; the file is written anew, and the program killed between the
rename and the fsync of the folder; the power fails, the old file comes back with half a line; a new start, one more change, an answer.
At the end the tables hold what was told, in its order, and nothing that was refused. -/
theorem something_happens : ∃ s : S Nat, Reach fixed (Fair True) s ∧ s.mem = some [1, 5] ∧ s.told = [[1], [1, 5]] ∧ s.refused = [2, 3] := by
  have : (playFair init [.commit 1 [.ok], .sync [.ok], .commit 2 [.ok], .commit 3 [.ok], .sync [.no false, .ok, .no false], .commit 4 [.ok, .ok, .ok],
      .compact [.ok, .ok, .ok, .ok], .power [.torn] true, .start [.ok, .ok, .ok], .commit 5 [.ok], .sync [.ok]]).any
      (fun s => s.mem = some [1, 5] ∧ s.told = [[1], [1, 5]] ∧ s.refused = [2, 3]) = true := by decide
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp this
  exact ⟨s, playFair_reach .init h1, of_decide_eq_true h2⟩

end Journal

#print axioms Journal.without_openSyncs
#print axioms Journal.without_cutSyncs
#print axioms Journal.without_cutSyncs'
#print axioms Journal.without_dirSyncs
#print axioms Journal.without_fetchWaits
#print axioms Journal.without_fair
#print axioms Journal.something_happens
