import Model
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

end Journal

#print axioms Journal.without_openSyncs
#print axioms Journal.without_cutSyncs
#print axioms Journal.without_cutSyncs'
#print axioms Journal.without_dirSyncs
#print axioms Journal.without_fetchWaits
