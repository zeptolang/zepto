import Lock
import Cases
/-!
# The theorem is not empty, and every rule is needed

`something_happens`: a run under the good rules with changes, a failed fsync, a crash, a power loss, and answers of all kinds.
`without_...`: with only this rule switched off there is a run whose end is not right. The runs come from `Explore.lean`.
-/
namespace Cores

instance goesDec [DecidableEq R] [DecidableEq L] (p : Prog R D L O) (seen : List (Exec R L O)) (ids : List Id) (c q : Nat) (r : R) (l : L) : (n : Nat) → Decidable (Goes p seen ids c q r l n)
  | 0 => inferInstanceAs (Decidable (_ = _))
  | _ + 1 => inferInstanceAs (Decidable (_ ∧ _))

instance orderlyDec [DecidableEq R] [DecidableEq L] (p : Prog R D L O) : (seen l : List (Exec R L O)) → Decidable (Orderly p seen l)
  | _, [] => .isTrue trivial
  | seen, e :: es => have := orderlyDec p (seen ++ [e]) es; inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def play (p : Prog R D L O) (rules : Rules) (s : St R D L O) : List Act → Option (St R D L O)
  | [] => some s
  | a :: as => if fair s a then (step p rules s a).bind (play p rules · as) else none

theorem fair_ok {s : St R D L O} {a : Act} (h : fair s a = true) : Fair s a := by
  intro k m hb ha
  subst ha
  simpa [fair, St.forgets, hb] using h

theorem play_reach {p : Prog R D L O} {rules : Rules} {d todo} {s s' : St R D L O} {as : List Act} (h : Reach p rules d todo s) (hp : play p rules s as = some s') :
    Reach p rules d todo s' := by
  induction as generalizing s with
  | nil => simp only [play, Option.some.injEq] at hp; exact hp ▸ h
  | cons a as ih =>
    simp only [play] at hp
    split at hp
    · rename_i hf
      obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.mp hp
      exact ih (.step a h (fair_ok hf) h1) h2
    · simp at hp

abbrev Demo := St Rt (List Nat) Nat (List Nat)

/-- What of `Right` can simply be computed. -/
def fine (s : Demo) : Bool :=
  decide (Orderly demo [] s.abs.order) && decide (s.abs.order.Pairwise fun a b => a.t ≤ b.t) && decide (∀ d ∈ s.abs.delivered, ∃ e ∈ s.abs.order, e.id = d.1 ∧ e.out = d.2) &&
  decide (s.abs.answered.Nodup) && decide (∀ e ∈ s.abs.order, e.id.2.2 = 0 ∨ (e.id.1, e.id.2.1, e.id.2.2 - 1) ∈ s.abs.delivered.map (·.1)) && decide (∀ i ∈ s.abs.refused, ∀ e ∈ s.abs.order, e.id ≠ i)

theorem Right.fine {todo : List (List Rt)} {s : Demo} (h : Right demo [] todo s.abs) : fine s = true := by
  simp only [Cores.fine, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨h.orderly, h.clock.1⟩, h.told⟩, h.once.1⟩, fun e he => ?_⟩, h.refused⟩
  cases hn : e.id.2.2 with
  | zero => exact .inl rfl
  | succ n => exact .inr (h.sent e he n hn)

/-- With these rules a run of the demo service ends in a state that is not right. -/
def Broken (rules : Rules) : Prop := ∃ todo s, Reach demo rules [] todo s ∧ ¬ Right demo [] todo s.abs

theorem broken {rules : Rules} (todo : List (List Rt)) (as : List Act) (h : (play demo rules (init [] todo) as).any (fun s => !fine s) = true) : Broken rules := by
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp h
  exact ⟨todo, s, play_reach .init h1, fun h => by simp [h.fine] at h2⟩

/-- The demo service keeps what `lock_right` asks of a program. -/
theorem demo_reads : ∀ r l d t, demo.reads r = true → (demo.sect r l d t).new = none := by
  intro r l d t h
  cases r <;> first | rfl | exact absurd h (by decide)

theorem without_nextWaits : Broken { nextWaits := false } :=
  broken [[.add, .get]] [.start 0, .lock 0, .run 0, .start 0, .snap 0, .run 0] (by decide)

theorem without_clockLocked : Broken { clockLocked := false } :=
  broken [[.add], [.add]] [.start 0, .clock 0, .start 1, .lock 1, .tick, .run 1, .lock 0, .run 0] (by decide)

theorem without_clockCapped : Broken { clockCapped := false } :=
  broken [[.add], [.getNow]] [.start 0, .lock 0, .run 0, .start 1, .snap 1, .tick, .run 1] (by decide)

theorem without_effectWaits : Broken { effectWaits := false } :=
  broken [[.add], [.paid]] [.start 0, .lock 0, .run 0, .start 1, .lock 1, .run 1, .leave 1, .power 0 0] (by decide)

theorem without_tryStops : Broken { tryStops := false } :=
  broken [[.paid]] [.start 0, .snap 0, .run 0, .leave 0, .snap 0, .run 0, .lock 0, .run 0, .leave 0] (by decide)

theorem without_curFirst : Broken { curFirst := false } :=
  broken [[.add, .get]] [.start 0, .lock 0, .run 0, .seal, .write, .fsyncOk, .show1, .leave 0, .start 0, .snap 0, .run 0] (by decide)

theorem without_lossKept : Broken { lossKept := false } :=
  broken [[.add], [.add]] [.start 0, .lock 0, .run 0, .start 1, .seal, .write, .fsyncFail, .rollback, .lock 1, .run 1, .seal, .write, .fsyncFail, .rollback, .leave 0] (by decide)

theorem without_openSyncs : Broken { openSyncs := false } :=
  broken [[.add], [.get]] [.start 0, .lock 0, .run 0, .seal, .kill 1, .start 1, .snap 1, .run 1, .leave 1, .power 0 0] (by decide)

theorem without_cutSynced : Broken { cutSynced := false } :=
  broken [[.add]] [.start 0, .lock 0, .run 0, .seal, .write, .fsyncFail, .rollback, .leave 0, .power 0 1] (by decide)

/-- The assumption about the compiler is needed, too: a route that waits, is marked as reading, and then changes something. -/
theorem without_reads : ∃ s, Reach { demo with reads := fun r => r == .paid } good [] [[.paid]] s ∧ ¬ (s.abs.delivered.map (·.1)).Nodup := by
  have : (play { demo with reads := fun r => r == .paid } good (init [] [[.paid]])
      [.start 0, .snap 0, .run 0, .leave 0, .snap 0, .run 0, .lock 0, .run 0, .leave 0]).any (fun s => !decide ((s.abs.delivered.map (·.1)).Nodup)) = true := by decide
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp this
  exact ⟨s, play_reach .init h1, by simpa using h2⟩

/-- `Fair` is needed: all processes are killed between a failed fsync and the cut of the file; the next start reads the lines from the memory
of the system, and its fsync says that they are stored. -/
theorem without_fair : ∃ s, ([.start 0, .lock 0, .run 0, .seal, .write, .fsyncFail, .kill 1, .start 1, .snap 1, .run 1, .leave 1, .power 0 0] : List Act).foldlM (step demo good)
    (init [] [[.add], [.get]]) = some s ∧ ¬ Right demo [] [[.add], [.get]] s.abs := by
  have : (([.start 0, .lock 0, .run 0, .seal, .write, .fsyncFail, .kill 1, .start 1, .snap 1, .run 1, .leave 1, .power 0 0] : List Act).foldlM (step demo good)
    (init [] [[.add], [.get]])).any (fun s => !fine s) = true := by decide
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp this
  exact ⟨s, h1, fun h => by simp [h.fine] at h2⟩

/-- Three connections. A change is refused after a failed fsync and another one behind it; the same connections try again; a route
asks another service between two sections; all processes are killed with a batch half stored; the power fails; readers see the
tables before and after. -/
def busy : List Act :=
  [.start 0, .lock 0, .tick, .run 0, .start 1, .seal, .write, .lock 1, .run 1, .fsyncFail, .rollback, .leave 0, .leave 1, -- both are refused
   .start 2, .snap 2, .run 2, .lock 2, .run 2, .leave 2, .lock 2, .run 2, .tick, .start 0, .snap 0, .run 0, .leave 0, -- `paid`: first tried on a snapshot; and a reader that does not see its change
   .seal, .write, .fsyncOk, .show1, .show2, .leave 2, .start 1, .lock 1, .run 1, .seal, .write, .fsyncOk, .show1, .show2, .leave 1, -- a stream stores and sends
   .lock 1, .run 1, .seal, .kill 3, .tick, .start 0, .snap 0, .run 0, .leave 0, .power 3 0, .start 2, .snap 2, .run 2, .leave 2]

theorem something_happens : ∃ s, Reach demo good [] [[.add, .getNow, .getNow], [.add, .live], [.paid, .get]] s ∧
    Right demo [] [[.add, .getNow, .getNow], [.add, .live], [.paid, .get]] s.abs ∧
    s.refused = [(0, 1, 0), (1, 1, 0)] ∧ s.last = 3 ∧ s.synced = 3 ∧
    s.delivered = [((2, 1, 0), [0]), ((0, 2, 0), [1]), ((2, 1, 1), [1]), ((1, 2, 0), [2]), ((0, 3, 0), [3, 0, 0, 0]), ((2, 2, 0), [0, 0, 0])] := by
  have : (play demo good (init [] [[.add, .getNow, .getNow], [.add, .live], [.paid, .get]]) busy).any (fun s => decide (
      s.refused = [(0, 1, 0), (1, 1, 0)] ∧ s.last = 3 ∧ s.synced = 3 ∧
      s.delivered = [((2, 1, 0), [0]), ((0, 2, 0), [1]), ((2, 1, 1), [1]), ((1, 2, 0), [2]), ((0, 3, 0), [3, 0, 0, 0]), ((2, 2, 0), [0, 0, 0])])) = true := by decide
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp this
  have hr := play_reach .init h1
  exact ⟨s, hr, (lock_right demo_reads hr).1, of_decide_eq_true h2⟩

end Cores

#print axioms Cores.something_happens
#print axioms Cores.without_nextWaits
#print axioms Cores.without_clockLocked
#print axioms Cores.without_clockCapped
#print axioms Cores.without_effectWaits
#print axioms Cores.without_tryStops
#print axioms Cores.without_curFirst
#print axioms Cores.without_lossKept
#print axioms Cores.without_openSyncs
#print axioms Cores.without_cutSynced
#print axioms Cores.without_reads
#print axioms Cores.without_fair
