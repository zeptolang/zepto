import CommitRight
import CommitCases
import Needed
/-!
# The theorem about the design that will be built is not empty, and every rule is needed

As `Needed.lean`; the runs come from `CommitMain.lean`.
-/
namespace Cores.Commit
open Cores

def play (rules : CRules) (s : St) : List CAct → Option St
  | [] => some s
  | a :: as => if fair s a then (step demo rules s a).bind (play rules · as) else none

theorem fair_ok {s : St} {a : CAct} (h : fair s a = true) : Fair s a := by
  intro k m hb ha
  subst ha
  simpa [fair, S.forgets, hb] using h

theorem play_reach {rules : CRules} {d w todo} {s s' : St} {as : List CAct} (h : Reach demo rules d w todo s) (hp : play rules s as = some s') : Reach demo rules d w todo s' := by
  induction as generalizing s with
  | nil => simp only [play, Option.some.injEq] at hp; exact hp ▸ h
  | cons a as ih =>
    simp only [play] at hp
    split at hp
    · rename_i hf
      obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.mp hp
      exact ih (.step a h (fair_ok hf) h1) h2
    · simp at hp

instance serialDec [DecidableEq D] [DecidableEq O] [DecidableEq L] (p : Prog R D L O) : (d : D) → (l : List (Exec R L O)) → (d' : D) → Decidable (Serial p d l d')
  | _, [], _ => inferInstanceAs (Decidable (_ = _))
  | d, e :: es, d' => have := serialDec p ((p.sect e.r e.l d e.t).new.getD d) es d'; inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- What of `Right` and `way_wins` can simply be computed. -/
def fine (s : St) : Bool :=
  !s.blamed && ((s.segs[s.last]?).any fun g => decide (Serial (demo.toProg (D := List Nat)) [0, 0] (s.abs demo).order g.d)) && decide (Orderly (demo.toProg (D := List Nat)) [] (s.abs demo).order) &&
  decide ((s.abs demo).order.Pairwise fun a b => a.t ≤ b.t) && decide (∀ d ∈ (s.abs demo).delivered, ∃ e ∈ (s.abs demo).order, e.id = d.1 ∧ e.out = d.2) &&
  decide (((s.abs demo).delivered.map (·.1)).Nodup) && decide (∀ i ∈ (s.abs demo).refused, ∀ e ∈ (s.abs demo).order, e.id ≠ i)

theorem fine_of {todo : List (List Rk)} {s : St} (h : Right demo.toProg [0, 0] todo (s.abs demo)) (hb : s.blamed = false) : fine s = true := by
  obtain ⟨d, h1, h2⟩ := h.serial
  obtain ⟨g, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
  have h3 : s.segs[s.last]? = some g := h3
  simp only [fine, Bool.and_eq_true, decide_eq_true_eq, h3, Option.any_some, hb, Bool.not_false, true_and]
  exact ⟨⟨⟨⟨⟨h2, h.orderly⟩, h.clock.1⟩, h.told⟩, h.once.1⟩, h.refused⟩

/-- With these rules a run of the demo service ends in a state that is not right, or gives up what has the right of way. -/
def Broken (rules : CRules) : Prop := ∃ todo s, Reach demo rules [0, 0] 2 todo s ∧ (∀ t ∈ todo, t.1 < 2) ∧ ¬ (Right demo.toProg [0, 0] (todo.map (·.2)) (s.abs demo) ∧ s.blamed = false)

theorem broken {rules : CRules} (todo : List (Nat × List Rk)) (as : List CAct) (ht : ∀ t ∈ todo, t.1 < 2) (h : (play rules (init [0, 0] 2 todo) as).any (fun s => !fine s) = true) :
    Broken rules := by
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp h
  exact ⟨todo, s, play_reach .init h1, ht, fun h => by simp [fine_of h.1 h.2] at h2⟩

theorem without_ownNewest : Broken { ownNewest := false } :=
  broken [(0, [.inc 0, .get])] [.start 0, .begin 0, .over 0, .publish 0, .start 0, .begin 0, .over 0] (by decide) (by decide)

theorem without_forwardChecks : Broken { forwardChecks := false } :=
  broken [(0, [.sum]), (1, [.inc 0])] [.start 0, .begin 0, .start 1, .begin 1, .over 1, .publish 1, .forward 0 1, .over 0, .publish 0] (by decide) (by decide)

theorem without_commitChecks : Broken { commitChecks := false } :=
  broken [(0, [.inc 0]), (1, [.inc 0])] [.start 0, .begin 0, .over 0, .start 1, .begin 1, .publish 0, .over 1, .publish 1] (by decide) (by decide)

theorem without_reservedHolds : Broken { reservedHolds := false } :=
  broken [(0, [.inc 0]), (1, [.inc 0])] [.start 0, .begin 0, .start 1, .right 1, .reserve 1, .over 0, .publish 0, .over 1, .publish 1] (by decide) (by decide)

theorem without_reservesFirst : Broken { reservesFirst := false } :=
  broken [(0, [.inc 0]), (1, [.inc 0])] [.start 0, .begin 0, .over 0, .publish 0, .start 1, .right 1, .reserve 1, .over 1, .publish 1] (by decide) (by decide)

theorem without_wayFirst : Broken { wayFirst := false } :=
  broken [(0, [.later 0]), (1, [.inc 0])] [.start 0, .begin 0, .over 0, .leave 0, .begin 0, .start 1, .right 1, .reserve 1, .over 0, .publish 0] (by decide) (by decide)

theorem without_clockChecks : Broken { clockChecks := false } :=
  broken [(0, [.stamp 0]), (1, [.getNow])] [.start 0, .begin 0, .clock 0, .start 1, .begin 1, .tick, .clock 1, .over 1, .place 1, .over 0, .publish 0] (by decide) (by decide)

theorem without_wayGave : Broken { wayGave := false } :=
  broken [(0, [.laterNow]), (1, [.getNow])] [.start 0, .right 0, .clock 0, .start 1, .begin 1, .tick, .clock 1, .over 1, .over 0, .publish 0] (by decide) (by decide)

theorem without_closingWaits : Broken { closingWaits := false } :=
  broken [(0, [.stamp 0]), (1, [.getNow])] [.start 0, .begin 0, .clock 0, .over 0, .start 1, .begin 1, .tick, .clock 1, .over 1, .place 1, .publish 0] (by decide) (by decide)

theorem without_gaveStays : Broken { gaveStays := false } :=
  broken [(0, [.stamp 0]), (1, [.getNow])] [.start 0, .begin 0, .clock 0, .start 1, .begin 1, .tick, .clock 1, .over 1, .place 1, .over 0, .publish 0] (by decide) (by decide)

theorem without_timeChecks : Broken { timeChecks := false } :=
  broken [(0, [.stamp 0]), (1, [.sameNow])] [.start 0, .begin 0, .clock 0, .over 0, .start 1, .begin 1, .publish 0, .tick, .clock 1, .over 1, .place 1] (by decide) (by decide)

theorem without_ownTime : Broken { ownTime := false } :=
  broken [(0, [.sameNow]), (1, [.stamp 1])] [.start 0, .begin 0, .clock 0, .start 1, .begin 1, .tick, .clock 1, .over 1, .publish 1, .forward 0 0, .over 0, .place 0] (by decide) (by decide)

theorem without_backChanges : Broken { backChanges := false } :=
  broken [(0, [.inc 0]), (1, [.sum])] [.start 0, .begin 0, .over 0, .publish 0, .start 1, .begin 1, .seal, .write, .fsyncFail, .back, .over 1, .publish 1] (by decide) (by decide)

theorem without_waits : Broken { waits := false } :=
  broken [(0, [.inc 0]), (1, [.same])] [.start 0, .begin 0, .over 0, .publish 0, .leave 0, .power 0] (by decide) (by decide)

end Cores.Commit
