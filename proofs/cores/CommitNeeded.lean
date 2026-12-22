import CommitRight
import CommitCases
import Needed
/-!
# The theorem about the design that will be built is not empty, and every rule is needed

As `Needed.lean`; the runs come from `CommitMain.lean`.
-/
namespace Cores.Commit
open Cores

def play (p : CProg Rk Nat Nat Nat (List Nat)) (rules : CRules) (s : St) : List CAct → Option St
  | [] => some s
  | a :: as => if fair s a then (step p rules s a).bind (play p rules · as) else none

theorem fair_ok {s : St} {a : CAct} (h : fair s a = true) : Fair s a := by
  intro k m hb ha
  subst ha
  simpa [fair, S.forgets, hb] using h

theorem play_reach {p} {rules : CRules} {d w todo} {s s' : St} {as : List CAct} (h : Reach p rules d w todo s) (hp : play p rules s as = some s') : Reach p rules d w todo s' := by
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
  | d, e :: es, d' => have := serialDec p ((p.sect e.r e.l d e.clk).new.getD d) es d'; inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- What of `Right` and `way_wins` can simply be computed. -/
def fine (p : CProg Rk Nat Nat Nat (List Nat)) (s : St) : Bool :=
  !s.blamed && ((s.segs[s.last]?).any fun g => decide (Serial (p.toProg (D := List Nat)) [0, 0] (s.abs p).order g.d)) && decide (Orderly (p.toProg (D := List Nat)) [] (s.abs p).order) &&
  decide ((s.abs p).order.Pairwise fun a b => a.t ≤ b.t) && decide (∀ d ∈ (s.abs p).delivered, ∃ e ∈ (s.abs p).order, e.id = d.1 ∧ e.out = d.2) &&
  decide (((s.abs p).delivered.map (·.1)).Nodup) && decide (∀ i ∈ (s.abs p).refused, ∀ e ∈ (s.abs p).order, e.id ≠ i)

theorem fine_of {p} {todo : List (List Rk)} {s : St} (h : Right p.toProg [0, 0] todo (s.abs p)) (hb : s.blamed = false) : fine p s = true := by
  obtain ⟨d, h1, h2⟩ := h.serial
  obtain ⟨g, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
  have h3 : s.segs[s.last]? = some g := h3
  simp only [fine, Bool.and_eq_true, decide_eq_true_eq, h3, Option.any_some, hb, Bool.not_false, true_and]
  exact ⟨⟨⟨⟨⟨h2, h.orderly⟩, h.clock.1⟩, h.told⟩, h.once.1⟩, h.refused⟩

/-- With these rules a run of the service `p` ends in a state that is not right, or gives up what has the right of way. -/
def Broken (rules : CRules) (p := demo) : Prop :=
  ∃ todo s, Reach p rules [0, 0] 2 todo s ∧ (∀ t ∈ todo, t.1 < 2) ∧ ¬ (Right p.toProg [0, 0] (todo.map (·.2)) (s.abs p) ∧ s.blamed = false)

theorem broken {rules : CRules} {p} (todo : List (Nat × List Rk)) (as : List CAct) (ht : ∀ t ∈ todo, t.1 < 2) (h : (play p rules (init [0, 0] 2 todo) as).any (fun s => !fine p s) = true) :
    Broken rules p := by
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp h
  exact ⟨todo, s, play_reach .init h1, ht, fun h => by simp [fine_of h.1 h.2] at h2⟩

theorem without_ownNewest : Broken { ownNewest := false } :=
  broken [(0, [.inc 0, .get])] [.start 0, .begin 0, .over 0, .publish 0 false, .start 0, .begin 0, .over 0] (by decide) (by decide)

theorem without_forwardChecks : Broken { forwardChecks := false } :=
  broken [(0, [.sum]), (1, [.inc 0])] [.start 0, .begin 0, .start 1, .begin 1, .over 1, .publish 1 false, .forward 0 1, .over 0, .publish 0 false] (by decide) (by decide)

theorem without_commitChecks : Broken { commitChecks := false } :=
  broken [(0, [.inc 0]), (1, [.inc 0])] [.start 0, .begin 0, .over 0, .start 1, .begin 1, .publish 0 false, .over 1, .publish 1 false] (by decide) (by decide)

theorem without_reservedHolds : Broken { reservedHolds := false } :=
  broken [(0, [.inc 0]), (1, [.inc 0])] [.start 0, .begin 0, .start 1, .right 1, .reserve 1, .over 0, .publish 0 false, .over 1, .publish 1 false] (by decide) (by decide)

theorem without_reservesFirst : Broken { reservesFirst := false } :=
  broken [(0, [.inc 0]), (1, [.inc 0])] [.start 0, .begin 0, .over 0, .publish 0 false, .start 1, .right 1, .reserve 1, .over 1, .publish 1 false] (by decide) (by decide)

theorem without_wayFirst : Broken { wayFirst := false } :=
  broken [(0, [.later 0]), (1, [.inc 0])] [.start 0, .begin 0, .over 0, .leave 0, .begin 0, .start 1, .right 1, .reserve 1, .over 0, .publish 0 false] (by decide) (by decide)

theorem without_wayLate : Broken { wayLate := false } :=
  broken [(0, [.laterNow]), (1, [.getNow])] [.start 0, .begin 0, .over 0, .leave 0, .right 0, .clock 0, .start 1, .begin 1, .tick, .clock 1, .over 1, .place 1 false, .over 0, .publish 0 false] (by decide) (by decide)

theorem without_timeGrows : Broken { timeGrows := false } :=
  broken [(0, [.laterNow]), (1, [.stamp 1]), (1, [.stamp 1])] [.start 0, .begin 0, .over 0, .leave 0, .start 1, .begin 1, .clock 1, .start 2, .begin 2, .right 0, .clock 0, .tick, .clock 2, .over 2, .publish 2 false,
    .over 0, .publish 0 false, .over 1, .publish 1 false] (by decide) (by decide)

theorem without_clockChecks : Broken { clockChecks := false } :=
  broken [(0, [.stamp 0]), (1, [.getNow])] [.start 0, .begin 0, .clock 0, .start 1, .begin 1, .tick, .clock 1, .over 1, .place 1 false, .over 0, .publish 0 false] (by decide) (by decide)

theorem without_closingWaits : Broken { closingWaits := false } :=
  broken [(0, [.stamp 0]), (1, [.getNow])] [.start 0, .begin 0, .clock 0, .over 0, .start 1, .begin 1, .tick, .clock 1, .over 1, .place 1 false, .publish 0 false] (by decide) (by decide)

theorem without_gaveStays : Broken { gaveStays := false } :=
  broken [(0, [.stamp 0]), (1, [.getNow])] [.start 0, .begin 0, .clock 0, .start 1, .begin 1, .tick, .clock 1, .over 1, .place 1 false, .over 0, .publish 0 false] (by decide) (by decide)

theorem without_timeChecks : Broken { timeChecks := false } :=
  broken [(0, [.stamp 0]), (1, [.sameNow])] [.start 0, .begin 0, .clock 0, .over 0, .start 1, .begin 1, .publish 0 false, .tick, .clock 1, .over 1, .place 1 false] (by decide) (by decide)

theorem without_ownTime : Broken { ownTime := false } :=
  broken [(0, [.sameNow]), (1, [.stamp 1])] [.start 0, .begin 0, .clock 0, .start 1, .begin 1, .tick, .clock 1, .over 1, .publish 1 false, .forward 0 0, .over 0, .place 0 false] (by decide) (by decide)

theorem without_backChanges : Broken { backChanges := false } :=
  broken [(0, [.inc 0]), (1, [.sum])] [.start 0, .begin 0, .over 0, .publish 0 false, .start 1, .begin 1, .seal, .write, .fsyncFail, .back, .over 1, .publish 1 false] (by decide) (by decide)

theorem without_waits : Broken { waits := false } :=
  broken [(0, [.inc 0]), (1, [.same])] [.start 0, .begin 0, .over 0, .publish 0 false, .leave 0, .power 0] (by decide) (by decide)

/-! ## The theorem speaks of this service, and there much happens -/

theorem demo_honest : Honest demo where
  notes := by
    intro r l f f' t h
    cases r <;> cases l <;> simp_all [demo]
  clock := by
    intro r l f t t' h
    cases r <;> cases l <;> simp_all [demo]

theorem put_keep (ws : List (Nat × Nat)) (d : List Nat) (x : Nat) (h : x ∉ ws.map (·.1)) : (ws.foldl (fun d (x, v) => d.set x v) d).getD x 0 = d.getD x 0 := by
  induction ws generalizing d with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.foldl_cons]
    rw [ih _ h.2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h.1)]

instance : Lawful (List Nat) Nat Nat where
  keep d ws x h := put_keep ws d x h

/-- Two workers, three connections. A run is refused and runs again; one moves forward; one waits for `fetch`, gets the right of way and keeps
a clock that is not that of its place (E1); a reader of the coarse clock; a fsync fails and what is not stored is taken back; a worker dies
with the lock; the machine loses power with a batch half stored. -/
def busy : List CAct := [
  .start 0, .begin 0, .start 1, .begin 1, .over 0, .publish 0 false, .over 1, .publish 1 false, -- `inc 0` twice: the second is refused
  .begin 1, .over 1, .publish 1 false, .seal, .write, .fsyncOk, .leave 0, .leave 1,
  .start 0, .begin 0, .over 0, .leave 0, .right 0, .clock 0, .tick, .tick,          -- `laterNow` has the right of way and has read 0
  .start 1, .begin 1, .clock 1, .over 1, .place 1 false, .leave 1,                  -- `getNow` gives out 2
  .over 0, .publish 0 false, .seal, .write, .fsyncOk, .leave 0,                     -- and `laterNow` stores its 0 behind it
  .start 0, .begin 0, .start 2, .begin 2, .clock 2, .start 1, .begin 1, .over 1, .publish 1 false, .over 2, .place 2 false,  -- `getSec` stands before `inc 1`
  .forward 0 1, .over 0, .die 0,                                                    -- `inc 0` moves forward; its worker dies in the commit
  .seal, .write, .fsyncFail, .back, .leave 1, .leave 2,                             -- `inc 1` is lost
  .start 1, .begin 1, .over 1, .publish 1 false, .seal, .write, .power 4]

theorem something_happens : ∃ s : St, Reach demo good [0, 0] 2 [(0, [.inc 0, .laterNow, .inc 0]), (1, [.inc 0, .getNow, .inc 1, .inc 1]), (1, [.getSec])] s ∧
    Right demo.toProg [0, 0] [[.inc 0, .laterNow, .inc 0], [.inc 0, .getNow, .inc 1, .inc 1], [.getSec]] (s.abs demo) ∧
    s.delivered = [((0, 1, 0), [1]), ((1, 1, 0), [2]), ((0, 2, 0), []), ((1, 2, 0), [2, 2, 0]), ((0, 2, 1), []), ((2, 1, 0), [1, 0, 0])] ∧
    s.refused = [(1, 3, 0)] ∧ s.excused = [(0, 2, 1)] ∧ (s.abs demo).order.length = 7 ∧ s.last = 4 ∧ s.synced = 4 := by
  have : (play demo good (init [0, 0] 2 [(0, [.inc 0, .laterNow, .inc 0]), (1, [.inc 0, .getNow, .inc 1, .inc 1]), (1, [.getSec])]) busy).any (fun s => decide (
      s.delivered = [((0, 1, 0), [1]), ((1, 1, 0), [2]), ((0, 2, 0), []), ((1, 2, 0), [2, 2, 0]), ((0, 2, 1), []), ((2, 1, 0), [1, 0, 0])] ∧
      s.refused = [(1, 3, 0)] ∧ s.excused = [(0, 2, 1)] ∧ (s.abs demo).order.length = 7 ∧ s.last = 4 ∧ s.synced = 4)) = true := by decide
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp this
  have hr := play_reach .init h1
  exact ⟨s, hr, commit_right demo_honest (by decide) hr, of_decide_eq_true h2⟩

/-! ## What is assumed is needed, too -/

/-- `Honest.notes`: a runtime that misses one look (`inc` does not note what it has read) loses an update. -/
theorem without_notes : Broken good { demo with run := fun r l f t => { demo.run r l f t with looked := [] } } :=
  broken [(0, [.inc 0]), (1, [.inc 0])] [.start 0, .begin 0, .over 0, .start 1, .begin 1, .publish 0 false, .over 1, .publish 1 false] (by decide) (by decide)

/-- `Honest.clock`: a route that reads `now_ms()` and is taken for one that reads `now()` tells a time that is over. -/
theorem without_clock : Broken good { demo with run := fun r l f t => let a := demo.run r l f t; { a with clock := 2 * a.clock } } :=
  broken [(0, [.sameNow]), (1, [.stamp 1])] [.tick, .tick, .start 0, .begin 0, .clock 0, .start 1, .begin 1, .tick, .clock 1, .over 1, .publish 1 false, .forward 0 0, .over 0, .place 0 false]
    (by decide) (by decide)

/-- `Fair`: if all processes end between a failed fsync and the cut of the file, the system has forgotten that the lines are not stored; the next start
serves them, and the next loss of power takes them away. -/
theorem without_fair : ∃ s : St, [.start 0, .begin 0, .over 0, .publish 0 false, .seal, .write, .fsyncFail, .kill 1, .start 1, .begin 1, .over 1, .leave 1, .power 0].foldlM (step demo good)
    (init [0, 0] 2 [(0, [.inc 0]), (1, [.get])]) = some s ∧ ¬ Right demo.toProg [0, 0] [[.inc 0], [.get]] (s.abs demo) := by
  have : ([.start 0, .begin 0, .over 0, .publish 0 false, .seal, .write, .fsyncFail, .kill 1, .start 1, .begin 1, .over 1, .leave 1, .power 0].foldlM (step demo good)
    (init [0, 0] 2 [(0, [.inc 0]), (1, [.get])] : St)).any (fun s => !s.blamed && !fine demo s) = true := by decide
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp this
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  exact ⟨s, h1, fun h => by simp [fine_of h h2.1] at h2⟩

end Cores.Commit

#print axioms Cores.Commit.without_ownNewest
#print axioms Cores.Commit.without_forwardChecks
#print axioms Cores.Commit.without_commitChecks
#print axioms Cores.Commit.without_reservedHolds
#print axioms Cores.Commit.without_reservesFirst
#print axioms Cores.Commit.without_wayFirst
#print axioms Cores.Commit.without_wayLate
#print axioms Cores.Commit.without_timeGrows
#print axioms Cores.Commit.without_clockChecks
#print axioms Cores.Commit.without_closingWaits
#print axioms Cores.Commit.without_gaveStays
#print axioms Cores.Commit.without_timeChecks
#print axioms Cores.Commit.without_ownTime
#print axioms Cores.Commit.without_backChanges
#print axioms Cores.Commit.without_waits
#print axioms Cores.Commit.something_happens
#print axioms Cores.Commit.without_notes
#print axioms Cores.Commit.without_clock
#print axioms Cores.Commit.without_fair
