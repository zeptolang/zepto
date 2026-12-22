import Zepto.WalkProof
import Zepto.CheckX86
/-! What `zcheck` accepts is right: the machine code of a function does what the instructions before `optimize` say. -/
namespace Zepto

variable {E : Env}

/-! ## accept -/

theorem badCut_none {S T : Prog} {cs : Cuts} {stay : Nat × Nat → Bool} (h : badCut S T cs stay = none) (hk : S.killed = []) : Checked S T cs stay := by
  refine ⟨hk, fun j c hc => ?_⟩
  unfold badCut at h
  rw [List.findSome?_eq_none_iff] at h
  have hj : j < cs.size := by
    rcases Nat.lt_or_ge j cs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hc; simp at hc
  have := h j (List.mem_range.2 hj)
  rw [hc] at this
  simp only at this
  split at this
  · exact ⟨_, by assumption⟩
  · simp at this

theorem accept_ok {S T : Prog} {cs : Cuts} {entry : Nat} {start : List (Nat × Nat)} {stay : Nat × Nat → Bool} {u : Unit}
    (h : accept S T cs entry start stay = .ok u) : ∃ c, cs[entry]? = some (some c) ∧ Checked S T cs stay ∧ entryOk S c start = true := by
  unfold accept at h
  split at h
  · simp at h
  · rename_i c hc
    split at h
    · simp at h
    · rename_i hk
      split at h
      · simp at h
      · rename_i he
        split at h
        · simp at h
        · rename_i hb
          refine ⟨c, ?_, badCut_none hb (by simpa using hk), by simpa using he⟩
          rw [Option.join_eq_some_iff] at hc; exact hc

/-- The beginning of a program whose last block is the entry. -/
def begin_ (P : Prog) (s : State E) : Conf E := at_ P (P.blocks.size - 1) s

/-- Started with the same registers. -/
theorem same_sound {S T : Prog} {cs : Cuts} {entry : Nat} {stay : Nat × Nat → Bool} {u : Unit} (h : accept S T cs entry [] stay = .ok u)
    (hs : ((cs[entry]?).join.any fun c => c.facts.isEmpty && c.rel.all fun (l, t) => t == .reg l) = true) (s : State E) (ht : s.tries = [])
    : (∀ r, EndsWith S (begin_ S s) r ↔ EndsWith T (at_ T entry s) r) ∧ ¬ EndsWith S (begin_ S s) .wrong := by
  obtain ⟨c, hc, hch, he⟩ := accept_ok h
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩, _⟩ := he
  simp only [hc, Option.join_some, Option.any_some, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at hs h2
  have : c.True cs.pos s s :=
    { world := rfl, facts := by simp [hs.1], catches := by simp [h3], tries := by rw [h2, ht]; trivial
      rel := by intro l t hm; have := hs.2 _ hm; simp only at this; subst this; rfl }
  have h7 := fun r => checked_sound hch hc this r
  have h8 := checked_ends hch hc this
  simp only [Cut.conf, h1, List.drop_zero] at h7 h8
  exact ⟨h7, h8⟩

/-- For any state of the target there is one of the source in which the claims at the start are true: `start` says where its registers
stand; registers that are read before they are written hold what the target finds in their places. -/
theorem start_sound {S T : Prog} {cs : Cuts} {entry : Nat} {start : List (Nat × Nat)} {stay : Nat × Nat → Bool} {u : Unit}
    (h : accept S T cs entry start stay = .ok u)
    (ts : State E) (ht : ts.tries = []) :
    ∃ ss : State E, ss.world = ts.world ∧ ss.tries = [] ∧ (∀ l r, (l, r) ∈ start → ss.loc r = ts.loc l) ∧
      ∀ r, EndsWith S (begin_ S ss) r ↔ EndsWith T (at_ T entry ts) r := by
  obtain ⟨c, hc, hch, he⟩ := accept_ok h
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, List.isEmpty_iff, List.contains_iff_mem] at he
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := he
  -- the registers that a location of the target holds, and those that are given by others
  let base : Nat → W := fun r => match c.rel.find? (·.2 == .reg r) with | some (l, _) => ts.loc l | none => 0
  let loc : Nat → W := fun r => match c.facts.find? (·.1 == r) with | some (_, t) => t.val E base ts.world | none => base r
  have hbase : ∀ r, c.given r = false → loc r = base r := by
    intro r hr
    have : c.facts.find? (·.1 == r) = none := by
      rw [List.find?_eq_none]; intro x hx hx'
      simp only [Cut.given, List.any_eq_false] at hr
      exact hr x hx hx'
    simp only [loc, this]
  have hrel : ∀ l t, (l, t) ∈ c.rel → ∃ r, t = .reg r ∧ loc r = ts.loc l := by
    intro l t hm
    have := h5 _ hm
    simp only at this
    split at this
    · rename_i r
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
      exact ⟨r, rfl, by rw [hbase r this.1]; simp only [base, this.2]⟩
    · simp at this
  have hval : ∀ t : Term, (∀ r ∈ t.regs, c.given r = false) → t.val E loc ts.world = t.val E base ts.world := by
    intro t
    induction t with
    | reg r => intro h; exact hbase r (h r (by simp [Term.regs]))
    | res _ | cst _ | sym _ _ | page _ _ => intro _; rfl
    | lo s o t ih => intro h; simp only [Term.val]; rw [ih h]
    | op1 o a ih => intro h; simp only [Term.val]; rw [ih h]
    | load e s a ih => intro h; simp only [Term.val]; rw [ih h]
    | hdr e a ih => intro h; simp only [Term.val]; rw [ih h]
    | op2 o a b iha ihb =>
      intro h; simp only [Term.regs, List.mem_append] at h; simp only [Term.val]
      rw [iha fun r hr => h r (.inl hr), ihb fun r hr => h r (.inr hr)]
    | find e a b iha ihb =>
      intro h; simp only [Term.regs, List.mem_append] at h; simp only [Term.val]
      rw [iha fun r hr => h r (.inl hr), ihb fun r hr => h r (.inr hr)]
    | op3 o a b d iha ihb ihd =>
      intro h; simp only [Term.regs, List.mem_append] at h; simp only [Term.val]
      rw [iha fun r hr => h r (.inl (.inl hr)), ihb fun r hr => h r (.inl (.inr hr)), ihd fun r hr => h r (.inr hr)]
  refine ⟨⟨loc, ts.world, []⟩, rfl, rfl, ?_, ?_⟩
  · intro l r hm
    obtain ⟨r', hr, hl⟩ := hrel l _ (h4 _ hm)
    cases hr; exact hl
  · have : c.True cs.pos ⟨loc, ts.world, []⟩ ts :=
      { world := rfl, catches := by simp [h3], tries := by rw [h2, ht]; trivial
        facts := by
          intro r t hm
          obtain ⟨h7, h8⟩ := h6 _ hm
          show loc r = t.val E loc ts.world
          rw [hval t h7]; simp only [loc, h8]
        rel := by
          intro l t hm
          obtain ⟨r, rfl, hr⟩ := hrel l t hm
          exact hr.symm }
    intro r
    have := checked_sound hch hc this r
    simp only [Cut.conf, h1, List.drop_zero] at this
    exact this

/-! ## bridge -/

/-- The places that a run comes to. -/
inductive Reach (P : Prog) (c0 : Conf E) : Conf E → Prop
  | start : Reach P c0 c0
  | go {op ops x s s'} : Reach P c0 (op :: ops, x, s) → stepOp P op s = .go s' → Reach P c0 (ops, x, s')
  | catch_ {op ops x s s' h} : Reach P c0 (op :: ops, x, s) → stepOp P op s = .catch_ h s' → Reach P c0 (at_ P h s')
  | jmp {t s} : Reach P c0 ([], .jmp t, s) → Reach P c0 (at_ P t s)
  | br {e t f s} : Reach P c0 ([], .br e t f, s) → Reach P c0 (at_ P (if s.val e ≠ 0 then t else f) s)
  | enter {a pos t h s v w} : Reach P c0 ([], .enter a pos t h, s) → E.call s.world (some "rt_try_enter") [s.val a] pos = .ret v w →
      Reach P c0 (at_ P t ⟨killLocs w P.killed s.loc, w, (s.val a, h) :: s.tries⟩)

/-- An assumption on the instructions: every load that they mark as one of a header word reads the header of a list or string. -/
def HeadersOk (P : Prog) (c0 : Conf E) : Prop :=
  ∀ d e a ops x s, Reach P c0 (.set d (.hdr e a) :: ops, x, s) → E.hdr s.world (s.val a) = E.load s.world 8 (s.val a)

/-- The result with the registers that a function gives back besides. -/
def Result.with_ (l : List W) : Result E → Result E
  | .ret vs w => .ret (vs ++ l) w
  | r => r

def Next.map_ : Next E → (Result E → Result E) → Next E
  | .done r, f => .done (f r)
  | n, _ => n

theorem sameOp_step {P Q : Prog} (hp : P.killed = []) (hq : Q.killed = []) {o o' : Op} (h : sameOp o o' = true) (s : State E)
    (hh : ∀ d e a, o = .set d (.hdr e a) → E.hdr s.world (s.val a) = E.load s.world 8 (s.val a)) : stepOp Q o' s = stepOp P o s := by
  unfold sameOp at h
  split at h
  · rename_i d e a d' e' a'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [stepOp, State.val, Term.val]
    have := hh _ _ _ rfl
    simp only [State.val] at this
    rw [this]
  · rename_i d e m k m' k' d' pos
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp [stepOp, State.val, Term.val, E.find_call, triesAfter, hq, kill_nil, setDst]
  · rename_i d e_ b c a' b' c' d' pos
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    simp [stepOp, State.val, Term.val, E.fma_call, triesAfter, hq, kill_nil, setDst, Env.e3]
  · simp only [beq_iff_eq] at h; subst h
    cases o <;> simp [stepOp, throw_, hp, hq]

theorem step_kept {P : Prog} (hp : P.killed = []) {kept : List Nat} (he : excLoc ∉ kept) {o : Op} (ho : ∀ d, o.dst? = some d → d ∉ kept)
    {s s' : State E} (h : stepOp P o s = .go s' ∨ ∃ j, stepOp P o s = .catch_ j s') : ∀ r ∈ kept, s'.loc r = s.loc r := by
  have hset : ∀ (f : Nat → W) (d : Option Nat) (v : W), (∀ x, d = some x → x ∉ kept) → ∀ r ∈ kept, setDst f d v r = f r := by
    intro f d v hd r hr
    cases d with
    | none => rfl
    | some x =>
      simp only [setDst, setLoc]
      rw [ite_eq_right]; intro hx; subst hx; exact hd _ rfl hr
  have hthrow : ∀ v w (n : Next E), n = throw_ P v w s → (n = .go s' ∨ ∃ j, n = .catch_ j s') → ∀ r ∈ kept, s'.loc r = s.loc r := by
    intro v w n hn h r hr
    subst hn
    unfold throw_ at h
    cases ht : s.tries with
    | nil => rw [ht] at h; simp at h
    | cons x l =>
      obtain ⟨a, j⟩ := x
      rw [ht] at h
      simp only [reduceCtorEq, Next.catch_.injEq, false_or] at h
      obtain ⟨_, _, rfl⟩ := h
      show setLoc (killLocs w P.killed s.loc) excLoc v r = _
      rw [hp, kill_nil]
      simp only [setLoc]; rw [ite_eq_right]; intro hx; subst hx; exact he hr
  cases o with
  | set d e =>
    simp only [stepOp, Next.go.injEq, reduceCtorEq, exists_false, or_false] at h
    subst h; exact hset s.loc (some d) _ ho
  | store n a v =>
    simp only [stepOp, Next.go.injEq, reduceCtorEq, exists_false, or_false] at h
    subst h; intro r _; rfl
  | guard c sym args pos =>
    simp only [stepOp] at h
    split at h
    · simp only [Next.go.injEq, reduceCtorEq, exists_false, or_false] at h; subst h; intro r _; rfl
    · split at h
      · exact hthrow _ _ _ rfl h
      · simp at h
      · simp at h
  | call f args dst pos =>
    simp only [stepOp] at h
    split at h
    · exact hthrow _ _ _ rfl h
    · simp at h
    · split at h
      · simp only [Next.go.injEq, reduceCtorEq, exists_false, or_false] at h; subst h
        rw [hp, kill_nil]; exact hset s.loc dst _ ho
      · simp at h

theorem bridge_run {P Q : Prog} {kept : List Nat} (h : bridge P Q kept = true) {c0 : Conf E} (hh : HeadersOk P c0) (l : List W) : ∀ n {ops ops' x x'}
    {s : State E}, Reach P c0 (ops, x, s) → sameOps ops ops' = true → (∀ o ∈ ops, ∀ d, o.dst? = some d → d ∉ kept) →
    sameExit kept x x' = true → kept.map s.loc = l →
    run Q n ops' x' s = (run P n ops x s).map (Result.with_ l) := by
  simp only [bridge, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.isEmpty_iff, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, he⟩, hsize⟩, hb⟩ := h
  have he : excLoc ∉ kept := by intro h; rw [← List.contains_iff_mem] at h; rw [he] at h; exact Bool.noConfusion h
  -- the blocks go together, those that do not exist, too
  have block : ∀ j : Nat, sameOps P.blocks[j]!.ops Q.blocks[j]!.ops = true ∧ (∀ o ∈ P.blocks[j]!.ops, ∀ d, o.dst? = some d → d ∉ kept) ∧
      sameExit kept P.blocks[j]!.exit Q.blocks[j]!.exit = true := by
    intro j
    by_cases hj : j < P.blocks.size
    · have := hb j hj
      refine ⟨this.1.1, ?_, this.2⟩
      intro o ho d hd hm
      have := this.1.2 o ho
      rw [hd] at this; simp at this; exact this hm
    · have h1 : P.blocks[j]! = default := by rw [getElem!_neg]; exact hj
      have h2 : Q.blocks[j]! = default := by rw [getElem!_neg]; rw [← hsize]; exact hj
      rw [h1, h2]; exact ⟨rfl, by intro o ho; simp [default, instInhabitedBlock.default] at ho, by rfl⟩
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro ops ops' x x' s hr hs hd hx hl
    have to_ (j : Nat) (s' : State E) (hr : Reach P c0 (at_ P j s')) (hl : kept.map s'.loc = l) :
        run Q n Q.blocks[j]!.ops Q.blocks[j]!.exit s' = (run P n P.blocks[j]!.ops P.blocks[j]!.exit s').map (Result.with_ l) :=
      ih hr (block j).1 (block j).2.1 (block j).2.2 hl
    cases ops with
    | cons o r =>
      cases ops' with
      | nil => simp [sameOps] at hs
      | cons o' r' =>
        simp only [sameOps, Bool.and_eq_true] at hs
        have e := sameOp_step hp hq hs.1 s (fun d e a h => hh d e a r x s (h ▸ hr))
        have hd' := hd o (by simp)
        simp only [run, e]
        cases h : stepOp P o s with
        | done res =>
          have : res.with_ l = res := by
            cases o with
            | set => simp [stepOp] at h
            | store => simp [stepOp] at h
            | guard =>
              simp only [stepOp, throw_] at h
              split at h
              · simp at h
              · split at h
                · split at h <;> simp at h; subst h; rfl
                · simp at h; subst h; rfl
                · simp at h; subst h; rfl
            | call =>
              simp only [stepOp, throw_] at h
              split at h
              · split at h <;> simp at h; subst h; rfl
              · simp at h; subst h; rfl
              · split at h <;> simp at h; subst h; rfl
          simp [this]
        | go s' =>
          refine ih (hr.go h) hs.2 (fun o ho => hd o (List.mem_cons_of_mem _ ho)) hx ?_
          rw [← hl]; exact List.map_congr_left (step_kept hp he hd' (.inl h))
        | catch_ j s' =>
          refine to_ j s' (hr.catch_ h) ?_
          rw [← hl]; exact List.map_congr_left (step_kept hp he hd' (.inr ⟨j, h⟩))
    | nil =>
      cases ops' with
      | cons => simp [sameOps] at hs
      | nil =>
        cases x with
        | jmp t =>
          simp only [sameExit, beq_iff_eq] at hx; subst hx
          exact to_ t s hr.jmp hl
        | br e t f =>
          simp only [sameExit, beq_iff_eq] at hx; subst hx
          have := to_ _ s hr.br hl
          simp only [run]
          split <;> simp_all
        | trap =>
          simp only [sameExit, beq_iff_eq] at hx; subst hx; rfl
        | ret vs =>
          simp only [sameExit, beq_iff_eq] at hx; subst hx
          simp only [run, Option.map_some]
          split
          · simp only [Result.with_, List.map_append, List.map_map]
            rw [← hl]; rfl
          · rfl
        | enter a pos t j =>
          simp only [sameExit, beq_iff_eq] at hx; subst hx
          simp only [run]
          cases h : E.call s.world (some "rt_try_enter") [s.val a] pos with
          | thrown v w => rfl
          | stop w => rfl
          | ret v w =>
            have := to_ t _ (hr.enter h) (by rw [← hl]; simp only [hp, kill_nil])
            simp only [hp, hq] at this ⊢
            exact this

theorem bridge_sound {P Q : Prog} {kept : List Nat} (h : bridge P Q kept = true) {s : State E} (hh : HeadersOk P (begin_ P s)) (r : Result E) :
    EndsWith Q (begin_ Q s) r ↔ ∃ r', EndsWith P (begin_ P s) r' ∧ r = r'.with_ (kept.map s.loc) := by
  have e : ∀ n, run Q n (begin_ Q s).1 (begin_ Q s).2.1 s = (run P n (begin_ P s).1 (begin_ P s).2.1 s).map (Result.with_ (kept.map s.loc)) := by
    intro n
    have h' := h
    simp only [bridge, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h'
    obtain ⟨⟨_, hsize⟩, hb⟩ := h'
    by_cases hz : P.blocks.size = 0
    · have h1 : begin_ P s = ([], .trap, s) := by simp [begin_, at_, hz]; exact ⟨rfl, rfl⟩
      have h2 : begin_ Q s = ([], .trap, s) := by simp [begin_, at_, ← hsize, hz]; exact ⟨rfl, rfl⟩
      rw [h1, h2]; cases n <;> rfl
    · have hb := hb (P.blocks.size - 1) (by omega)
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      refine bridge_run h hh _ n .start (by simp only [begin_, at_, ← hsize]; exact h1) ?_ (by simp only [begin_, at_, ← hsize]; exact h3) rfl
      intro o ho d hd hm
      have := h2 o ho
      rw [hd] at this; simp at this; exact this hm
  constructor
  · rintro ⟨n, hn⟩
    have hn : run Q n (begin_ Q s).1 (begin_ Q s).2.1 s = some r := hn
    rw [e n, Option.map_eq_some_iff] at hn
    obtain ⟨r', h1, h2⟩ := hn
    exact ⟨r', ⟨n, h1⟩, h2.symm⟩
  · rintro ⟨r', ⟨n, hn⟩, rfl⟩
    have hn : run P n (begin_ P s).1 (begin_ P s).2.1 s = some r' := hn
    exact ⟨n, by show run Q n (begin_ Q s).1 (begin_ Q s).2.1 s = _; rw [e n, hn]; rfl⟩

/-! ## A function -/

/-- Two programs that end in the same way from the same registers and the same memory, and never `wrong`: with a return inside a try, or by
leaving a try that is not active. -/
def Agree (S T : Prog) : Prop :=
  ∀ (E : Env) (s : State E), s.tries = [] → (∀ r, EndsWith S (begin_ S s) r ↔ EndsWith T (begin_ T s) r) ∧ ¬ EndsWith S (begin_ S s) .wrong

theorem Agree.trans {S P T : Prog} (h : Agree S P) (h' : Agree P T) : Agree S T := fun E s hs =>
  ⟨fun r => ((h E s hs).1 r).trans ((h' E s hs).1 r), (h E s hs).2⟩

theorem checkOpt_sound {f : Fn} (h : checkOpt f = .ok ()) : ∃ S P, f.before.prog false [] = .ok S ∧ f.after.prog false [] = .ok P ∧ Agree S P := by
  simp only [checkOpt, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i S hS
  split at h
  · simp at h
  rename_i P hP
  split at h
  · simp at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hsame
  exact ⟨S, P, hS, hP, fun E s hs => same_sound h (by simpa using hsame) s hs⟩

theorem checkTidy_sound {f : Fn} (h : checkTidy f = .ok ()) : ∃ S P, f.after.prog false [] = .ok S ∧ f.tidy.prog false [] = .ok P ∧ Agree S P := by
  simp only [checkTidy, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i S hS
  split at h
  · simp at h
  rename_i P hP
  split at h
  · simp at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hsame
  exact ⟨S, P, hS, hP, fun E s hs => same_sound h (by simpa using hsame) s hs⟩

/-- The machine code T, entered at its block `entry`, does what S does. For every environment and every state of the machine at the entry there
is a state of S with the same memory, in which the parameters hold what the calling convention put into their places (`start`), and from
there on: S never ends `wrong`, and T ends with r if and only if S does, and besides it gives back the registers `kept` as it found them.
`HeadersOk` is the assumption on the instructions, `I`. -/
def Runs (I S T : Prog) (entry : Nat) (start : List (Nat × Nat)) (kept : List Nat) : Prop :=
  ∀ (E : Env) (m : State E), m.tries = [] →
    ∃ s : State E, s.world = m.world ∧ s.tries = [] ∧ (∀ l r, (l, r) ∈ start → s.loc r = m.loc l) ∧ ¬ EndsWith S (begin_ S s) .wrong ∧
      (HeadersOk I (begin_ I s) → ∀ r, EndsWith T (at_ T entry m) r ↔ ∃ r', EndsWith S (begin_ S s) r' ∧ r = r'.with_ (kept.map m.loc))

/-- S and P agree, P and Q are two readings of the same instructions, and T is accepted as the code of Q. -/
theorem code_sound {S P Q T : Prog} {cs : Cuts} {entry : Nat} {start : List (Nat × Nat)} {stay : Nat × Nat → Bool} {kept : List Nat}
    (ha : Agree S P) (hb : bridge P Q (kept.map keptReg) = true) (h : accept Q T cs entry start stay = .ok ())
    (hs : ∀ l ∈ kept, (l, keptReg l) ∈ start) : Runs P S T entry start kept := by
  intro E m hm
  obtain ⟨s, h1, h2, h3, h4⟩ := start_sound h m hm
  refine ⟨s, h1, h2, h3, (ha E s h2).2, fun hh r => ?_⟩
  have hk : (kept.map keptReg).map s.loc = kept.map m.loc := by
    rw [List.map_map]; exact List.map_congr_left fun l hl => h3 l (keptReg l) (hs l hl)
  rw [← h4 r, bridge_sound hb hh r, hk]
  exact exists_congr fun r' => and_congr_left fun _ => ((ha E s h2).1 r').symm

theorem mem_start {l : Nat} {kept : List Nat} (a : List (Nat × Nat)) (h : l ∈ kept) : (l, keptReg l) ∈ a ++ kept.map fun l => (l, keptReg l) :=
  List.mem_append_right _ (List.mem_map.2 ⟨l, h, rfl⟩)

/-- **What `zcheck` says about a function.** If `checkFn f` is `ok`, then the machine code of f for ARM64 does what the instructions before
`optimize` say. -/
theorem checkFn_sound {f : Fn} (h : checkFn f = .ok ()) : ∃ (S P T : Prog) (entry : Nat) (sites : List (Nat × Nat)),
    f.before.prog false [] = .ok S ∧ f.after.prog false [] = .ok P ∧ armProg f = .ok (T, entry, sites) ∧
    Runs P S T entry (armStart f) keptLocs := by
  simp only [checkFn, bind, Except.bind] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp at h
  rename_i hopt
  obtain ⟨S, P, hS, hP, h1⟩ := checkOpt_sound hopt
  simp only [checkArm, bind, Except.bind, hP] at h
  split at h
  · simp at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hbridge
  split at h
  · simp at h
  rename_i t hT
  obtain ⟨T, entry, sites⟩ := t
  simp only at h
  split at h
  · simp at h
  exact ⟨S, P, T, entry, sites, hS, hP, hT, code_sound h1 (by simpa using hbridge) h fun l => mem_start _⟩

/-- **The same for x86-64.** Between the instructions before `optimize` and the machine code stand those after `optimize`, and those that
`x86_tidy` and `x86_lower` make of them, for which the assumption on headers is made. -/
theorem checkX86_sound {f : Fn} (h : checkX86 f = .ok ()) : ∃ (S P T : Prog) (entry : Nat) (sites : List (Nat × Nat)),
    f.before.prog false [] = .ok S ∧ f.tidy.prog false [] = .ok P ∧ x86Prog f = .ok (T, entry, sites) ∧
    Runs P S T entry (x86Start f) xKept := by
  simp only [checkX86, bind, Except.bind] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp at h
  rename_i hopt
  split at h
  · simp at h
  rename_i htidy
  obtain ⟨S, A, hS, hA, h1⟩ := checkOpt_sound hopt
  obtain ⟨A', P, hA', hP, h2⟩ := checkTidy_sound htidy
  rw [hA] at hA'; cases hA'
  simp only [checkCode, bind, Except.bind, hP] at h
  split at h
  · simp at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hbridge
  split at h
  · simp at h
  rename_i t hT
  obtain ⟨T, entry, sites⟩ := t
  simp only at h
  split at h
  · simp at h
  exact ⟨S, P, T, entry, sites, hS, hP, hT, code_sound (h1.trans h2) (by simpa using hbridge) h fun l => mem_start _⟩

end Zepto
