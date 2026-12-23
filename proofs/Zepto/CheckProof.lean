import Zepto.WalkProof
import Zepto.CheckX86
/-! What `zcheck` accepts is right: the machine code of a function does what the instructions before `optimize` say. -/
namespace Zepto

variable {E : Env}

/-! ## accept -/

theorem badCut_none {w : Pair} {cs : Cuts} (h : badCut w cs = none) {j : Nat} {c : Cut} (hc : cs[j]? = some (some c)) :
    ∃ u, checkCut w cs j c = .ok u := by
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

variable {S T : Prog} {cs : Cuts} {entry : Nat} {start : List (Nat × Nat)} {hs : Option Heads} {pure stays : Bool} {u : Unit}

theorem accept_ok (h : accept S T cs entry start hs pure stays = .ok u) :
    ∃ c, cs[entry]? = some (some c) ∧ Checked (pairOf S T cs hs pure stays) cs ∧ entryOk S c start = true := by
  unfold accept at h
  split at h
  · simp at h
  rename_i c hc
  split at h
  · simp at h
  rename_i hk
  split at h
  · simp at h
  rename_i he
  split at h
  · simp at h
  rename_i hh
  split at h
  · simp at h
  rename_i hb
  have hk : S.killed = [] := by simpa using hk
  refine ⟨c, ?_, ⟨hk, rfl, ?_, fun j c hc => badCut_none hb hc⟩, by simpa using he⟩
  · rw [Option.join_eq_some_iff] at hc; exact hc
  · intro l hl
    have hl : hs = some l := hl
    subst hl
    show headsOk S l = true
    simpa using hh

/-- Started with the same registers. -/
theorem same_sound (h : accept S T cs entry [] hs pure stays = .ok u)
    (hc : ((cs[entry]?).join.any fun c => c.facts.isEmpty && c.rel.all fun (l, t) => t == .reg l) = true) {s : State E} (ht : s.tries = [])
    (hh : hs ≠ none → HeadersOk S (begin_ S s)) (hf : ¬ EndsWith S (begin_ S s) .fault) :
    (∀ r, EndsWith S (begin_ S s) r ↔ EndsWith T (at_ T entry s) r) ∧ ¬ EndsWith S (begin_ S s) .wrong := by
  obtain ⟨c, hc', hch, he⟩ := accept_ok h
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff] at he
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩, _⟩ := he
  simp only [hc', Option.join_some, Option.any_some, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
  have ht : c.True cs.pos s s :=
    { world := rfl, facts := by simp [hc.1], catches := by simp [h3], tries := by rw [h2, ht]; trivial
      rel := by intro l t hm; have := hc.2 _ hm; simp only at this; subst this; rfl }
  have e : c.conf S s = begin_ S s := by simp only [Cut.conf, h1, List.drop_zero]; rfl
  have hr : Reach S (begin_ S s) c.at_.1 (c.conf S s) := by rw [e, h1]; exact .start
  have h7 := fun r => checked_sound (c0 := begin_ S s) hch hh hc' ht hr (e ▸ hf) r
  have h8 := checked_ends (c0 := begin_ S s) hch hh hc' ht hr
  exact ⟨fun r => e ▸ h7 r, e ▸ h8⟩

/-- Started where the code of a function begins: the claims there only say in which place of the machine a register of the source is. -/
theorem start_sound (h : accept S T cs entry start none pure stays = .ok u) : ∃ place : Nat → Nat, (∀ l r, (l, r) ∈ start → place r = l) ∧
    ∀ (E : Env) (m : State E), m.tries = [] → let s : State E := { m with loc := fun r => m.loc (place r) }
      ¬ EndsWith S (begin_ S s) .fault →
        (∀ r, EndsWith S (begin_ S s) r ↔ EndsWith T (at_ T entry m) r) ∧ ¬ EndsWith S (begin_ S s) .wrong := by
  obtain ⟨c, hc, hch, he⟩ := accept_ok h
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, List.isEmpty_iff, List.contains_iff_mem] at he
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := he
  have free {r : Nat} (hr : c.given r = false) : c.facts.find? (·.1 == r) = none := by
    rw [List.find?_eq_none]; intro x hx hx'
    simp only [Cut.given, List.any_eq_false] at hr
    exact hr x hx hx'
  have rel {l : Nat} {t : Term} (hm : (l, t) ∈ c.rel) : ∃ r, t = .reg r ∧ c.place r = l := by
    have := h5 _ hm
    simp only at this
    split at this
    · rename_i r
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
      exact ⟨r, rfl, by simp only [Cut.place, free this.1, this.2]⟩
    · simp at this
  refine ⟨c.place, fun l r hm => ?_, fun E m hm => ?_⟩
  · obtain ⟨r', hr, hl⟩ := rel (h4 _ hm)
    cases hr; exact hl
  · intro s hf
    have ht : c.True cs.pos s m :=
      { world := rfl, catches := by simp [h3], tries := by rw [h2]; show TriesOk _ _ _ m.tries m.tries; rw [hm]; trivial
        facts := by
          intro r t hm
          have := h6 _ hm
          simp only at this
          split at this
          · rename_i r'
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
            show m.loc (c.place r) = m.loc (c.place r')
            simp only [Cut.place, this.2, free this.1]
          · simp at this
        rel := by
          intro l t hm
          obtain ⟨r, rfl, hr⟩ := rel hm
          show m.loc l = m.loc (c.place r)
          rw [hr] }
    have e : c.conf S s = begin_ S s := by simp only [Cut.conf, h1, List.drop_zero]; rfl
    have hr : Reach S (begin_ S s) c.at_.1 (c.conf S s) := by rw [e, h1]; exact .start
    exact ⟨fun r => e ▸ checked_sound (c0 := begin_ S s) hch (fun h => absurd rfl h) hc ht hr (e ▸ hf) r,
      e ▸ checked_ends (c0 := begin_ S s) hch (fun h => absurd rfl h) hc ht hr⟩

/-! ## Calls that only compute -/

def pureConf (c : Conf E) : Conf E := (c.1.map Op.pure, c.2.1, c.2.2)

theorem pure_at (P : Prog) (j : Nat) (s : State E) : at_ P.pure j s = pureConf (at_ P j s) := by
  have : P.pure.blocks[j]! = { P.blocks[j]! with ops := P.blocks[j]!.ops.map Op.pure } := by
    by_cases hj : j < P.blocks.size
    · have hj' : j < P.pure.blocks.size := by simpa [Prog.pure] using hj
      rw [getElem!_pos P.blocks j hj, getElem!_pos P.pure.blocks j hj']; simp [Prog.pure]
    · have hj' : ¬ j < P.pure.blocks.size := by simpa [Prog.pure] using hj
      rw [getElem!_neg P.blocks j hj, getElem!_neg P.pure.blocks j hj']; rfl
  simp only [at_, this, pureConf]

theorem pure_step {P : Prog} (hk : P.killed = []) (c : Conf E) : step P.pure (pureConf c) = (step P c).map pureConf := by
  have hk' : P.pure.killed = [] := hk
  obtain ⟨ops, x, s⟩ := c
  have thr (v : W) (w : E.World) : throw_ P.pure v w s = (throw_ P v w s).map pureConf := by
    unfold throw_
    cases s.tries with
    | nil => rfl
    | cons a l => obtain ⟨_, h⟩ := a; simp only [Except.map, pure_at, hk, hk']
  have fnd (l : List Nat) : s.finds P.pure l = s.finds P l := rfl
  cases ops with
  | cons op r =>
    show step P.pure (op.pure :: r.map Op.pure, x, s) = _
    rw [(step_pure hk' op _ x s).1]
    by_cases hf : s.fine op.reads = true
    · rw [step_act (P := P) (c := (op :: r, x, s)) hf, step_act (P := P.pure) (c := (op :: r.map Op.pure, x, s)) hf]
      cases op with
      | set d e => rfl
      | any d => rfl
      | store n a v => simp only [act]; split <;> rfl
      | guard c sym args pos =>
        simp only [act, fnd]
        split
        · rfl
        · split
          · exact thr _ _
          · rfl
          · rfl
      | call f args dst pos seen =>
        simp only [act, fnd]
        split
        · exact thr _ _
        · rfl
        · split
          · simp only [hk, hk']; rfl
          · rfl
    · rw [step_fault (P := P) (c := (op :: r, x, s)) hf, step_fault (P := P.pure) (c := (op :: r.map Op.pure, x, s)) hf]; rfl
  | nil =>
    show step P.pure ([], x, s) = _
    by_cases hf : s.fine x.reads = true
    · rw [step_act (P := P) (c := ([], x, s)) hf, step_act (P := P.pure) (c := ([], x, s)) hf]
      cases x with
      | nowhere => rfl
      | jmp t => simp only [act, pure_at]; rfl
      | br e t f => simp only [act, pure_at]; rfl
      | ret k vs => rfl
      | trap => rfl
      | enter a pos t h =>
        simp only [act]
        split
        · rfl
        · split
          · simp only [pure_at, hk, hk']; rfl
          · rfl
          · rfl
    · rw [step_fault (P := P) (c := ([], x, s)) hf, step_fault (P := P.pure) (c := ([], x, s)) hf]; rfl

theorem pure_ends {P : Prog} (hk : P.killed = []) (s : State E) (r : Result E) :
    EndsWith P.pure (at_ P.pure (P.pure.blocks.size - 1) s) r ↔ EndsWith P (begin_ P s) r := by
  have e : ∀ n (c : Conf E), run P.pure n (pureConf c) = run P n c := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      simp only [run, pure_step hk]
      cases step P c with
      | error r => rfl
      | ok c' => exact ih c'
  have h : P.pure.blocks.size = P.blocks.size := by simp [Prog.pure]
  unfold EndsWith
  rw [h, pure_at]
  exact exists_congr fun n => by rw [e]; rfl

/-! ## With and without marks -/

/-- Without a fault the operation without marks does the same. -/
theorem sameOp_step {Q : Prog} {o o' : Op} (h : sameOp o o' = true) {s : State E} (hf : s.fine o.reads = true) (r : List Op) (x : Exit) :
    step Q (o' :: r, x, s) = act Q (o :: r, x, s) := by
  unfold sameOp at h
  split at h
  · rename_i d e a d' e' a'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Op.reads, Term.reads, State.fine, List.all_cons, Bool.and_eq_true, Access.map] at hf
    obtain ⟨h1, h2⟩ := E.hdr_load _ _ hf.1
    rw [step_act (by simp only [nextReads, Op.reads, Term.reads, State.fine, List.all_cons, Bool.and_eq_true, Access.map]; exact ⟨h2, hf.2⟩)]
    simp only [act, State.val, Term.val]
    simp only [State.val] at h1
    rw [h1]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [step_act (by exact hf)]; rfl
  · simp only [beq_iff_eq] at h; subst h
    exact step_act hf

/-- What an operation does in two programs in which calls change no locations. -/
theorem act_same {P Q : Prog} (hp : P.killed = []) (hq : Q.killed = []) (hw : P.wanted = Q.wanted) {kept : List Nat} (he : excLoc ∉ kept) {o : Op}
    (ho : ∀ d, o.dst? = some d → d ∉ kept) (r r' : List Op) (x x' : Exit) (s : State E) :
    (∃ s', act P (o :: r, x, s) = .ok (r, x, s') ∧ act Q (o :: r', x', s) = .ok (r', x', s') ∧ kept.map s'.loc = kept.map s.loc) ∨
    (∃ j s', act P (o :: r, x, s) = .ok (at_ P j s') ∧ act Q (o :: r', x', s) = .ok (at_ Q j s') ∧ kept.map s'.loc = kept.map s.loc) ∨
    ∃ q, act P (o :: r, x, s) = .error q ∧ act Q (o :: r', x', s) = .error q ∧ ∀ l, q.with_ l = q := by
  have hset : ∀ (d : Option Nat) (v : W), (∀ x, d = some x → x ∉ kept) → kept.map (setDst s.loc d v) = kept.map s.loc := by
    intro d v hd
    refine List.map_congr_left fun r hr => ?_
    cases d with
    | none => rfl
    | some x =>
      simp only [setDst, setLoc]
      rw [ite_eq_right]; intro hx; subst hx; exact hd _ rfl hr
  have thr (v : W) (w : E.World) : (∃ j s', throw_ P v w s = .ok (at_ P j s') ∧ throw_ Q v w s = .ok (at_ Q j s') ∧ kept.map s'.loc = kept.map s.loc) ∨
      ∃ q, throw_ P v w s = .error q ∧ throw_ Q v w s = .error q ∧ ∀ l, q.with_ l = q := by
    unfold throw_
    cases s.tries with
    | nil => exact .inr ⟨_, rfl, rfl, fun _ => rfl⟩
    | cons a l =>
      obtain ⟨_, h⟩ := a
      simp only [hp, hq, kill_nil]
      exact .inl ⟨h, _, rfl, rfl, hset (some excLoc) v (by intro x hx; cases hx; exact he)⟩
  have find (f : Option String) (args : List W) (pos : Site) (l : List Nat) :
      E.call s.world f args pos (s.finds Q l) = E.call s.world f args pos (s.finds P l) := by simp only [State.finds, hw]
  cases o with
  | set d e => exact .inl ⟨_, rfl, rfl, hset (some d) _ ho⟩
  | any d => exact .inl ⟨_, rfl, rfl, hset (some d) _ ho⟩
  | store n a v =>
    simp only [act]
    split
    · exact .inl ⟨_, rfl, rfl, rfl⟩
    · exact .inr (.inr ⟨_, rfl, rfl, fun _ => rfl⟩)
  | guard c sym args pos =>
    simp only [act, find]
    split
    · exact .inl ⟨_, rfl, rfl, rfl⟩
    · split
      · exact .inr (thr _ _)
      · exact .inr (.inr ⟨_, rfl, rfl, fun _ => rfl⟩)
      · exact .inr (.inr ⟨_, rfl, rfl, fun _ => rfl⟩)
  | call f args dst pos seen =>
    simp only [act, find]
    split
    · exact .inr (thr _ _)
    · exact .inr (.inr ⟨_, rfl, rfl, fun _ => rfl⟩)
    · split
      · simp only [hp, hq, kill_nil]
        exact .inl ⟨_, rfl, rfl, hset dst _ ho⟩
      · exact .inr (.inr ⟨_, rfl, rfl, fun _ => rfl⟩)

/-- The places of the two programs that belong together. -/
structure Beside (kept : List Nat) (l : List W) (c c' : Conf E) : Prop where
  ops : sameOps c.1 c'.1 = true
  sets : ∀ o ∈ c.1, ∀ d, o.dst? = some d → d ∉ kept
  exit : sameExit kept c.2.1 c'.2.1 = true
  state : c'.2.2 = c.2.2
  kept : kept.map c.2.2.loc = l

theorem bridge_run {P Q : Prog} {kept : List Nat} (h : bridge P Q kept = true) (l : List W) : ∀ n {c c' : Conf E}, Beside kept l c c' →
    ¬ EndsWith P c .fault → run Q n c' = (run P n c).map (Result.with_ l) := by
  simp only [bridge, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.isEmpty_iff, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hq⟩, he⟩, hw⟩, hsize⟩, hb⟩ := h
  have he : excLoc ∉ kept := by intro h; rw [← List.contains_iff_mem] at h; rw [he] at h; exact Bool.noConfusion h
  -- the blocks go together, those that do not exist, too
  have block {j : Nat} {s : State E} (hl : kept.map s.loc = l) : Beside kept l (at_ P j s) (at_ Q j s) := by
    by_cases hj : j < P.blocks.size
    · have := hb j hj
      refine ⟨this.1.1, ?_, this.2, rfl, hl⟩
      intro o ho d hd hm
      have := this.1.2 o ho
      rw [hd] at this; simp at this; exact this hm
    · have h1 : P.blocks[j]! = default := by rw [getElem!_neg]; exact hj
      have h2 : Q.blocks[j]! = default := by rw [getElem!_neg]; rw [← hsize]; exact hj
      refine ⟨?_, ?_, ?_, rfl, hl⟩ <;> simp only [at_, h1, h2]
      · rfl
      · intro o ho; simp [default, instInhabitedBlock.default] at ho
      · rfl
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro c c' hc hf
    -- one step of both, then the rest
    have ok {d d' : Conf E} (h1 : step P c = .ok d) (h2 : step Q c' = .ok d') (hd : Beside kept l d d') :
        run Q (n + 1) c' = (run P (n + 1) c).map (Result.with_ l) := by
      simp only [run, h1, h2]
      exact ih hd fun ⟨m, hm⟩ => hf ⟨m + 1, by simp only [run, h1]; exact hm⟩
    have err {q : Result E} (h1 : step P c = .error q) (h2 : step Q c' = .error (q.with_ l)) :
        run Q (n + 1) c' = (run P (n + 1) c).map (Result.with_ l) := by simp only [run, h1, h2, Option.map_some]
    obtain ⟨ops, x, s⟩ := c
    obtain ⟨ops', x', s'⟩ := c'
    obtain ⟨hops, hset, hx, hs, hl⟩ := hc
    simp only at hops hset hx hs hl; subst hs
    have fine : s'.fine (nextReads ops x) = true := by
      by_cases h : s'.fine (nextReads ops x) = true
      · exact h
      · exact absurd ⟨1, by simp only [run, step_fault (P := P) (c := (ops, x, s')) h]⟩ hf
    have hP := step_act (P := P) (c := (ops, x, s')) fine
    cases ops with
    | cons o r =>
      cases ops' with
      | nil => simp [sameOps] at hops
      | cons o' r' =>
        simp only [sameOps, Bool.and_eq_true] at hops
        have hQ := sameOp_step (Q := Q) hops.1 fine r' x'
        rcases act_same hp hq hw he (hset o (by simp)) r r' x x' s' with ⟨t, h1, h2, h3⟩ | ⟨j, t, h1, h2, h3⟩ | ⟨q, h1, h2, h3⟩
        · exact ok (hP.trans h1) (hQ.trans h2) ⟨hops.2, fun o ho => hset o (List.mem_cons_of_mem _ ho), hx, rfl, h3.trans hl⟩
        · exact ok (hP.trans h1) (hQ.trans h2) (block (h3.trans hl))
        · exact err (hP.trans h1) (by rw [h3 l]; exact hQ.trans h2)
    | nil =>
      cases ops' with
      | cons => simp [sameOps] at hops
      | nil =>
        by_cases hret : ∃ k vs, x = .ret k vs
        · obtain ⟨k, vs, rfl⟩ := hret
          simp only [sameExit, beq_iff_eq] at hx; subst hx
          have fine' : s'.fine (nextReads [] (.ret k (vs ++ kept.map .reg))) = true := by
            have : (kept.map Term.reg).flatMap Term.reads = [] := by simp [List.flatMap_map, Term.reads]
            simp only [nextReads, Exit.reads, List.flatMap_append, this, List.append_nil]; exact fine
          have hQ := step_act (P := Q) (c := ([], .ret k (vs ++ kept.map .reg), s')) fine'
          refine err hP (hQ.trans ?_)
          simp only [act]
          split
          · simp only [Result.with_, List.map_append, List.map_map]
            rw [← hl]; rfl
          · rfl
        · have hx : x' = x := by cases x <;> simp_all [sameExit]
          subst hx
          have hQ := step_act (P := Q) (c := ([], x', s')) fine
          cases x' with
          | nowhere => exact err hP hQ
          | jmp t => exact ok hP hQ (block hl)
          | br e t f => exact ok hP hQ (block hl)
          | trap => exact err hP hQ
          | ret k vs => exact absurd ⟨_, _, rfl⟩ hret
          | enter a pos t j =>
            simp only [act, hp, hq, kill_nil] at hP hQ
            split at hP
            · rename_i hc; rw [hc] at hQ; exact err hP hQ
            · rename_i hc
              rw [ite_eq_right hc] at hQ
              cases hr : E.call s'.world (some "rt_try_enter") [s'.val a] pos [] with
              | ret v w => rw [hr] at hP hQ; exact ok hP hQ (block hl)
              | thrown v w => rw [hr] at hP hQ; exact err hP hQ
              | stop w => rw [hr] at hP hQ; exact err hP hQ

theorem bridge_sound {P Q : Prog} {kept : List Nat} (h : bridge P Q kept = true) {s : State E} (hf : ¬ EndsWith P (begin_ P s) .fault) (r : Result E) :
    EndsWith Q (begin_ Q s) r ↔ ∃ r', EndsWith P (begin_ P s) r' ∧ r = r'.with_ (kept.map s.loc) := by
  have hc : Beside kept (kept.map s.loc) (begin_ P s) (begin_ Q s) := by
    have h' := h
    simp only [bridge, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h'
    obtain ⟨⟨_, hsize⟩, hb⟩ := h'
    by_cases hz : P.blocks.size = 0
    · have h1 : begin_ P s = ([], .nowhere, s) := by simp [begin_, at_, hz]; exact ⟨rfl, rfl⟩
      have h2 : begin_ Q s = ([], .nowhere, s) := by simp [begin_, at_, ← hsize, hz]; exact ⟨rfl, rfl⟩
      rw [h1, h2]; exact ⟨rfl, by simp, by rfl, rfl, rfl⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hb (P.blocks.size - 1) (by omega)
      refine ⟨by simp only [begin_, at_, ← hsize]; exact h1, ?_, by simp only [begin_, at_, ← hsize]; exact h3, rfl, rfl⟩
      intro o ho d hd hm
      have := h2 o ho
      rw [hd] at this; simp at this; exact this hm
  have e := fun n => bridge_run h _ n hc hf
  constructor
  · rintro ⟨n, hn⟩
    rw [e n, Option.map_eq_some_iff] at hn
    obtain ⟨r', h1, h2⟩ := hn
    exact ⟨r', ⟨n, h1⟩, h2.symm⟩
  · rintro ⟨r', ⟨n, hn⟩, rfl⟩
    exact ⟨n, by rw [e n, hn]; rfl⟩

/-! ## The lists for the collector -/

theorem mem_need {op : Op} {ct l : Std.HashSet Nat} {r : Nat} : (r ∈ op.uses ∧ ∀ d e, op = .set d e → e.reads = [] → d ∈ l ∨ d ∈ ct) ∨ (r ∈ l ∧ op.dst? ≠ some r) →
    r ∈ op.need ct l := by
  have ins {l' : Std.HashSet Nat} {us : List Nat} (h : r ∈ us ∨ r ∈ l') : r ∈ l'.insertMany us := by
    rw [Std.HashSet.mem_insertMany_list, List.contains_iff_mem]; exact h.symm
  have er {d : Nat} (h : r ∈ l) (hd : ¬ d = r) : r ∈ l.erase d := by
    rw [Std.HashSet.mem_erase]; exact ⟨by simpa using hd, h⟩
  intro h
  unfold Op.need
  split
  · rename_i d e
    split
    · rename_i hc
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', Std.HashSet.contains_eq_false_iff_not_mem] at hc
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · rcases h d e rfl hc.1.1.2 with h | h
        · exact absurd h hc.1.2
        · exact absurd h hc.2
      · exact h
    · rcases h with ⟨h, _⟩ | ⟨h, hd⟩
      · exact ins (.inl h)
      · exact ins (.inr (er h (by simpa [Op.dst?] using hd)))
  · rcases h with ⟨h, _⟩ | ⟨h, hd⟩
    · exact ins (.inl h)
    · refine ins (.inr ?_)
      split
      · rename_i d hd'
        exact er h (by rintro rfl; exact hd hd')
      · exact h

variable {ps : List Nat} {fl ap : Nat → Bool} {cl : List Nat} {needs : Array (Std.HashSet Nat)} {ct c : Std.HashSet Nat}

/-- What is needed from a place on is in the set that `shownOps` gives, if that is so for the beginnings of the blocks. -/
theorem shownOps_needs {P : Prog} (h : shownOk P ps fl cl needs ct c = true) {r : Nat} {b : Block} {ops : List Op} (hw : Needs P r b ops) :
    ∀ ap, r ∈ (shownOps ap cl needs ct b ops).1 := by
  have h' := h
  simp only [shownOk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h'
  -- at the beginning of a block
  have block {r t : Nat} (hw : Needs P r P.blocks[t]! P.blocks[t]!.ops) (ih : ∀ ap, r ∈ (shownOps ap cl needs ct P.blocks[t]! P.blocks[t]!.ops).1) :
      r ∈ needs[t]! := by
    by_cases hj : t < P.blocks.size
    · exact Std.HashSet.contains_iff_mem.1 ((h'.2 t hj).1.2 r (Std.HashSet.mem_toList.2 (ih _)))
    · have : P.blocks[t]! = default := by rw [getElem!_neg]; exact hj
      rw [this] at hw
      cases hw with
      | exit hu => simp [default, instInhabitedBlock.default, Exit.uses] at hu
      | into hu _ => simp [default, instInhabitedBlock.default, Block.next, Exit.next] at hu
  intro ap
  induction hw generalizing ap with
  | here hu he => exact mem_need (.inl ⟨hu, fun d e h1 h2 => absurd h2 (he d e h1)⟩)
  | value hu _ ih => exact mem_need (.inl ⟨hu, fun d e h1 _ => by cases h1; exact .inl (ih ap)⟩)
  | @caught r b d e ops a pos t i j hu hx hw ih =>
    refine mem_need (.inl ⟨hu, fun d' e' h1 _ => ?_⟩)
    cases h1
    have hi : i < P.blocks.size := by
      by_cases hi : i < P.blocks.size
      · exact hi
      · rw [getElem!_neg P.blocks i hi] at hx; simp [default, instInhabitedBlock.default] at hx
    have h1 := (h'.2 i hi).2
    rw [hx] at h1
    simp only [Bool.and_eq_true, List.all_eq_true, Std.HashSet.mem_toList] at h1
    exact .inr (Std.HashSet.contains_iff_mem.1 (h1.2 d (block hw ih)).1)
  | over hd _ ih => exact mem_need (.inr ⟨ih ap, hd⟩)
  | exit hu => simp only [shownOps, Block.need, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_append]; exact .inl hu
  | @into r b t ht hw ih =>
    simp only [shownOps, Block.need, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_append, List.mem_flatMap, Std.HashSet.mem_toList]
    exact .inr ⟨t, ht, block hw ih⟩

theorem shownOps_ok {b : Block} : ∀ {before after : List Op},
    (shownOps ap cl needs ct b (before ++ after)).2 = true → (shownOps ap cl needs ct b after).2 = true := by
  intro before
  induction before with
  | nil => intro _ h; exact h
  | cons op r ih =>
    intro after h
    simp only [List.cons_append, shownOps, Bool.and_eq_true] at h
    exact ih h.1

theorem constantsOk_sound {P : Prog} (h : constantsOk P ps c = true) : Constants P ps c.contains := by
  simp only [constantsOk, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true, decide_eq_true_eq, Std.HashSet.mem_toList, Bool.not_eq_true'] at h
  intro r hr
  have hr' := Std.HashSet.contains_iff_mem.1 hr
  refine ⟨(h.1 r hr').1, by simpa using (h.1 r hr').2, fun i op ho hd => ?_⟩
  have hi : i < P.blocks.size := by
    by_cases hi : i < P.blocks.size
    · exact hi
    · rw [getElem!_neg P.blocks i hi] at ho; simp [default, instInhabitedBlock.default] at ho
  rw [getElem!_pos P.blocks i hi] at ho
  have := h.2 i hi op ho
  rw [hd] at this
  simp only [hr, Bool.not_true, Bool.false_or] at this
  split at this
  · cases hd; exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩
  · cases hd; exact ⟨_, rfl, .inr (.inl ⟨_, _, rfl⟩)⟩
  · cases hd; exact ⟨_, rfl, .inr (.inr ⟨_, rfl, this⟩)⟩
  · cases this

theorem shownOk_sound {P : Prog} {regs : List Nat} (h : shownOk P ps fl (regs.map keptReg) needs ct c = true) : Shown P ps fl regs := by
  have h' := h
  simp only [shownOk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h'
  have size {i : Nat} (hn : P.blocks[i]! ≠ default) : i < P.blocks.size := by
    by_cases hi : i < P.blocks.size
    · exact hi
    · exact absurd (by rw [getElem!_neg]; exact hi) hn
  have apart {r : Nat} (h1 : fl r = false) (h2 : c.contains r = false) (h3 : r ≠ excLoc) : ¬ ((fl r || c.contains r || r == excLoc) = true) := by
    simp [h1, h2, h3]
  refine ⟨c.contains, constantsOk_sound h'.1, ?_, ?_⟩
  · intro i before f args dst pos seen after ho hl r hw
    have hi := size (i := i) (by intro e; rw [e] at ho; simp [default, instInhabitedBlock.default] at ho)
    have := (h'.2 i hi).1.1
    rw [ho] at this
    have := (shownOps_ok this)
    simp only [shownOps, hl, Bool.false_or, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, Std.HashSet.mem_toList] at this
    rcases hw with ⟨⟨hw, hd⟩, h1, h2, h3⟩ | hw
    · rcases this.2.2 r (shownOps_needs h hw _) with (h4 | h4) | h4
      · exact absurd h4 hd
      · exact absurd (by simpa using h4) (apart h1 h2 h3)
      · exact h4
    · exact this.2.1 r hw
  · intro i a pos t j hx r hw
    have hi := size (i := i) (by intro e; rw [e] at hx; simp [default, instInhabitedBlock.default] at hx)
    have h1 := (h'.2 i hi).2
    rw [hx] at h1
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, Std.HashSet.mem_toList] at h1
    rcases hw with ⟨hw, h2, h3, h4⟩ | hw
    · have hj : j < P.blocks.size := by
        refine size fun e => ?_
        rw [e] at hw
        cases hw with
        | exit hu => simp [default, instInhabitedBlock.default, Exit.uses] at hu
        | into hu _ => simp [default, instInhabitedBlock.default, Block.next, Exit.next] at hu
      have h5 := Std.HashSet.contains_iff_mem.1 ((h'.2 j hj).1.2 r (Std.HashSet.mem_toList.2 (shownOps_needs h hw _)))
      rcases (h1.2 r h5).2 with h6 | h6
      · exact absurd (by simpa using h6) (apart h2 h3 h4)
      · exact h6
    · exact h1.1 r hw

/-! ## A function -/

/-- Started in the same state S and P end in the same way, and S never `wrong`. -/
def Agree (S P : Prog) (s : State E) : Prop :=
  (∀ r, EndsWith S (begin_ S s) r ↔ EndsWith P (begin_ P s) r) ∧ ¬ EndsWith S (begin_ S s) .wrong

@[simp] theorem show_size (P : Prog) (l : Lists) : (P.show l).blocks.size = P.blocks.size := by simp [Prog.show]

theorem checkStep_sound {P : Prog} {l l' : Lists} {float : Nat → Bool} {cuts : Pair → Except String Cuts} (h : checkStep S l P float hs cuts = .ok l')
    {s : State E} (ht : s.tries = []) (hh : hs ≠ none → HeadersOk (S.show l) (begin_ (S.show l) s))
    (hf : ¬ EndsWith (S.show l) (begin_ (S.show l) s) .fault) : Agree (S.show l) (P.show l') s := by
  simp only [checkStep, bind, Except.bind] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hk
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hsame
  split at h
  · simp at h
  rename_i hacc
  cases h
  obtain ⟨h1, h2⟩ := same_sound hacc (by simpa using hsame) ht hh hf
  have := fun r => pure_ends (P := P.show l') (show P.killed = [] by simpa using hk) s r
  simp only [show (P.show l').pure.blocks.size = P.blocks.size by simp [Prog.pure]] at this
  exact ⟨fun r => (h1 r).trans (this r), h2⟩

theorem checkOpt_sound {f : Fn} {regs : List Nat} {l' : Lists} (h : checkOpt f regs = .ok l') : ∃ S P l, f.before.prog true [] = .ok S ∧
    f.after.prog true [] = .ok P ∧ Shown (S.show l) f.params f.before.isFloat regs ∧
    ∀ (E : Env) (s : State E), s.tries = [] → HeadersOk (S.show l) (begin_ (S.show l) s) → ¬ EndsWith (S.show l) (begin_ (S.show l) s) .fault →
      Agree (S.show l) (P.show l') s := by
  simp only [checkOpt, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i S hS
  split at h
  · simp at h
  rename_i P hP
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hshown
  exact ⟨S, P, _, hS, hP, shownOk_sound (by simpa using hshown), fun E s ht hh hf => checkStep_sound h ht (fun _ => hh) hf⟩

theorem checkTidy_sound {f : Fn} {regs : List Nat} {l l' : Lists} (h : checkTidy f regs l = .ok l') : ∃ S P, f.after.prog true [] = .ok S ∧ f.tidy.prog true [] = .ok P ∧
    ∀ (E : Env) (s : State E), s.tries = [] → ¬ EndsWith (S.show l) (begin_ (S.show l) s) .fault → Agree (S.show l) (P.show l') s := by
  simp only [checkTidy, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i S hS
  split at h
  · simp at h
  rename_i P hP
  exact ⟨S, P, hS, hP, fun E s ht hf => checkStep_sound h ht (fun h => absurd rfl h) hf⟩

/-! ## The machine code -/

/-- S and the instructions agree, so S and the machine code do. -/
theorem checkMachine_sound {f : Fn} {code : Code} {l : Lists} {T : Prog} {sites : List (Nat × Nat)} {kept regs : List Nat} {homes : Prog → Homes}
    (h : checkMachine f code l T entry sites kept regs start homes stays = .ok ()) (hs : ∀ l ∈ kept, (l, keptReg l) ∈ start) :
    ∃ P l', code.prog true [] = .ok P ∧ Rooted (T.show l') regs = true ∧
      ∀ S, (∀ (E : Env) (s : State E), s.tries = [] → HeadersOk S (begin_ S s) → ¬ EndsWith S (begin_ S s) .fault → Agree S (P.show l) s) →
        Runs S (T.show l') entry start kept := by
  simp only [checkMachine, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i P hP
  split at h
  · simp at h
  rename_i Q hQ'
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hb
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hroot
  split at h
  · simp at h
  -- how the lists were found does not matter
  revert hroot h
  generalize listsOfCode Q T _ _ _ _ _ = l'
  intro hroot h
  obtain ⟨place, hp, hT⟩ := start_sound h
  refine ⟨P, l', hP, by simpa using hroot, fun S ha => ⟨place, hp, fun E m hm => ?_⟩⟩
  intro s hh hf
  obtain ⟨h1, h2⟩ := ha E s hm hh hf
  have hfP : ¬ EndsWith (P.show l) (begin_ (P.show l) s) .fault := fun x => hf ((h1 _).2 x)
  have hQ := bridge_sound (by simpa using hb) hfP
  have hk : (kept.map keptReg).map s.loc = kept.map m.loc := by
    rw [List.map_map]; exact List.map_congr_left fun l hl => congrArg m.loc (hp l (keptReg l) (hs l hl))
  rw [hk] at hQ
  have hfQ : ¬ EndsWith (Q.show l) (begin_ (Q.show l) s) .fault := by
    intro x
    obtain ⟨r', h3, h4⟩ := (hQ _).1 x
    cases r' <;> simp [Result.with_] at h4
    exact hfP h3
  refine ⟨h2, fun r => ?_⟩
  rw [← (hT E m hm hfQ).1 r, hQ r]
  exact exists_congr fun r' => and_congr_left fun _ => (h1 r').symm

theorem mem_start {l : Nat} {kept : List Nat} (a : List (Nat × Nat)) (h : l ∈ kept) : (l, keptReg l) ∈ a ++ kept.map fun l => (l, keptReg l) :=
  List.mem_append_right _ (List.mem_map.2 ⟨l, h, rfl⟩)

/-- **What `zcheck` says about a function.** If `checkFn f` is `ok`, then the machine code T of f for ARM64 does what the instructions S before
`optimize` say, and at every call the collector finds what S still needs: S names it in its lists l, and T, in the lists l', the same values in
places where the collector looks. (`framesOk` is a test for what this statement does not speak of.) -/
theorem checkFn_sound {f : Fn} (h : checkFn f = .ok ()) : ∃ (S T : Prog) (entry : Nat) (sites : List (Nat × Nat)) (l l' : Lists),
    f.before.prog true [] = .ok S ∧ armProg f = .ok (T, entry, sites) ∧
    Runs (S.show l) (T.show l') entry (armStart f) keptLocs ∧
    Shown (S.show l) f.params f.before.isFloat armRoots ∧ Rooted (T.show l') armRoots = true ∧ framesOk f = true := by
  simp only [checkFn, bind, Except.bind] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hframes
  split at h
  · simp at h
  rename_i l1 hopt
  split at h
  · simp at h
  rename_i l2 htidy
  obtain ⟨S, A, l, hS, hA, hw, h1⟩ := checkOpt_sound hopt
  obtain ⟨A', B, hA', hB, h2⟩ := checkTidy_sound htidy
  rw [hA] at hA'; cases hA'
  simp only [checkArm, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i t hT
  obtain ⟨T, entry, sites⟩ := t
  obtain ⟨B', l', hB', hr, h3⟩ := checkMachine_sound h fun l => mem_start _
  rw [hB] at hB'; cases hB'
  refine ⟨S, T, entry, sites, l, l', hS, hT, h3 _ ?_, hw, hr, by simpa using hframes⟩
  intro E s ht hh hf
  obtain ⟨h5, h6⟩ := h1 E s ht hh hf
  obtain ⟨h7, _⟩ := h2 E s ht fun x => hf ((h5 _).2 x)
  exact ⟨fun r => (h5 r).trans (h7 r), h6⟩

/-- **The same for x86-64.** Between the instructions before `optimize` and the machine code stand those after `optimize`, and those that
`tidy` and `x86_lower` make of them. -/
theorem checkX86_sound {f : Fn} (h : checkX86 f = .ok ()) : ∃ (S T : Prog) (entry : Nat) (sites : List (Nat × Nat)) (l l' : Lists),
    f.before.prog true [] = .ok S ∧ x86Prog f = .ok (T, entry, sites) ∧
    Runs (S.show l) (T.show l') entry (x86Start f) xKept ∧
    Shown (S.show l) f.params f.before.isFloat xKept ∧ Rooted (T.show l') xKept = true ∧ framesOk f = true := by
  simp only [checkX86, bind, Except.bind] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hframes
  split at h
  · simp at h
  rename_i l1 hopt
  split at h
  · simp at h
  rename_i l2 htidy
  obtain ⟨S, A, l, hS, hA, hw, h1⟩ := checkOpt_sound hopt
  obtain ⟨A', B, hA', hB, h2⟩ := checkTidy_sound htidy
  rw [hA] at hA'; cases hA'
  simp only [checkCode, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i t hT
  obtain ⟨T, entry, sites⟩ := t
  obtain ⟨B', l', hB', hr, h3⟩ := checkMachine_sound h fun l => mem_start _
  rw [hB] at hB'; cases hB'
  refine ⟨S, T, entry, sites, l, l', hS, hT, h3 _ ?_, hw, hr, by simpa using hframes⟩
  intro E s ht hh hf
  obtain ⟨h5, h6⟩ := h1 E s ht hh hf
  obtain ⟨h7, _⟩ := h2 E s ht fun x => hf ((h5 _).2 x)
  exact ⟨fun r => (h5 r).trans (h7 r), h6⟩

end Zepto
