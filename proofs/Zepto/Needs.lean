import Zepto.WalkProof
/-! `Needs` leaves nothing out: with other values in all registers that it does not name, a program ends in the same way. So what the
collector must find (`Shown`) is all that the program can still make a difference with. -/
namespace Zepto

variable {E : Env} {P : Prog}

theorem val_same {s s' : State E} {t : Term} (hw : s'.world = s.world) (h : ∀ r ∈ t.regs, s'.loc r = s.loc r) : s'.val t = s.val t := by
  unfold State.val
  rw [hw]
  induction t with
  | reg r => exact h r (by simp [Term.regs])
  | lo _ _ a ih | op1 _ a ih | load _ _ a ih | hdr _ a ih => simp only [Term.val, ih h]
  | op2 _ a b iha ihb | find _ a b iha ihb =>
    simp only [Term.regs, List.mem_append] at h
    simp only [Term.val, iha fun r hr => h r (.inl hr), ihb fun r hr => h r (.inr hr)]
  | op3 _ a b c iha ihb ihc =>
    simp only [Term.regs, List.mem_append] at h
    simp only [Term.val, iha fun r hr => h r (.inl (.inl hr)), ihb fun r hr => h r (.inl (.inr hr)), ihc fun r hr => h r (.inr hr)]
  | _ => rfl

theorem fine_same {s s' : State E} (hw : s'.world = s.world) : ∀ {t : Term}, (∀ r ∈ t.regs, s'.loc r = s.loc r) → s'.fine t.reads = s.fine t.reads := by
  have app (a b : List (Access Term)) (s : State E) : s.fine (a ++ b) = (s.fine a && s.fine b) := List.all_append
  have one (a : Access Term) (l : List (Access Term)) (s : State E) : s.fine (a :: l) = (E.canRead s.world (a.map s.val) && s.fine l) := rfl
  intro t
  induction t with
  | lo _ _ a ih | op1 _ a ih => exact ih
  | load _ _ a ih | hdr _ a ih =>
    intro h
    have hv : s'.val a = s.val a := val_same hw h
    simp only [Term.reads, one, ih h, Access.map, hv, hw]
  | op2 _ a b iha ihb =>
    intro h; simp only [Term.regs, List.mem_append] at h
    simp only [Term.reads, app, iha fun r hr => h r (.inl hr), ihb fun r hr => h r (.inr hr)]
  | find _ a b iha ihb =>
    intro h; simp only [Term.regs, List.mem_append] at h
    have ha := fun r hr => h r (.inl hr)
    have hb := fun r hr => h r (.inr hr)
    simp only [Term.reads, one, app, iha ha, ihb hb, Access.map, val_same hw ha, val_same hw hb, hw]
  | op3 _ a b c iha ihb ihc =>
    intro h; simp only [Term.regs, List.mem_append] at h
    simp only [Term.reads, app, iha fun r hr => h r (.inl (.inl hr)), ihb fun r hr => h r (.inl (.inr hr)), ihc fun r hr => h r (.inr hr)]
  | _ => intro _; rfl

theorem vals_same {s s' : State E} {l : List Term} (hw : s'.world = s.world) (h : ∀ r ∈ l.flatMap Term.regs, s'.loc r = s.loc r) :
    l.map s'.val = l.map s.val ∧ s'.fine (l.flatMap Term.reads) = s.fine (l.flatMap Term.reads) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons t l ih =>
    simp only [List.flatMap_cons, List.mem_append] at h
    obtain ⟨h1, h2⟩ := ih fun r hr => h r (.inr hr)
    have ht := fun r hr => h r (.inl hr)
    refine ⟨by rw [List.map_cons, List.map_cons, h1, val_same hw ht], ?_⟩
    simp only [List.flatMap_cons, State.fine, List.all_append] at h2 ⊢
    rw [h2]; exact congrArg (· && _) (fine_same hw ht)

theorem keys_same {s s' : State E} {f : Option String} {args : List Term} (hw : s'.world = s.world) (h : ∀ r ∈ args.flatMap Term.regs, s'.loc r = s.loc r) :
    s'.fine (mapReads f args) = s.fine (mapReads f args) := by
  have key {m k : Term} (hm : m ∈ args) (hk : k ∈ args) : s'.fine [.key m k] = s.fine [.key m k] := by
    have v {t : Term} (ht : t ∈ args) : s'.val t = s.val t := val_same hw fun r hr => h r (List.mem_flatMap.2 ⟨t, ht, hr⟩)
    simp only [State.fine, List.all_cons, List.all_nil, Access.map, v hm, v hk, hw]
  unfold mapReads
  split <;> first | exact key (by simp) (by simp) | rfl

/-- A place in the text of P, block i, with a state that a run may have there. -/
structure Fits (P : Prog) (i : Nat) (c : Conf E) : Prop where
  text : ∃ before, P.blocks[i]!.ops = before ++ c.1 ∧ ∀ r v, numberIn r before.reverse = some v → c.2.2.loc r = v ∨ v = 1 ∧ c.2.2.loc r ≠ 0
  exit : c.2.1 = P.blocks[i]!.exit
  message : c.2.2.loc excLoc ≠ 0
  tries : ∀ a h, (a, h) ∈ c.2.2.tries → ∃ (j : Nat) (a : Term) (pos : Site) (t : Nat), P.blocks[j]!.exit = .enter a pos t h

/-- The states differ only in registers that nothing needs, neither what is left of block i nor the blocks to which an error would lead. -/
structure Alike (P : Prog) (i : Nat) (ops : List Op) (s s' : State E) : Prop where
  world : s'.world = s.world
  tries : s'.tries = s.tries
  clock : s'.clock = s.clock
  locs : ∀ r, Needs P r P.blocks[i]! ops → s'.loc r = s.loc r
  caught : ∀ a h, (a, h) ∈ s.tries → ∀ r, r ≠ excLoc → Needs P r P.blocks[h]! P.blocks[h]!.ops → s'.loc r = s.loc r

theorem needs_step (hE : ∀ w f args pos l, E.call w f args pos l = E.call w f args pos []) (hk : P.killed = [])
    (he : ∀ (i : Nat), ∀ op ∈ P.blocks[i]!.ops, op.dst? ≠ some excLoc) {i : Nat} {ops : List Op} {x : Exit} {s s' : State E}
    (F : Fits P i (ops, x, s)) (A : Alike P i ops s s') :
    (∃ q, step P (ops, x, s) = .error q ∧ step P (ops, x, s') = .error q) ∨
    ∃ j ops' x' t t', step P (ops, x, s) = .ok (ops', x', t) ∧ step P (ops, x, s') = .ok (ops', x', t') ∧ goes P i (ops, x, s) = j ∧
      Fits P j (ops', x', t) ∧ Alike P j ops' t t' := by
  obtain ⟨⟨before, hb, hnum⟩, hx, hm, htr⟩ := F
  simp only at hb hnum hx hm htr
  -- the beginning of a block
  have enter {j : Nat} {t t' : State E} (h1 : t.loc excLoc ≠ 0) (h2 : ∀ a h, (a, h) ∈ t.tries → ∃ (j : Nat) (a : Term) (pos : Site) (t : Nat), P.blocks[j]!.exit = .enter a pos t h)
      (h3 : Alike P j P.blocks[j]!.ops t t') : Fits P j (at_ P j t) ∧ Alike P j (at_ P j t).1 t t' := by
    refine ⟨⟨⟨[], rfl, ?_⟩, rfl, h1, h2⟩, h3⟩
    intro r v h
    simp only [List.reverse_nil, numberIn] at h
    split at h
    · rename_i hr; cases h; subst hr; exact .inr ⟨rfl, h1⟩
    · cases h
  -- an error
  have thr (v : W) (hv : v ≠ 0) (w : E.World) : (∃ q, throw_ P v w s = .error q ∧ throw_ P v w s' = .error q) ∨
      ∃ j t t', throw_ P v w s = .ok (at_ P j t) ∧ throw_ P v w s' = .ok (at_ P j t') ∧ (s.tries.map (·.2)).headD i = j ∧
        Fits P j (at_ P j t) ∧ Alike P j (at_ P j t).1 t t' := by
    unfold throw_
    rw [A.tries]
    cases ht : s.tries with
    | nil => exact .inl ⟨_, rfl, rfl⟩
    | cons a l =>
      obtain ⟨a, h⟩ := a
      refine .inr ⟨h, _, _, rfl, rfl, rfl, enter (by simpa only [setLoc, ite_true] using hv) (fun b g hg => htr b g (by rw [ht]; exact List.mem_cons_of_mem _ hg)) ?_⟩
      have loc {r : Nat} (hr : r = excLoc ∨ s'.loc r = s.loc r) : setLoc (s'.kill w P.killed) excLoc v r = setLoc (s.kill w P.killed) excLoc v r := by
        simp only [hk, kill_nil, setLoc]
        split
        · rfl
        · rename_i hne; exact hr.resolve_left hne
      refine ⟨rfl, rfl, by simp only [A.clock], fun r hr => loc ?_, fun b g hg r hr hn => loc (.inr (A.caught b g (by rw [ht]; exact List.mem_cons_of_mem _ hg) r hr hn))⟩
      by_cases h0 : r = excLoc
      · exact .inl h0
      · exact .inr (A.caught a h (by rw [ht]; exact List.mem_cons_self ..) r h0 hr)
  cases ops with
  | cons op ops =>
    -- one operation further in the block, where only its location has changed
    have on {t t' : State E} (hd : ∀ d, op.dst? = some d → (Needs P d P.blocks[i]! ops ∨ ∃ a h, (a, h) ∈ s.tries ∧ d ≠ excLoc ∧ Needs P d P.blocks[h]! P.blocks[h]!.ops) → t'.loc d = t.loc d)
        (h1 : ∀ r, op.dst? ≠ some r → t.loc r = s.loc r ∧ t'.loc r = s'.loc r) (h2 : ∀ d e, op = .set d e → t.loc d = s.val e)
        (h3 : ∀ a ∈ t.tries, a ∈ s.tries) (h4 : t'.world = t.world) (h5 : t'.tries = t.tries) (h6 : t'.clock = t.clock) :
        Fits P i (ops, x, t) ∧ Alike P i ops t t' := by
      have hex : op.dst? ≠ some excLoc := he i op (by rw [hb]; simp)
      have same {r : Nat} (hn : Needs P r P.blocks[i]! ops ∨ ∃ a h, (a, h) ∈ s.tries ∧ r ≠ excLoc ∧ Needs P r P.blocks[h]! P.blocks[h]!.ops) : t'.loc r = t.loc r := by
        by_cases hr : op.dst? = some r
        · exact hd r hr hn
        · rw [(h1 r hr).1, (h1 r hr).2]
          rcases hn with hn | ⟨a, h, hm, h0, hn⟩
          · exact A.locs r (.over hr hn)
          · exact A.caught a h hm r h0 hn
      refine ⟨⟨⟨before ++ [op], by rw [hb]; simp, ?_⟩, hx, by rw [(h1 _ hex).1]; exact hm, fun a h hh => htr a h (h3 _ hh)⟩,
        ⟨h4, h5, h6, fun r hr => same (.inl hr), fun a h hh r h0 hr => same (.inr ⟨a, h, h3 _ hh, h0, hr⟩)⟩⟩
      intro r v hv
      rw [List.reverse_append] at hv
      have other (hr : op.dst? ≠ some r) (hv : numberIn r before.reverse = some v) : t.loc r = v ∨ v = 1 ∧ t.loc r ≠ 0 := by
        rw [(h1 r hr).1]; exact hnum r v hv
      have none_ (hh : (if op.dst? = some r then none else numberIn r before.reverse) = some v) : t.loc r = v ∨ v = 1 ∧ t.loc r ≠ 0 := by
        split at hh
        · cases hh
        · rename_i hr; exact other hr hh
      cases op with
      | set d e =>
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, numberIn] at hv
        split at hv
        · rename_i hr; subst hr
          rw [h2 d e rfl]
          cases e with
          | cst u => cases hv; exact .inl rfl
          | reg q => exact hnum q v hv
          | _ => cases hv
        · rename_i hr; exact other (by simpa [Op.dst?] using hr) hv
      | _ => exact none_ hv
    have uses {r : Nat} (hr : r ∈ op.uses) (h : ∀ d e, op = .set d e → e.reads ≠ []) : s'.loc r = s.loc r := A.locs r (.here hr h)
    have dst (d : Option Nat) (v : W) (r : Nat) (h : d ≠ some r) (loc : Nat → W) : setDst loc d v r = loc r := by
      cases d with
      | none => rfl
      | some d => simp only [setDst, setLoc]; rw [ite_eq_right]; intro e; subst e; exact h rfl
    -- both read the same
    have reads : s'.fine op.reads = s.fine op.reads := by
      cases op with
      | set d e =>
        by_cases h : e.reads = []
        · simp [Op.reads, h, State.fine]
        · exact fine_same A.world fun r hr => uses hr fun _ _ h' => by cases h'; exact h
      | any d => rfl
      | store n a v =>
        have h := fun r hr => uses (r := r) hr (by simp)
        simp only [Op.uses, List.mem_append] at h
        simp only [Op.reads, fine_app, fine_same A.world fun r hr => h r (.inl hr), fine_same A.world fun r hr => h r (.inr hr)]
      | guard c sym args pos =>
        have h := fun r hr => uses (r := r) hr (by simp)
        simp only [Op.uses, List.mem_append] at h
        simp only [Op.reads, fine_app, fine_same A.world fun r hr => h r (.inl hr), (vals_same A.world fun r hr => h r (.inr hr)).2]
      | call f args dst pos seen =>
        have h := fun r hr => uses (r := r) hr (by simp)
        simp only [Op.reads, fine_app, keys_same A.world h, (vals_same A.world h).2]
    by_cases hf : s.fine op.reads = true
    case neg => exact .inl ⟨.fault, by simp only [step, nextReads, hf]; rfl, by simp only [step, nextReads, reads, hf]; rfl⟩
    have go (u : State E) (hu : u.fine op.reads = true) : step P (op :: ops, x, u) = act P (op :: ops, x, u) := by simp only [step, nextReads, hu, ite_true]
    rw [go s hf, go s' (reads.trans hf)]
    cases op with
    | set d e =>
      refine .inr ⟨i, _, _, _, _, rfl, rfl, rfl, on ?_ ?_ ?_ (fun _ h => h) A.world A.tries A.clock⟩
      · intro d' hd' hn
        cases hd'
        simp only [setLoc, ite_true]
        refine val_same A.world fun r hr => ?_
        by_cases h : e.reads = []
        · rcases hn with hn | ⟨a, h, hm, _, hn⟩
          · exact A.locs r (.value hr hn)
          · obtain ⟨j, a, pos, t, hj⟩ := htr a h hm
            exact A.locs r (.caught hr hj hn)
        · exact uses hr fun _ _ h' => by cases h'; exact h
      · intro r hr
        have : r ≠ d := by rintro rfl; exact hr rfl
        simp [setLoc, this]
      · intro d' e' h; cases h; simp [setLoc]
    | any d =>
      refine .inr ⟨i, _, _, _, _, rfl, rfl, rfl, on ?_ ?_ (by simp) (fun _ h => h) A.world A.tries (by simp only [A.clock])⟩
      · intro d' hd' _; cases hd'; simp only [setLoc, ite_true, A.clock, A.world]
      · intro r hr
        have : r ≠ d := by rintro rfl; exact hr rfl
        simp [setLoc, this]
    | store n a v =>
      have h := fun r hr => uses (r := r) hr (by simp)
      simp only [Op.uses, List.mem_append] at h
      simp only [act, val_same A.world fun r hr => h r (.inl hr), val_same A.world fun r hr => h r (.inr hr), A.world]
      split
      · exact .inr ⟨i, _, _, _, _, rfl, rfl, rfl, on (by simp [Op.dst?]) (fun _ _ => ⟨rfl, rfl⟩) (by simp) (fun _ h => h) rfl A.tries A.clock⟩
      · exact .inl ⟨_, rfl, rfl⟩
    | guard c sym args pos =>
      have h := fun r hr => uses (r := r) hr (by simp)
      simp only [Op.uses, List.mem_append] at h
      simp only [act, val_same A.world fun r hr => h r (.inl hr), (vals_same A.world fun r hr => h r (.inr hr)).1, A.world]
      split
      · rename_i h0
        exact .inr ⟨i, _, _, _, _, rfl, rfl, by simp only [goes, h0, ite_true], on (by simp [Op.dst?]) (fun _ _ => ⟨rfl, rfl⟩) (by simp) (fun _ h => h) A.world A.tries A.clock⟩
      · rename_i h0
        rw [hE _ _ _ _ (s.finds P []), hE _ _ _ _ (s'.finds P [])]
        cases hr : E.call s.world (some sym) (args.map s.val) pos [] with
        | ret v w => exact .inl ⟨_, rfl, rfl⟩
        | stop w => exact .inl ⟨_, rfl, rfl⟩
        | thrown v w =>
          rcases thr v (E.thrown_ne _ _ _ _ _ _ _ hr) w with h | ⟨j, t, t', h1, h2, hj, h3, h4⟩
          · exact .inl h
          · exact .inr ⟨j, _, _, t, t', h1, h2, by simp only [goes, h0, ite_false, hj], h3, h4⟩
    | call f args dst_ pos seen =>
      have h := fun r hr => uses (r := r) hr (by simp)
      simp only [act, (vals_same A.world h).1, A.world]
      rw [hE _ _ _ _ (s.finds P seen), hE _ _ _ _ (s'.finds P seen)]
      cases hr : E.call s.world f (args.map s.val) pos [] with
      | stop w => exact .inl ⟨_, rfl, rfl⟩
      | thrown v w =>
        rcases thr v (E.thrown_ne _ _ _ _ _ _ _ hr) w with h | ⟨j, t, t', h1, h2, hj, h3, h4⟩
        · exact .inl h
        · exact .inr ⟨j, _, _, t, t', h1, h2, by simp only [goes, hE _ _ _ _ (s.finds P seen), hr, hj], h3, h4⟩
      | ret v w =>
        simp only [A.tries]
        cases ht : triesAfter f (args.map s.val) s.tries with
        | none => exact .inl ⟨_, rfl, rfl⟩
        | some tries =>
          refine .inr ⟨i, _, _, _, _, rfl, rfl, by simp only [goes, hE _ _ _ _ (s.finds P seen), hr], on ?_ ?_ (by simp) (triesAfter_sub ht) rfl rfl (by simp only [A.clock])⟩
          · intro d hd _
            simp only [Op.dst?] at hd; subst hd
            simp [setDst, setLoc]
          · intro r hr
            simp only [hk, kill_nil]
            exact ⟨dst _ _ _ hr _, dst _ _ _ hr _⟩
  | nil =>
    simp only [List.append_nil] at hb
    have uses {r : Nat} (hr : r ∈ x.uses) : s'.loc r = s.loc r := A.locs r (.exit (hx ▸ hr))
    have reads : s'.fine x.reads = s.fine x.reads := by
      cases x with
      | br c t e => exact fine_same A.world fun r hr => uses hr
      | ret k vs => exact (vals_same A.world fun r hr => uses hr).2
      | enter a pos t h => exact fine_same A.world fun r hr => uses hr
      | _ => rfl
    by_cases hf : s.fine x.reads = true
    case neg => exact .inl ⟨.fault, by simp only [step, nextReads, hf]; rfl, by simp only [step, nextReads, reads, hf]; rfl⟩
    have go (u : State E) (hu : u.fine x.reads = true) : step P ([], x, u) = act P ([], x, u) := by simp only [step, nextReads, hu, ite_true]
    rw [go s hf, go s' (reads.trans hf)]
    -- to a block where the text goes on
    have next {t : Nat} (ht : t ∈ P.blocks[i]!.next) : Fits P t (at_ P t s) ∧ Alike P t (at_ P t s).1 s s' :=
      enter hm htr ⟨A.world, A.tries, A.clock, fun r hr => A.locs r (.into ht hr), A.caught⟩
    cases x with
    | nowhere => exact .inl ⟨_, rfl, rfl⟩
    | trap => simp only [act, A.world]; exact .inl ⟨_, rfl, rfl⟩
    | ret k vs => simp only [act, (vals_same A.world fun r hr => uses hr).1, A.world, A.tries]; exact .inl ⟨_, rfl, rfl⟩
    | jmp t => exact .inr ⟨t, _, _, s, s', rfl, rfl, rfl, next (by simp [Block.next, ← hx, Exit.next])⟩
    | br c t e =>
      have : s'.val c = s.val c := val_same A.world fun r hr => uses hr
      simp only [act, this]
      refine .inr ⟨_, _, _, s, s', rfl, rfl, rfl, next ?_⟩
      have both : (if s.val c ≠ 0 then t else e) ∈ [t, e] := by split <;> simp
      simp only [Block.next, ← hx]
      split
      · rename_i cc r t' e' heq
        cases heq
        rw [hb]
        split
        · rename_i v hv
          split
          · rename_i hc
            have hv : s.loc r = v ∨ v = 1 ∧ s.loc r ≠ 0 := hnum r v hv
            have : cc.eval (s.loc r) 0 = cc.eval v 0 := by
              rcases hv with h | ⟨rfl, h⟩
              · rw [h]
              · rcases hc with rfl | rfl <;> simp [Cond.eval] <;> exact h
            have : (s.val (.op2 (.cmp cc) (.reg r) (.cst 0)) ≠ 0) ↔ cc.eval v 0 = true := by
              rw [← this]
              show b2w (cc.eval (s.loc r) 0) ≠ 0 ↔ _
              cases cc.eval (s.loc r) 0 <;> simp [b2w]
            rw [List.mem_singleton]
            exact ite_congr (propext this) (fun _ => rfl) fun _ => rfl
          · exact both
        · exact both
      · simp only [Exit.next]; exact both
    | enter a pos t h =>
      have ha : s'.val a = s.val a := val_same A.world fun r hr => uses hr
      simp only [act, ha, A.world, A.tries]
      split
      · exact .inl ⟨_, rfl, rfl⟩
      · cases hr : E.call s.world (some "rt_try_enter") [s.val a] pos [] with
        | stop w => exact .inl ⟨_, rfl, rfl⟩
        | thrown v w => exact .inl ⟨_, rfl, rfl⟩
        | ret v w =>
          have hn : P.blocks[i]!.next = [t, h] := by simp [Block.next, ← hx, Exit.next]
          refine .inr ⟨t, _, _, _, _, rfl, rfl, rfl, enter (by simpa only [hk, kill_nil] using hm) ?_ ⟨rfl, rfl, by simp only [A.clock], ?_, ?_⟩⟩
          · intro b g hg
            rcases List.mem_cons.1 hg with hg | hg
            · cases hg; exact ⟨i, a, pos, t, hx.symm⟩
            · exact htr b g hg
          · intro r hr; simp only [hk, kill_nil]; exact A.locs r (.into (by simp [hn]) hr)
          · intro b g hg r h0 hr
            simp only [hk, kill_nil]
            rcases List.mem_cons.1 hg with hg | hg
            · cases hg; exact A.locs r (.into (by simp [hn]) hr)
            · exact A.caught b g hg r h0 hr
where
  fine_app {s : State E} {a b : List (Access Term)} : s.fine (a ++ b) = (s.fine a && s.fine b) := List.all_append
  triesAfter_sub {f : Option String} {args : List W} {l l' : List (W × Nat)} (h : triesAfter f args l = some l') : ∀ a ∈ l', a ∈ l := by
    have lv {a : W} : ∀ {l l' : List (W × Nat)}, leave a l = some l' → ∀ x ∈ l', x ∈ l := by
      intro l
      induction l with
      | nil => intro l' h; cases h
      | cons b r ih =>
        intro l' h x hx
        simp only [leave] at h
        split at h
        · cases h; exact List.mem_cons_of_mem _ hx
        · exact List.mem_cons_of_mem _ (ih h x hx)
    unfold triesAfter at h
    split at h
    · split at h
      · exact lv h
      · cases h
    · cases h; exact fun _ h => h

/-- Wherever a run of P is, in block i of the text: if other registers get other values, any but those that what is left of the block needs and those
that a block needs that catches errors, then it ends in the same way. (An environment that looks at the lists for the collector sees more than P
does: it is left out here. No instruction may write into `excLoc`, and none does: `Code.prog`.) -/
theorem needs_all (hE : ∀ w f args pos l, E.call w f args pos l = E.call w f args pos []) (hk : P.killed = [])
    (he : ∀ (i : Nat), ∀ op ∈ P.blocks[i]!.ops, op.dst? ≠ some excLoc) {s0 : State E} (h0 : s0.loc excLoc ≠ 0) (h1 : s0.tries = [])
    {i : Nat} {ops : List Op} {x : Exit} {s : State E} (h : Reach P (begin_ P s0) i (ops, x, s)) :
    ∃ before : List Op, P.blocks[i]!.ops = before ++ ops ∧ P.blocks[i]!.exit = x ∧ ∀ loc : Nat → W,
      (∀ r, Needs P r P.blocks[i]! ops → loc r = s.loc r) →
      (∀ a h, (a, h) ∈ s.tries → ∀ r, r ≠ excLoc → Needs P r P.blocks[h]! P.blocks[h]!.ops → loc r = s.loc r) →
        ∀ r, EndsWith P (ops, x, { s with loc }) r ↔ EndsWith P (ops, x, s) r := by
  have fits : ∀ {i} {c : Conf E}, Reach P (begin_ P s0) i c → Fits P i c := by
    intro i c hc
    induction hc with
    | start =>
      refine ⟨⟨[], rfl, ?_⟩, rfl, h0, ?_⟩
      · intro r v h
        simp only [List.reverse_nil, numberIn] at h
        split at h
        · rename_i hr; cases h; subst hr; exact .inr ⟨rfl, h0⟩
        · cases h
      · intro a h hm; simp [begin_, at_, h1] at hm
    | @step i c c' _ hs F =>
      obtain ⟨ops, x, s⟩ := c
      rcases needs_step hE hk he F ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩ with ⟨q, h2, _⟩ | ⟨j, _, _, _, _, h2, _, h4, h3, _⟩
      · rw [hs] at h2; cases h2
      · rw [hs] at h2; cases h2; rw [h4]; exact h3
  have F := fits h
  obtain ⟨before, hb, _⟩ := F.text
  refine ⟨before, hb, F.exit.symm, fun loc hl hc r => exists_congr fun n => ?_⟩
  suffices ∀ n i ops x (s s' : State E), Fits P i (ops, x, s) → Alike P i ops s s' → run P n (ops, x, s') = run P n (ops, x, s) by
    rw [this n i ops x s { s with loc } F ⟨rfl, rfl, rfl, hl, hc⟩]
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i ops x s s' F A
    simp only [run]
    rcases needs_step hE hk he F A with ⟨q, h2, h3⟩ | ⟨j, _, _, _, _, h2, h3, _, h4, h5⟩
    · rw [h2, h3]
    · rw [h2, h3]; exact ih _ _ _ _ _ h4 h5

/-- Every register through which a marked load may follow is one that the program still needs, so `Shown` has it named at each call, and what
`HeadersOk` asks for stays true when the collector frees what it does not find. -/
theorem Ahead.needs {a : Term} {b : Block} {ops : List Op} (h : Ahead P a b ops) : ∀ r ∈ a.regs, Needs P r b ops := by
  have term {a : Term} : ∀ {t : Term}, .header a ∈ t.reads → ∀ r ∈ a.regs, r ∈ t.regs := by
    intro t
    induction t with
    | hdr _ t ih =>
      intro h r hr
      rcases List.mem_cons.1 h with h | h
      · cases h; exact hr
      · exact ih h r hr
    | load _ _ t ih =>
      intro h r hr
      rcases List.mem_cons.1 h with h | h
      · cases h
      · exact ih h r hr
    | lo _ _ t ih | op1 _ t ih => exact ih
    | op2 _ t u iht ihu =>
      intro h r hr
      simp only [Term.regs, List.mem_append]
      exact (List.mem_append.1 h).imp (iht · r hr) (ihu · r hr)
    | find _ t u iht ihu =>
      intro h r hr
      simp only [Term.regs, List.mem_append]
      rcases List.mem_cons.1 h with h | h
      · cases h
      · exact (List.mem_append.1 h).imp (iht · r hr) (ihu · r hr)
    | op3 _ t u v iht ihu ihv =>
      intro h r hr
      simp only [Term.regs, List.mem_append]
      exact (List.mem_append.1 h).imp (fun h => (List.mem_append.1 h).imp (iht · r hr) (ihu · r hr)) (ihv · r hr)
    | _ => intro h; cases h
  have terms {a : Term} {l : List Term} (h : .header a ∈ l.flatMap Term.reads) : ∀ r ∈ a.regs, r ∈ l.flatMap Term.regs := fun r hr =>
    let ⟨t, ht, h⟩ := List.mem_flatMap.1 h
    List.mem_flatMap.2 ⟨t, ht, term h r hr⟩
  have put {d q r : Nat} : ∀ {a : Term}, r ∈ (a.put d q).regs → r = q ∧ d ∈ a.regs ∨ r ≠ d ∧ r ∈ a.regs := by
    intro a
    induction a with
    | reg k =>
      intro h
      simp only [Term.put, Term.regs, List.mem_singleton] at h ⊢
      split at h
      · rename_i hk; exact .inl ⟨h, hk.symm⟩
      · rename_i hk; subst h; exact .inr ⟨hk, rfl⟩
    | lo _ _ a ih | op1 _ a ih | load _ _ a ih | hdr _ a ih => exact ih
    | op2 _ a b iha ihb | find _ a b iha ihb =>
      intro h
      simp only [Term.put, Term.regs, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (iha h).imp (.imp_right .inl) (.imp_right .inl)
      · exact (ihb h).imp (.imp_right .inr) (.imp_right .inr)
    | op3 _ a b c iha ihb ihc =>
      intro h
      simp only [Term.put, Term.regs, List.mem_append] at h ⊢
      rcases h with (h | h) | h
      · exact (iha h).imp (.imp_right (.inl ∘ .inl)) (.imp_right (.inl ∘ .inl))
      · exact (ihb h).imp (.imp_right (.inl ∘ .inr)) (.imp_right (.inl ∘ .inr))
      · exact (ihc h).imp (.imp_right .inr) (.imp_right .inr)
    | _ => intro h; cases h
  induction h with
  | @here a b op ops h =>
    intro r hr
    refine .here ?_ fun d e he hn => by subst he; simp only [Op.reads, hn] at h; cases h
    cases op with
    | set d e => exact term h r hr
    | any d => cases h
    | store n p v => exact List.mem_append.2 ((List.mem_append.1 h).imp (term · r hr) (term · r hr))
    | guard c f args pos => exact List.mem_append.2 ((List.mem_append.1 h).imp (term · r hr) (terms · r hr))
    | call f args d pos seen =>
      refine terms ((List.mem_append.1 h).resolve_left fun h => ?_) r hr
      unfold mapReads at h
      split at h <;> simp at h
  | over ho _ ih => exact fun r hr => .over (ho r hr) (ih r hr)
  | copy _ ih =>
    intro r hr
    rcases put hr with ⟨rfl, hd⟩ | ⟨hd, hr⟩
    · exact .value (by simp [Term.regs]) (ih _ hd)
    · exact .over (by simpa [Op.dst?] using Ne.symm hd) (ih r hr)
  | into hn _ _ _ ih => exact fun r hr => .into hn (ih r hr)

end Zepto
