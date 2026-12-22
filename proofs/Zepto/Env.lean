import Zepto.Core
/-! About the assumptions in `Env`: something fulfils them, and what they say about programs that never end. -/
namespace Zepto

/-- A call of which a law says what it does. -/
def plainCall (f : Option String) : Bool :=
  f == some "map_getOr" || f == some "map_at" || f == some "map_set" || f == some "map_find" || f == some "fma"

/-- E with someone who watches the calls and ends the process at the first one that `stop` picks: by its function, its arguments, its
place, what the collector finds there, and the world, which may well hold a record of all calls before. The theorems hold for this environment,
too: a program that runs forever and its machine code do the same calls with the same arguments in the same worlds in the same order, and the
collector finds the same at each. (The calls of the maps that are only a load or a store of one word are not seen, their effect on the world is;
nor is that of `fma`, which has none.) -/
def Env.watch (E : Env) (stop : E.World → Option String → List W → Site → List W → Bool) : Env :=
  { E with
    call := fun w f args pos l => if !plainCall f && stop w f args { pos with dst := none } l then .stop w else E.call w f args pos l
    call_drop := fun w f args pos l => by dsimp only; split <;> simp [E.call_drop w f args pos l]
    find_call := fun w m k pos l => by simpa [plainCall] using E.find_call w m k pos l
    fma_call := fun w a b c pos l => by simpa [plainCall] using E.fma_call w a b c pos l
    noret_call := fun s w args pos l h => by
      split
      · rfl
      · exact E.noret_call s w args pos l h
    thrown_ne := fun w f args pos l v w' h => by
      split at h
      · simp at h
      · exact E.thrown_ne w f args pos l v w' h
    getOr_hit := fun w m k d pos l => by simpa [plainCall] using E.getOr_hit w m k d pos l
    getOr_miss := fun w m k d pos l => by simpa [plainCall] using E.getOr_miss w m k d pos l
    at_miss := fun w m k pos l => by simpa [plainCall] using E.at_miss w m k pos l
    at_hit := fun w m k pos l => by simpa [plainCall] using E.at_hit w m k pos l
    set_hit := fun w m k v pos l => by simpa [plainCall] using E.set_hit w m k v pos l }

/-- Someone who does not look at what the collector finds may watch the calls of S, too. -/
theorem Env.Blind.watch {E : Env} (h : E.Blind) (stop : E.World → Option String → List W → Site → Bool) :
    (E.watch fun w f args pos _ => stop w f args pos).Blind := by
  intro w f args pos l
  show (if _ then _ else E.call w f args pos l) = if _ then _ else E.call w f args pos []
  rw [h w f args pos l]

/-- A small world that fulfils all laws, so they do not contradict each other: a memory of words, where null cannot be read, the addresses
8, 24, 40 ... are headers, which no store of the program changes, and every address but null is a map with one entry. -/
def Env.small : Env :=
  let isHeader (a : W) : Bool := a &&& 15 == 8
  let store (w : W → W) (a v : W) : W → W := if isHeader a then w else fun x => if x = a then v else w x
  let find (w : W → W) (m k : W) : W := if w m = k then m + 16 else 0
  { World := W → W
    symAddr := fun s => BitVec.ofNat 64 (16 * s.length), pageAddr := fun s _ => BitVec.ofNat 64 (16 * s.length)
    load := fun w _ a => w a
    hdr := fun w a => if isHeader a then w a else 0
    store := fun w _ a v => store w a v
    canRead := fun _ a => match a with | .bytes _ a => a != 0 | .header a => a != 0 && isHeader a | .key m _ => m != 0
    canWrite := fun _ _ a => a != 0
    call := fun w f args _ _ => match f, args with
      | some "map_getOr", [m, k, d] => if find w m k ≠ 0 then .ret (w (find w m k)) w else .ret d w
      | some "map_at", [m, k] => if find w m k ≠ 0 then .ret (w (find w m k)) w else .thrown 1 w
      | some "map_set", [m, k, v] => .ret 0 (if find w m k ≠ 0 then store w (find w m k) v else w)
      | some "map_find", [m, k] => .ret (find w m k) w
      | some "fma", [a, _, _] => .ret a w
      | some "overflow", _ => .thrown 1 w
      | some "badIndex", _ => .thrown 1 w
      | _, _ => .ret 0 w
    junk := fun _ _ _ => 0, f1 := fun _ a => a, f2 := fun _ a b => a + b, f3 := fun _ a _ _ => a, frel := fun _ _ => .un, find := find
    hdr_load := by
      intro w a h
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      exact ⟨by simp [h.2], by simpa using h.1⟩
    read_store := by intros; rfl
    find_slot := by intro w m k _ h; exact ⟨by simpa using h, by simpa using h⟩
    hdr_store := by
      intro w _ a v x
      dsimp only [store]
      by_cases hx : isHeader x = true
      · by_cases ha : isHeader a = true
        · simp [ha]
        · have : x ≠ a := by intro h; subst h; exact ha hx
          simp [hx, ha, this]
      · simp [hx]
    frel_swap := by intros; rfl
    fadd_comm := by intro a b; exact BitVec.add_comm a b
    fmul_comm := by intro a b; exact BitVec.add_comm a b
    fma_call := by intros; rfl
    find_call := by intros; rfl
    call_drop := by intros; rfl
    noret_call := by
      intro s w args pos _ h
      simp only [noret, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | rfl <;> rfl
    thrown_ne := by
      intro w f args pos _ v w' h
      split at h <;> (try split at h) <;> simp at h <;> (rw [← h.1]; decide)
    getOr_hit := by intro w m k d pos _ _ _ h; exact ite_eq_left h
    getOr_miss := by intro w m k d pos _ _ _ h; exact ite_eq_right (fun h' => h' h)
    at_miss := by
      intro w m k pos _ _ _ h
      have : (if find w m k ≠ 0 then Outcome.ret (w (find w m k)) w else Outcome.thrown 1 w) = Outcome.thrown 1 w := ite_eq_right (fun h' => h' h)
      show (if find w m k ≠ 0 then Outcome.ret (w (find w m k)) w else Outcome.thrown 1 w).returns = false
      rw [this]; rfl
    at_hit := by intro w m k pos _ _ _ h; exact ite_eq_left h
    set_hit := by
      intro w m k v pos _ _ _ h
      exact ⟨0, congrArg (Outcome.ret 0) (ite_eq_left h)⟩ }

example : Env.small.Blind := fun _ _ _ _ _ => rfl

/-- And stores can be seen in it. -/
example : ∃ (w : Env.small.World) (a v : W), Env.small.load (Env.small.store w 8 a v) 8 a ≠ Env.small.load w 8 a :=
  ⟨fun _ => 0, 0, 1, by decide⟩

end Zepto
