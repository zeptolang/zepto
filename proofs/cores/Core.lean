import Model
/-!
# What all designs share: a history, and how a section may get into it

`Move` is not a protocol but what a protocol has to respect: where a section may be put into the order, with which clock,
when an answer may leave, what may be cut off. `right` (end of `CoreProof.lean`) proves that this is enough for
everything that is promised. `Lock.lean` proves it of the first design, `CommitRight.lean` of the one that will be built.
-/
namespace Cores
variable {R D L O : Type}

/-! ## Lists -/

theorem length_modifyAt (l : List α) (i : Nat) (f : α → α) : (modifyAt l i f).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih => cases i <;> simp [modifyAt, ih]

theorem getElem?_modifyAt (l : List α) (i j : Nat) (f : α → α) :
    (modifyAt l i f)[j]? = if i = j then l[j]?.map f else l[j]? := by
  induction l generalizing i j with
  | nil => cases i <;> simp [modifyAt]
  | cons a l ih => cases i <;> cases j <;> simp [modifyAt, ih]

theorem modifyAt_eq {l : List α} {k : Nat} {g : α} (h : l[k]? = some g) (f : α → α) :
    modifyAt l k f = l.take k ++ f g :: l.drop (k + 1) := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih => cases k with
    | zero => simp_all [modifyAt]
    | succ k => simp only [List.getElem?_cons_succ] at h; simp [modifyAt, ih h]

theorem split_at {l : List α} {k : Nat} {g : α} (h : l[k]? = some g) : l = l.take k ++ g :: l.drop (k + 1) := by
  have := modifyAt_eq h id
  rwa [show modifyAt l k id = l from List.ext_getElem? fun j => by rw [getElem?_modifyAt]; split <;> simp] at this

/-! ## The state -/

/-- The history, how far it is stored (`cur`), and the connections. `cap` of a segment and `must`, `clk` of a connection play no
part here. -/
structure C (R D L O : Type) where
  now : Nat
  segs : List (Seg R D L O)
  cur : Nat
  gen : Nat
  ends : List Nat
  conns : List (Conn R L O)
  delivered : List (Id × O)
  refused : List Id

def C.last (s : C R D L O) : Nat := s.segs.length - 1
def C.order (s : C R D L O) : List (Exec R L O) := s.segs.flatMap Seg.execs
def C.setConn (s : C R D L O) (c : Nat) (x : Conn R L O) : C R D L O := { s with conns := s.conns.set c x }

/-- The connection after a section. -/
def Conn.went (x : Conn R L O) (w : Wait O) (r : R) (sec : Nat) (must : Bool) (next : Option L) : Conn R L O :=
  { x with
    queue := x.queue ++ [{ w with more := next.isSome }]
    phase := match next with | some l => .ready r l (sec + 1) must none | none => .idle }

/-- All sections of some segments, in their order. -/
def flat (l : List (Seg R D L O)) : List (Exec R L O) := l.flatMap Seg.execs

/-- The sections up to the tables after `k` changes. -/
def C.upTo (s : C R D L O) (k : Nat) : List (Exec R L O) := flat (s.segs.take (k + 1))

/-- The sections before the place that `pre` ends in segment `k`, and those behind it. -/
def C.front (s : C R D L O) (k : Nat) (g : Seg R D L O) (pre : List (Exec R L O)) : List (Exec R L O) := flat (s.segs.take k) ++ g.made.toList ++ pre
def C.behind (s : C R D L O) (k : Nat) (post : List (Exec R L O)) : List (Exec R L O) := post ++ flat (s.segs.drop (k + 1))

/-- What an answer has seen was not lost. -/
def Wait.alive (s : C R D L O) (w : Wait O) : Prop := w.free = true ∨ w.gen = s.gen ∨ w.k ≤ s.ends.getD w.gen 0

/-- The number of the section that is to begin or runs. -/
def Phase.sec? : Phase R L → Option Nat
  | .ready _ _ sec _ _ | .snap _ _ sec _ _ => some sec
  | _ => none

/-- The number of the next section of the route that has not begun. -/
def Phase.next? : Phase R L → Option Nat
  | .ready _ _ sec _ _ => some sec
  | .snap _ _ sec _ _ => some (sec + 1)
  | _ => none

/-- Section `i` has not begun in this state: its request was not taken yet, or its route has not come so far. -/
def C.yet (s : C R D L O) (i : Id) : Prop :=
  ∃ x : Conn R L O, s.conns[i.1]? = some x ∧ (x.req < i.2.1 ∨ x.req = i.2.1 ∧ ∃ n, x.phase.next? = some n ∧ n ≤ i.2.2)

/-- What the service has answered so far, with an output, 500 or 503. -/
def C.answered (s : C R D L O) : List Id := s.delivered.map (·.1) ++ s.refused

/-- On one connection: an earlier request, or an earlier section of the same one. -/
def Id.lt (i j : Id) : Prop := i.2.1 < j.2.1 ∨ i.2.1 = j.2.1 ∧ i.2.2 < j.2.2

variable (p : Prog R D L O)

inductive Move (s : C R D L O) : C R D L O → Prop
  | tick {n} (h : s.now ≤ n) : Move s { s with now := n }
  /-- a request; answers of the same connection may still wait -/
  | start {c x r rest} (hx : s.conns[c]? = some x) (hp : x.phase = .idle) (ht : x.todo = r :: rest) (must) :
      Move s (s.setConn c { x with todo := rest, req := x.req + 1, phase := .ready r (p.start r) 0 must none })
  /-- a section begins. It will stand behind the tables after `k` changes at least: all that is stored, and all that waiting answers
  of its connection have seen; a section after a pause begins when the output before the pause has left -/
  | begin {c x r l sec must clk k} (hx : s.conns[c]? = some x) (hp : x.phase = .ready r l sec must clk) (hk : s.cur ≤ k ∧ k ≤ s.last)
      (hq : 0 < sec → x.queue = []) (hw : ∀ w ∈ x.queue, w.alive s ∧ w.k ≤ k) :
      Move s (s.setConn c { x with phase := .snap r l sec k (s.delivered.map (·.1) ++ x.queue.map (·.id)) })
  /-- a run is thrown away; that is possible as long as nothing of the route has left -/
  | again {c x r l k b} (hx : s.conns[c]? = some x) (hp : x.phase = .snap r l 0 k b) (must) :
      Move s (s.setConn c { x with phase := .ready r (p.start r) 0 must none })
  /-- a section that changes nothing gets a place among those that have seen the same tables, where its clock fits. `late`: it has read
  another clock than that of its place, but none that was still to come. Which sections may do that is a matter of the design -/
  | saw {c x r l sec k₀ b k g t late pre post o n free must} (hx : s.conns[c]? = some x) (hp : x.phase = .snap r l sec k₀ b)
      (hg : s.segs[k]? = some g) (hs : g.reads = pre ++ post)
      (hb : ∀ i ∈ b, ∃ a ∈ s.front k g pre, a.id = i)
      (h1 : ∀ e ∈ s.front k g pre, e.t ≤ t) (h2 : ∀ e ∈ s.behind k post, t ≤ e.t) (h3 : t ≤ s.now)
      (h4 : late.getD t ≤ s.now) (ha : p.sect r l g.d (late.getD t) = ⟨none, o, n⟩) (hf : free = true → k ≤ s.cur) :
      Move s { s.setConn c (x.went ⟨(c, x.req, sec), o, free, k, s.gen, false⟩ r sec must n) with
        segs := modifyAt s.segs k fun g => { g with reads := pre ++ ⟨(c, x.req, sec), r, l, t, false, o, n, b, late⟩ :: post } }
  /-- a section that changes something sees the newest tables and stands at the end -/
  | commit {c x r l sec k₀ b g t late d o n must} (hx : s.conns[c]? = some x) (hp : x.phase = .snap r l sec k₀ b)
      (hg : s.segs[s.last]? = some g) (h1 : ∀ e ∈ s.order, e.t ≤ t) (h2 : t ≤ s.now)
      (h4 : late.getD t ≤ s.now) (ha : p.sect r l g.d (late.getD t) = ⟨some d, o, n⟩) :
      Move s { s.setConn c (x.went ⟨(c, x.req, sec), o, false, s.last + 1, s.gen, false⟩ r sec must n) with
        segs := s.segs ++ [⟨d, some ⟨(c, x.req, sec), r, l, t, true, o, n, b, late⟩, [], none⟩] }
  /-- an answer leaves: what it has seen is stored -/
  | leave {c x w rest} (hx : s.conns[c]? = some x) (hq : x.queue = w :: rest)
      (hv : w.free = true ∨ (w.gen = s.gen ∧ w.k ≤ s.cur) ∨ (w.gen ≠ s.gen ∧ w.k ≤ s.ends.getD w.gen 0)) :
      Move s { s.setConn c { x with queue := rest } with delivered := s.delivered ++ [(w.id, w.out)] }
  /-- 500: what it has seen or changed is lost -/
  | lost {c x w rest} (hx : s.conns[c]? = some x) (hq : x.queue = w :: rest)
      (hv : w.free = false ∧ w.gen ≠ s.gen ∧ s.ends.getD w.gen 0 < w.k) :
      Move s { s.setConn c { x with queue := rest, phase := if w.more then .idle else x.phase } with refused := s.refused ++ [w.id] }
  /-- 500 or 503: a run is given up that has changed nothing yet. The answer says nothing but that: an answer with a content (400, 404,
  409, ...) is the output of a section and waits like all others. It does not overtake an answer of its connection -/
  | refuse {c x sec} (hx : s.conns[c]? = some x) (hp : x.phase.sec? = some sec) (hq : x.queue = []) :
      Move s { s.setConn c { x with phase := .idle } with refused := s.refused ++ [(c, x.req, sec)] }
  /-- the connection is gone -/
  | hangup {c x} (hx : s.conns[c]? = some x) : Move s (s.setConn c { x with phase := .idle, queue := [] })
  | stored {m} (h : s.cur ≤ m ∧ m ≤ s.last) : Move s { s with cur := m }
  /-- what is not stored is lost, the service goes on; runs that have seen some of it were thrown away before -/
  | back (h : ∀ (c : Nat) (x : Conn R L O) r l sec k b, s.conns[c]? = some x → x.phase = .snap r l sec k b → k ≤ s.cur) :
      Move s { s with segs := s.segs.take (s.cur + 1), gen := s.gen + 1, ends := s.ends ++ [s.cur] }
  /-- a new start from the file: it holds what was stored, and perhaps more -/
  | restart {m} (h : s.cur ≤ m ∧ m ≤ s.last) :
      Move s { s with segs := s.segs.take (m + 1), cur := m, gen := 0, ends := [], conns := s.conns.map fun x => { x with phase := .idle, queue := [] } }

/-- Any number of moves. -/
inductive Moves : C R D L O → C R D L O → Prop
  | refl {s} : Moves s s
  | step {s s' s''} (h : Moves s s') (m : Move p s' s'') : Moves s s''

/-! ## What is promised -/

/-- The one-thread server: the sections run one after another from the tables `d` and leave `d'`; each gives what is written
in it. -/
def Serial (d : D) : List (Exec R L O) → D → Prop
  | [], d' => d = d'
  | e :: es, d' =>
    (p.sect e.r e.l d e.clk).out = e.out ∧ (p.sect e.r e.l d e.clk).next = e.next ∧ (p.sect e.r e.l d e.clk).new.isSome = e.changed ∧
      Serial ((p.sect e.r e.l d e.clk).new.getD d) es d'

/-- Where a section of a route begins: at the start of the route, or where the section before it went on, which is one of `seen`
and had left the service (`ids`). -/
def Goes (seen : List (Exec R L O)) (ids : List Id) (c q : Nat) (r : R) (l : L) : Nat → Prop
  | 0 => l = p.start r
  | n + 1 => (c, q, n) ∈ ids ∧ ∃ a ∈ seen, a.id = (c, q, n) ∧ a.r = r ∧ a.next = some l

/-- An order that clients can observe: whatever had left the service when a section began stands before it, and so does the
section of the same route before it. `seen`: what stands before the list. -/
def Orderly (seen : List (Exec R L O)) : List (Exec R L O) → Prop
  | [] => True
  | e :: es => (∀ i ∈ e.before, ∃ a ∈ seen, a.id = i) ∧ Goes p seen e.before e.id.1 e.id.2.1 e.r e.l e.id.2.2 ∧ Orderly (seen ++ [e]) es

/-- Everything that is promised of a history. `todo`: the requests that each connection sends. -/
structure Right (d₀ : D) (todo : List (List R)) (s : C R D L O) : Prop where
  /-- one after another: the sections in `order` run on one thread from the first tables, give exactly what clients got,
  and leave the tables that the service has -/
  serial : ∃ d, (s.segs[s.last]?).map (·.d) = some d ∧ Serial p d₀ s.order d
  /-- nothing runs and nothing is refused that nobody asked for: a section with the number (c, q, n) belongs to the q-th request of
  connection c -/
  asked : (∀ e ∈ s.order, ∃ rs, todo[e.id.1]? = some rs ∧ 0 < e.id.2.1 ∧ rs[e.id.2.1 - 1]? = some e.r) ∧
    ∀ i ∈ s.refused, ∃ rs, todo[i.1]? = some rs ∧ 0 < i.2.1 ∧ i.2.1 ≤ rs.length
  /-- what had left the service when a section began stands before it, and a route goes on where it was. What this means for a client
  is `real_time`, which does not speak of `before` -/
  orderly : Orderly p [] s.order
  /-- a route goes on behind a wait only when what it has sent before had really left the service: no payment is noted as done whose
  request never went out -/
  sent : ∀ e ∈ s.order, ∀ n, e.id.2.2 = n + 1 → (e.id.1, e.id.2.1, n) ∈ s.delivered.map (·.1)
  /-- the places in time never go back along the order. A section has read the clock of its place (`late = none`), or one that is not ahead. How old
  it may be is a matter of the design (`clock_read`) -/
  clock : s.order.Pairwise (fun a b => a.t ≤ b.t) ∧ ∀ e ∈ s.order, e.t ≤ s.now ∧ e.clk ≤ s.now
  /-- whatever has left the service (answers, events, requests to others) is in the order, with that content: no crash, no
  power loss and no failed fsync has taken back anything that somebody saw -/
  told : ∀ d ∈ s.delivered, ∃ e ∈ s.order, e.id = d.1 ∧ e.out = d.2
  /-- nothing is answered twice, and no section counts twice. (A run that is thrown away has left nothing in the tables and has sent nothing;
  that it does not write files or print twice is not said here) -/
  once : s.answered.Nodup ∧ (s.order.map (·.id)).Nodup
  /-- a section that was answered with 500 or 503 did not happen, also after a crash. (Sections of the same route before it did: `send`
  stores) -/
  refused : ∀ i ∈ s.refused, ∀ e ∈ s.order, e.id ≠ i

end Cores
