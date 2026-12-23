import Zepto.Walk
import Zepto.Statement
/-! Finding the claims at the cut points. Nothing here is trusted: `checkCut` looks at the result. -/
namespace Zepto
open Std (HashMap HashSet)

/-- Where a block goes on for the allocation of registers: also there where a constant in its text says it does not. So the target keeps at least what
`Needs` says that the program needs, even if the optimizer has moved a constant into the block. -/
def Block.all (b : Block) : List Nat := match b.exit with
  | .br .. => { b with ops := b.ops.map fun | Op.set d (.cst _) => Op.set d (.res 0) | op => op }.next
  | x => x.next

/-- The locations that each block needs at its start; what an error inside a try needs is not among them. -/
def liveIn (p : Prog) : Array (HashSet Nat) := Id.run do
  let n := p.blocks.size
  let mut gen : Array (HashSet Nat) := #[]
  let mut kill : Array (HashSet Nat) := #[]
  for b in p.blocks do
    let mut g : HashSet Nat := {}
    let mut k : HashSet Nat := {}
    for o in b.ops do
      for r in o.uses do if !k.contains r then g := g.insert r
      if let some d := o.dst? then k := k.insert d
    for r in b.exit.uses do if !k.contains r then g := g.insert r
    gen := gen.push g
    kill := kill.push k
  let mut pred : Array (List Nat) := Array.replicate n []
  for j in [0:n] do for s in p.blocks[j]!.all do pred := pred.modify s (j :: ·)
  let mut live := gen
  let mut todo : Array Nat := Array.range n
  let mut queued : Array Bool := Array.replicate n true
  while todo.size > 0 do
    let j := todo.back!
    todo := todo.pop
    queued := queued.set! j false
    for p in pred[j]! do
      let mut l := live[p]!
      let before := l.size
      for r in live[j]! do if !kill[p]!.contains r then l := l.insert r
      if l.size > before then
        live := live.set! p l
        if !queued[p]! then todo := todo.push p; queued := queued.set! p true
  return live

/-- For every block the marked loads that may follow it, by the shortest way. -/
def headsOf (p : Prog) : Heads := Id.run do
  let n := p.blocks.size
  let mut pred : Array (List Nat) := Array.replicate n []
  let mut out : Heads := Array.replicate n []
  let mut have_ : Array (HashSet Term) := Array.replicate n {}
  let mut now : List (Nat × List Term) := []
  for j in [0:n] do
    let b := p.blocks[j]!
    for t in b.next do if b.exit.ahead.contains t then pred := pred.modify t (j :: ·)
    now := (j, (Heads.from_ #[] b b.ops).map (·.1)) :: now
  let mut rank := 0
  while !now.isEmpty do
    let mut next : List (Nat × List Term) := []
    for (j, l) in now do
      let new := l.eraseDups.filter fun a => !have_[j]!.contains a
      if new.isEmpty then continue
      out := out.modify j (new.map (·, rank) ++ ·)
      have_ := have_.modify j (·.insertMany new)
      for i in pred[j]! do next := (i, p.blocks[i]!.ops.foldr (fun op l => l.filterMap op.back) (new.filter p.blocks[i]!.exit.passes)) :: next
    now := next
    rank := rank + 1
  return out

/-- Registers with one assignment that is a copy, a constant, a register and a constant added, or a header word: what they equal
as long as nothing changes it. -/
def oneDefs (f : Code) (params : List Nat) : HashMap Nat Term := Id.run do
  let mut defs : HashMap Nat Nat := {}
  for p in params do defs := defs.insert p 1
  for b in f.blocks do for i in b do if let some d := i.dst then defs := defs.insert d (defs.getD d 0 + 1)
  let one (r : Nat) : Bool := defs.getD r 0 == 1
  let mut copy : HashMap Nat Nat := {}
  for b in f.blocks do for i in b do
    if let (some d, some a) := (i.dst, i.a) then
      if i.op == "mov" && one d && one a && d ≠ a then copy := copy.insert d a
  let root (r : Nat) : Nat := Id.run do
    let mut x := r
    for _ in [0:copy.size + 1] do match copy[x]? with | some y => x := y | none => return x
    return x
  let mut out : HashMap Nat Term := {}
  let mut const : HashMap Nat W := {}
  for b in f.blocks do for i in b do
    if let some d := i.dst then if one d && (i.op == "const" || i.op == "fconst") then const := const.insert d (BitVec.ofInt 64 i.imm)
  let mut adds : HashMap Nat Term := {}  -- the address of a list inside a struct
  for b in f.blocks do for i in b do
    if let (some d, some a) := (i.dst, i.a) then
      if i.op == "add" && i.b.isNone && one d && one a then adds := adds.insert d (mkAdd (.reg (root a)) (BitVec.ofInt 64 i.imm))
  let base (r : Nat) : Term := adds.getD (root r) (.reg (root r))
  for b in f.blocks do for i in b do
    if let some d := i.dst then if one d then
      match i.op with
      | "mov" => if copy.contains d then
          out := out.insert d (match const[root d]? with | some v => .cst v | none => base d)
      | "frame" => out := out.insert d (.sym frameSym (8 * i.imm))
      | "const" | "fconst" => out := out.insert d (.cst (BitVec.ofInt 64 i.imm))
      | "add" => if let some t := adds[d]? then out := out.insert d t
      | "load" => if i.hdr && i.b.isNone then
          if let some a := i.a then if one a then out := out.insert d (.hdr 0 (mkAdd (base a) (BitVec.ofInt 64 i.imm)))
      | _ => pure ()
  return out

/-- Locations that hold the same value whenever a cut is reached: registers of the source, locations of the target, and what the value is
(a constant or a header word) if that is known. -/
structure Same where
  s : List Nat := []
  t : List Nat := []
  terms : List Term := []
  own : List (Nat × Term) := []  -- members, and what each was computed from

/-- Takes apart what is not the same on one more way into the cut. -/
def Same.split (c : Same) (y : Sym) : List Same := Id.run do
  let mut out : HashMap Term Same := {}
  for r in c.s do if let some v := y.getS r then out := out.alter v fun o => some (let o := o.getD {}; { o with s := r :: o.s })
  for l in c.t do if let some v := y.getT l then out := out.alter v fun o => some (let o := o.getD {}; { o with t := l :: o.t })
  let holds (v : Term) (t : Term) : Bool := y.ofS t == some v
  return out.fold (fun acc v o =>
    let own := c.own.filter fun e => (o.s.contains e.1 || o.t.contains e.1) && holds v e.2
    { s := o.s.reverse, t := o.t.reverse, terms := c.terms.filter (holds v), own := own } :: acc) []

/-- The first way into a cut: the groups are made, and every term goes to the one whose value it has. -/
def Same.split' (c : Same) (terms : List Term) (y : Sym) : List Same := Id.run do
  let mut byValue : HashMap Term (List Term) := {}
  for t in terms do match t with
    | .reg _ => pure ()
    | _ => if let some v := y.ofS t then byValue := byValue.alter v fun o => some (if (o.getD []).contains t then o.getD [] else o.getD [] ++ [t])
  return (c.split y).map fun g =>
    let v := match g.s, g.t with | r :: _, _ => y.getS r | [], l :: _ => y.getT l | _, _ => none
    { g with terms := (v.bind (byValue[·]?)).getD [] }

def Same.size (c : Same) : Nat := c.s.length + c.t.length + c.terms.length + c.own.length

/-- What is left of n if every operation in t takes one. -/
def Term.within : Nat → Term → Option Nat
  | 0, _ => none
  | n + 1, .lo _ _ a | n + 1, .op1 _ a | n + 1, .load _ _ a | n + 1, .hdr _ a => a.within n
  | n + 1, .op2 _ a b | n + 1, .find _ a b => (a.within n).bind (b.within ·)
  | n + 1, .op3 _ a b c => ((a.within n).bind (b.within ·)).bind (c.within ·)
  | n + 1, _ => some n

/-- What registers of P with one assignment were computed from, as terms: true until one of the registers in it changes, or what was loaded. -/
def computed (P : Prog) (params : List Nat) : HashMap Nat Term := Id.run do
  let mut count : HashMap Nat Nat := {}
  for p in params do count := count.insert p 1
  for b in P.blocks do for o in b.ops do if let some d := o.dst? then count := count.insert d (count.getD d 0 + 1)
  let mut out : HashMap Nat Term := {}
  for b in P.blocks do for o in b.ops do
    if let .set d e := o then if count[d]? = some 1 then out := out.insert d e
  return out

/-- t by way of the registers that are `live`; for the others, what they were computed from. -/
def by_ (comp : HashMap Nat Term) (live : Nat → Bool) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => (subst (fun r => some (if live r then .reg r else match comp[r]? with | some e => by_ comp live n e | none => .reg r)) 0 0 t).getD t

/-- A value that is a header word, by way of the registers that hold its base now. -/
def viaBase (y : Sym) (rs : List Nat) (v : Term) : List Term :=
  let regs (b : Term) := rs.filter fun r => y.getS r == some b
  match v with
  | .hdr _ b => (regs b).map (fun r => .hdr 0 (.reg r)) ++
    match b with | .op2 .add b c => (regs b).map fun r => .hdr 0 (.op2 .add (.reg r) c) | _ => []
  | _ => []

/-- The claims: every member has the value of the first known term, or of what one of them was computed from, or of the first register of the source.
(In the first round of a loop `i + 1` may be the value of `i` too: a term that speaks of a member says nothing. And in a long calculation a term with
all that went into it could be of any size: from some size on the register stands for itself.) -/
def claims (cs : List Same) : List (Nat × Term) × List (Nat × Term) := Id.run do
  let mut fs : List (Nat × Term) := []
  let mut rel : List (Nat × Term) := []
  let mut made : List (Nat × Term × Same) := []
  for c in cs do
    match c.terms, c.own.find? (fun e => e.2.regs.all fun r => !c.s.contains r), c.s with
    | [], some (r, t), _ => made := (r, t, c) :: made
    | [], none, [] => pure ()
    | terms, _, s =>
      let t := terms.headD (.reg (s.headD 0))
      for r in s do if t ≠ .reg r then fs := (r, t) :: fs
      for l in c.t do rel := (l, t) :: rel
  let mut known : HashMap Nat Term := .ofList fs
  for (_, t, c) in made.mergeSort (fun a b => a.1 ≤ b.1) do
    let t' := (({ s := known } : Sym).ofS t).getD t
    let t := if (t'.within 100).isSome then t' else match c.s with | r :: _ => .reg r | [] => t'
    for r in c.s do if t ≠ .reg r then fs := (r, t) :: fs; known := known.insert r t
    for l in c.t do rel := (l, t) :: rel
  -- what is known of a register goes into the values of the others
  for _ in [0:3] do
    let y : Sym := { s := .ofList fs }
    fs := fs.map fun (r, t) => (r, if t.regs.contains r then t else (y.ofS t).getD t)
  return (fs, rel)

/-- The cuts for a target whose blocks begin at `places` of the source: what holds on the first way into a cut is claimed, and what does
not hold on another way is taken away, until nothing changes. `known`, `oneT`: values of registers of source and target that are
assigned once, `comp` what others were computed from; `liveS`, `liveT`: what a cut has to speak about; the
source has `nS` registers, those from there on are new in the target. -/
def findCuts (w : Pair) (places : Array (Option (Nat × Nat))) (liveS liveT : Nat → List Nat)
    (one oneT : HashMap Nat Term) (nS entry : Nat) (entryRel : List (Nat × Term))
    (comp : HashMap Nat Term := {}) : Except String Cuts := do
  let (S, T) := (w.S, w.T)
  let catching := T.handlers
  let mut cuts : Cuts := places.mapIdx fun j p => p.map fun p => { at_ := p, catches := catching.contains j }
  let mut same : HashMap Nat (List Same) := {}  -- by target block
  let some p0 := (places[entry]?).join | throw "no entry"
  cuts := cuts.set! entry (some { at_ := p0, rel := entryRel })
  let mut todo : Array Nat := #[entry]
  let mut steps := 0
  while todo.size > 0 do
    let j := todo.back!
    todo := todo.pop
    steps := steps + 1
    if steps > 40 * places.size + 1000 then throw "the claims do not settle"
    let some c := (cuts[j]?).join | throw s!"no cut {j}"
    let es ← match walk w fuel c.start (c.src S) T.blocks[j]!.ops T.blocks[j]!.exit with
      | .ok es => .ok es
      | .error m => .error s!"target block {j} (source {c.at_.1}:{c.at_.2}): {m.msg}\n  facts {repr c.facts}\n  rel {repr c.rel}"
    for (k, y) in es do
      if k == entry then continue  -- its claims are fixed; checkCut looks whether they hold
      let some d := (cuts[k]?).join | throw s!"no cut {k}"
      let (cs, changed) := match same[k]? with
        | some cs =>
          let cs' := (cs.map fun (c : Same) => c.split y).flatten
          (cs', cs'.length ≠ cs.length || (cs'.map Same.size).sum ≠ (cs.map Same.size).sum)
        | none =>
          let rs := liveS k
          let ls := liveT k
          let rs := rs ++ (ls.filter fun l => l < nS && !rs.contains l)
          let live : HashSet Nat := .ofList rs
          let made := if comp.isEmpty then [] else (rs ++ ls.filter (!live.contains ·)).flatMap fun r => match (comp[r]? : Option Term) with
            | none | some (Term.reg _) | some (Term.cst _) | some (Term.sym ..) => []
            | some e => [(r, by_ comp live.contains 5 e), (r, e)].filter fun (e : Nat × Term) => (e.2.within 100).isSome
          let defs := rs.filterMap (one[·]?) ++ ls.filterMap (oneT[·]?)
          let terms := (rs.filterMap y.getS ++ ls.filterMap y.getT).flatMap (viaBase y rs)
            ++ (if comp.isEmpty then [] else defs.map (by_ comp live.contains 5)) ++ defs
          -- by value; the terms go to the group whose value they have
          (Same.split' { s := rs, t := ls, own := made } terms y, true)
      if changed then
        same := same.insert k cs
        let (facts, rel) := claims cs
        cuts := cuts.set! k (some { d with facts, rel, tries := y.tries })
        if !todo.contains k then todo := todo.push k
  -- blocks that nothing reaches claim nothing and are not checked
  return cuts.mapIdx fun j c => if j == entry || same.contains j then c else none

/-! ### What the collector must find -/

/-- What is needed before an operation (`Needs`), if l is what is needed behind it, and `caught` what blocks need that catch errors. `loose`: what the
allocation of registers keeps, `Block.all` and every register that is read at all. The search for places in the target looks at these. -/
def Op.need (caught : HashSet Nat) (op : Op) (l : HashSet Nat) (loose := false) : HashSet Nat := match op with
  | .set d e => if !loose && e.reads.isEmpty && !l.contains d && !caught.contains d then l else (l.erase d).insertMany e.regs
  | op => (match op.dst? with | some d => l.erase d | none => l).insertMany op.uses

/-- What is needed behind the operations of a block, if `needs` is what the blocks need. -/
def Block.need (b : Block) (needs : Array (HashSet Nat)) (loose := false) : HashSet Nat :=
  HashSet.ofList (b.exit.uses ++ (if loose then b.all else b.next).flatMap fun t => needs[t]!.toList)

/-- What each block needs, and what blocks need that catch errors. -/
def needsOf (P : Prog) (loose := false) : Array (HashSet Nat) × HashSet Nat := Id.run do
  let n := P.blocks.size
  let handlers := P.handlers
  let mut pred : Array (List Nat) := Array.replicate n []
  for j in [0:n] do for t in P.blocks[j]!.all do pred := pred.modify t (j :: ·)
  let mut needs : Array (HashSet Nat) := Array.replicate n {}
  let mut caught : HashSet Nat := {}
  let mut more := true
  while more do
    let mut todo : Array Nat := Array.range n
    let mut queued : Array Bool := Array.replicate n true
    while todo.size > 0 do
      let j := todo.back!
      todo := todo.pop
      queued := queued.set! j false
      let l := P.blocks[j]!.ops.foldr (Op.need caught · · loose) (P.blocks[j]!.need needs loose)
      if l.size > needs[j]!.size then
        needs := needs.set! j l
        for p in pred[j]! do if !queued[p]! then todo := todo.push p; queued := queued.set! p true
    let size := caught.size
    for h in handlers do caught := caught.insertMany needs[h]!
    more := caught.size > size
  return (needs, caught)

/-- A large set of registers as in `Constants`. -/
def constantsOf (P : Prog) (params : List Nat) : HashSet Nat := Id.run do
  let mut good : HashSet Nat := {}
  let mut bad : HashSet Nat := HashSet.ofList params
  let mut copies : List (Nat × Nat) := []
  for b in P.blocks do for op in b.ops do
    match op with
    | .set d (.cst _) | .set d (.sym ..) => good := good.insert d
    | .set d (.reg q) => good := good.insert d; copies := (d, q) :: copies
    | op => if let some d := op.dst? then bad := bad.insert d
  copies := copies.reverse
  let mut size := bad.size + 1
  while bad.size ≠ size do
    size := bad.size
    for (d, q) in copies do if bad.contains q || !good.contains q then bad := bad.insert d
  return good.filter (!bad.contains ·)

/-- For every call of P what is needed behind it, for the blocks that catch errors what they need, without what is `apart`; and always `callers`. -/
def listsOf (P : Prog) (apart : Nat → Bool) (needs : Array (HashSet Nat)) (caught : HashSet Nat) (callers : List Nat)
    (loose := false) : Lists := Id.run do
  let names (l : HashSet Nat) : List Nat := l.toList.filter (!apart ·) ++ callers
  let mut calls := #[]
  let mut wanted : Array (List Nat) := Array.replicate P.blocks.size []
  for b in P.blocks do
    let mut need := b.need needs loose
    let mut l := []
    for op in b.ops.reverse do
      if let .call f _ d pos _ := op then l := (if looksUp f pos then [] else names (match d with | some d => need.erase d | none => need)) :: l
      need := op.need caught need loose
    calls := calls.push l
    if let .enter _ _ _ h := b.exit then wanted := wanted.set! h (names needs[h]!)
  return { calls, wanted }

/-- The lists for T that name the values which those of S name, given the claims `cs` for the pair w without lists. At first each call of T
has a number that is no register; there the walk stops, and says what is known. -/
def namesOf (w : Pair) (l : Lists) (T : Prog) (float : Nat → Bool) (cs : Cuts) : Except String Lists := do
  let mark := 4000000
  let S := w.S.show l
  -- registers of T that hold something at the call
  let (needs, caught) := needsOf T true
  let live := listsOf T (fun _ => false) needs caught [] true
  let mut marks : Array (List (List Nat)) := #[]
  let mut own : Array (Nat × List Nat) := #[]  -- for each number the block, and `live`
  for h : b in [0:live.calls.size] do
    let mut m := []
    for l in live.calls[b] do m := [mark + own.size] :: m; own := own.push (b, l)
    marks := marks.push m.reverse
  let mut wanted : Array (List Nat) := Array.replicate T.blocks.size []
  for h in T.handlers do
    if let some (some c) := cs[h]? then
      let mut m := []
      for r in S.wanted[c.at_.1]?.getD [] do
        let t := (c.facts.lookup r).getD (.reg r)
        if r ≥ hidden || c.rel.contains (r, t) && needs[h]!.contains r then m := r :: m
        else match c.rel.find? fun (q, t') => t' == t && needs[h]!.contains q && q < hidden && !float q with
          | some (q, _) => m := q :: m
          | none => throw s!"block {h} catches errors and does not have register {r} of the program"
      wanted := wanted.set! h m.reverse
  let mut names : Array (List Nat) := Array.replicate own.size []
  let mut T := (T.show { calls := marks, wanted }).pure
  for h : j in [0:cs.size] do
    if let some c := cs[j] then
      let mut stopped := true
      while stopped do  -- once more from the beginning of the block, until no number is left on any way
        stopped := false
        let mut at_ := (c.start, c.src S, T.blocks[j]!.ops, T.blocks[j]!.exit)
        let mut more := true
        while more do
          let (y, c, ops, x) := at_
          match walk { w with S, T } fuel y c ops x with
          | .ok _ => more := false
          | .error e =>
            let some (y, c, .call f args d pos [n] :: r, x) := e.here | throw s!"target block {j}: {e.msg}"
            let (some (b, live), .call _ _ _ _ seen :: _) := (own[n - mark]?, c.ops) | throw s!"target block {j}: {e.msg}"
            if n < mark then throw s!"target block {j}: {e.msg}"
            let mut m := []
            for r in seen do
              let v := y.getS r
              if r ≥ hidden || live.contains r && y.getT r == v then m := r :: m
              else match live.find? fun q => y.getT q == v && q < hidden && !float q with
                | some q => m := q :: m
                | none => throw s!"call of {repr f} {repr pos}: the target does not have what the program needs later: register {r}, {repr v}"
            let l := m.reverse
            names := names.set! (n - mark) l
            T := { T with blocks := T.blocks.modify b fun b => { b with ops := b.ops.map fun
              | .call f args d pos seen => .call f args d pos (if seen = [n] then l else seen)
              | op => op } }
            at_ := (y, c, .call f args d pos l :: r, x)
            stopped := true
  let mut calls : Array (List (List Nat)) := Array.replicate live.calls.size []
  for h : k in [0:own.size] do calls := calls.modify own[own.size - 1 - k]!.1 (names[own.size - 1 - k]! :: ·)
  return { calls, wanted }

/-- The lists for the machine code T, given those of P: `loc` says where it keeps a register of P, `snap` where that is while a try is active. T has the calls of P
in the order of its words, where the blocks of P begin at `at_`, and besides them only those of failed checks. -/
def listsOfCode (P T : Prog) (l : Lists) (at_ : Array Nat) (sites : List (Nat × Nat)) (loc : Nat → Nat) (snap : Nat → Nat → Nat) : Lists := Id.run do
  let mut todo : List (List Nat) := []
  for (_, k) in ((at_.zipIdx).qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 < b.2).reverse do
    let mut own : List (List Nat) := []
    let mut j := k
    for _ in [0:P.blocks.size] do
      own := own ++ l.calls[j]!
      match P.blocks[j]!.exit with | .enter _ _ t _ => j := t | _ => break  -- the rest of a block behind an `rt_try_enter`
    todo := own ++ todo
  let mut calls := #[]
  for b in T.blocks do
    let mut own := []
    for op in b.ops do
      if let .call f .. := op then
        if f.any fun f => noret f || f == "rt_stack_overflow" then own := [] :: own
        else
          own := (todo.headD []).map loc :: own
          todo := todo.tail
    calls := calls.push own.reverse
  let mut wanted : Array (List Nat) := Array.replicate T.blocks.size []
  for ((h, site), k) in sites.zip P.handlers do wanted := wanted.set! h ((l.wanted[k]!).map fun r => snap site (loc r))
  return { calls, wanted }

end Zepto
