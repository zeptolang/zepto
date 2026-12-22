"""Is every rule of the checker needed, and does Zepto/Cases.lean show it?      usage: rules.py [--jobs 2] [WORD ...]

Each rule below is switched off in a copy of proofs/ (the text on the left is replaced by the one on the right), and Cases.lean or CasesX86.lean must
then fail. A rule whose absence nothing notices is either not needed or not shown. Exit status 1 if there is one.
WORD: only the rules whose description contains one of them."""
import concurrent.futures, os, queue, re, shutil, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
proofs = os.path.dirname(here)
lake = os.path.abspath(os.path.join(proofs, "..", "..", "lean", "toolchain", "bin", "lake"))
W, C, X = "Zepto/Walk.lean", "Zepto/Check.lean", "Zepto/CheckX86.lean"
RULES = [
    (W, "store: size", "if n = n' ∧ (y.ofS a)", "if (y.ofS a)"),
    (W, "store: address", "(y.ofS a).isSome ∧ y.ofS a = y.ofT a' ∧ (y.ofS v)", "(y.ofS v)"),
    (W, "store: value", "∧ (y.ofS v).isSome ∧ y.ofS v = y.ofT v' then .ok (some { y with ew := y.ew + 1 })", "then .ok (some { y with ew := y.ew + 1 })"),
    (W, "store: changes the memory", "y.ofS v = y.ofT v' then .ok (some { y with ew := y.ew + 1 })", "y.ofS v = y.ofT v' then .ok (some y)"),
    (W, "map_set as store: size", "if n' = 8 ∧ y.found", "if y.found"),
    (W, "map_set as store: the key is there", "∧ y.found m k true ∧ y.ofT a'", "∧ y.ofT a'"),
    (W, "map_set as store: address", "∧ y.ofT a' = some (.find y.ew m k)", ""),
    (W, "map_set as store: value", "∧ y.ofT v' = some v then .ok (some { y with ew := y.ew + 1 })", "then .ok (some { y with ew := y.ew + 1 })"),
    (W, "map_set as store: changes the memory", "∧ y.ofT v' = some v then .ok (some { y with ew := y.ew + 1 })", "∧ y.ofT v' = some v then .ok (some y)"),
    (W, "map_getOr: the key is there", "if y.found m k true then .go { y with s := y.s.insert r (.load y.ew 8 (.find y.ew m k)) }\n      else", "if !y.found m k false then .go { y with s := y.s.insert r (.load y.ew 8 (.find y.ew m k)) }\n      else"),
    (W, "map_getOr: the key is not there", "else if y.found m k false then .go { y with s := y.s.insert r d } else .no", "else .go { y with s := y.s.insert r d }"),
    (W, "map_at: the key is there", "| some \"map_at\", some [m, k] => if y.found m k true then", "| some \"map_at\", some [m, k] => if true then"),
    (W, "check: condition", "if normCond v' = (u, b) ∧ sym = sym'", "if sym = sym'"),
    (W, "check: function", "(u, b) ∧ sym = sym' ∧ pos", "(u, b) ∧ pos"),
    (W, "check: place", "sym = sym' ∧ pos = pos' ∧", "sym = sym' ∧"),
    (W, "check: arguments", "pos = pos' ∧ (args.mapM y.ofS).isSome ∧ args.mapM y.ofS = args'.mapM y.ofT then\n        .ok", "pos = pos' then\n        .ok"),
    (W, "check: what it tells", "facts := (u, !b) :: y.facts } )".replace("} )", "})"), "facts := (u, b) :: y.facts })"),
    (W, "check left out by the source: known", "if y.knows u (!b) then .go y else", "if true then .go y else"),
    (W, "check left out by the target: known", "if y.knows u (!b) then some false else", "if true then some false else"),
    (W, "check that fails, source: does not return", "y.knows u b && noret sym then .fails", "y.knows u b then .fails"),
    (W, "check that fails, target: does not return", "y.knows u b && noret sym then some true", "y.knows u b then some true"),
    (W, "call: function", "if f = f' ∧ pos = pos'", "if pos = pos'"),
    (W, "call: place", "if f = f' ∧ pos = pos' ∧", "if f = f' ∧"),
    (W, "call: arguments", "(args.mapM y.ofS).isSome ∧ args.mapM y.ofS = args'.mapM y.ofT then\n      if", "true then\n      if"),
    (W, "call: registers it changes", "t := putDst (eraseAll y.t killed) dst'", "t := putDst y.t dst'"),
    (W, "call: changes the memory", "ew := y.ew + 1, eh := y.ew + 1, nr := y.nr + 1, tries })", "eh := y.ew + 1, nr := y.nr + 1, tries })"),
    (W, "call: changes headers", "ew := y.ew + 1, eh := y.ew + 1, nr := y.nr + 1, tries })", "ew := y.ew + 1, nr := y.nr + 1, tries })"),
    (W, "call: each result is another", "eh := y.ew + 1, nr := y.nr + 1, tries })", "eh := y.ew + 1, tries })"),
    (W, "call: what does not come back", "| some g, _ => noret g", "| some _, _ => true"),
    (W, "leaving a try: it is active", "| [] => none\n  | (b, _) :: r => if sameOffset", "| [] => some []\n  | (b, _) :: r => if sameOffset"),
    (W, "error: anything but a store may throw", "| .store .. => false\n  | _ => true", "| _ => false"),
    (W, "error: a store does not throw", "| .store .. => false\n  | _ => true", "| _ => true"),
    (W, "error: registers a call changes", "t := (eraseAll y.t killed).insert excLoc", "t := y.t.insert excLoc"),
    (W, "error: the message is not null", "facts := (.op2 (.cmp .eq) (.res y.nr) (.cst 0), false) :: y.facts, tries := r", "tries := r"),
    (W, "cut point: the source has moved", "if c.moved ∧ q = (c.i, c.p)", "if q = (c.i, c.p)"),
    (W, "cut point: the source is there", "if c.moved ∧ q = (c.i, c.p)", "if c.moved"),
    (W, "branch: the same question", "if u = u' then both", "if true then both"),
    (W, "branch: which way, one side", "(.at_ S (if b = b' then t' else f')) [] (.jmp t)", "(.at_ S t') [] (.jmp t)"),
    (W, "branch: which way, other side", "(.at_ S (if b = b' then f' else t')) [] (.jmp f)", "(.at_ S f') [] (.jmp f)"),
    (W, "branch of the source alone: known, yes", "if y.knows u b then some (y, .at_ S t)", "if true then some (y, .at_ S t)"),
    (W, "branch of the source alone: known, no", "else if y.knows u (!b) then some (y, .at_ S f) else none", "else some (y, .at_ S f)"),
    (W, "branch of the target alone: what it tells", "{ y with facts := (u, !b) :: y.facts } c [] (.jmp f)", "{ y with facts := (u, b) :: y.facts } c [] (.jmp f)"),
    (W, "return: no active try", "if !y.tries.isEmpty then .error \"a return inside a try\"\n        else if", "if"),
    (W, "return: the same values", "if (vs.mapM y.ofT).isSome ∧ vs'.mapM y.ofS = vs.mapM y.ofT then", "if true then"),
    (W, "entering a try: the same frame", "if s = frameSym ∧ y.ofS a' = some (.sym s o) ∧", "if s = frameSym ∧"),
    (W, "entering a try: the same place", "∧ pos' = pos ∧ cut h", "∧ cut h"),
    (W, "entering a try: the block that catches", "∧ cut h = some (h', 0) ∧", "∧"),
    (W, "entering a try: another frame than the active ones", " ∧ y.tries.all (fun (b, _) => !sameOffset o b) then", " then"),
    (W, "entering a try: registers it changes", "{ y with t := eraseAll y.t T.killed, ew := y.ew + 1, eh", "{ y with ew := y.ew + 1, eh"),
    (W, "entering a try: changes the memory", "T.killed, ew := y.ew + 1, eh := y.ew + 1, tries", "T.killed, eh := y.ew + 1, tries"),
    (W, "entering a try: changes headers", "T.killed, ew := y.ew + 1, eh := y.ew + 1, tries", "T.killed, ew := y.ew + 1, tries"),
    (W, "claims: the active tries", "c.tries == y.tries && (!c.catches", "(!c.catches"),
    (W, "claims: a message", "(!c.catches || (y.getS excLoc).any fun m => y.knows (.op2 (.cmp .eq) m (.cst 0)) false) &&", ""),
    (W, "claims: registers of the source", "c.facts.all (fun (r, t) => y.ofS t == y.getS r) &&", ""),
    (W, "claims: locations of the target", "c.rel.all (fun (l, t) => (y.ofS t).isSome && (y.ofS t == y.getT l || (y.ofS t).map y.reduce == y.getT l))", "true"),
    (C, "start: calls change no register of the source", "if !S.killed.isEmpty then .error \"calls change locations of the source\"\n    else if", "if"),
    (C, "start: at the beginning", "c.at_ == (S.blocks.size - 1, 0) && c.tries", "c.tries"),
    (C, "start: no active try", "c.tries.isEmpty && !c.catches", "!c.catches"),
    (C, "start: no message", "&& !c.catches && start", "&& start"),
    (C, "start: parameters", "start.all (fun (l, r) => c.rel.contains (l, .reg r)) &&", ""),
    (C, "start: one name for each register", "&& c.rel.find? (·.2 == .reg r) == some (l, .reg r)", ""),
    (C, "start: only names", "| _ => false) &&\n  c.facts", "| _ => true) &&\n  c.facts"),
    (C, "start: a register with a value has no name", "| .reg r => !c.given r && c.rel", "| .reg r => c.rel"),
    (C, "start: values do not depend on each other", "t.regs.all (fun r => !c.given r) &&", ""),
    (C, "start: one value for each register", "&& c.facts.find? (·.1 == r) == some (r, t)", ""),
    (C, "readings: header, target", "| .set d (.hdr _ a), .set d' (.load _ 8 a') => d == d' && a == a'", "| .set d (.hdr _ a), .set d' (.load _ 8 a') => a == a'"),
    (C, "readings: header, address", "| .set d (.hdr _ a), .set d' (.load _ 8 a') => d == d' && a == a'", "| .set d (.hdr _ a), .set d' (.load _ 8 a') => d == d'"),
    (C, "readings: search, target", "=> d == d' && m == m' && k == k'", "=> m == m' && k == k'"),
    (C, "readings: search, map", "d == d' && m == m' && k == k'", "d == d' && k == k'"),
    (C, "readings: search, key", "d == d' && m == m' && k == k'", "d == d' && m == m'"),
    (C, "readings: other operations", "| o, o' => o == o'", "| _, _ => true"),
    (C, "readings: as many operations", "| _, _ => false\n\ndef sameExit", "| _, _ => true\n\ndef sameExit"),
    (C, "readings: results", "| .ret vs, x => x == .ret (vs ++ kept.map .reg)", "| .ret _, _ => true"),
    (C, "readings: other exits", "| x, x' => x' == x", "| _, _ => true"),
    (C, "readings: the first keeps registers over calls", "P.killed.isEmpty && Q.killed.isEmpty &&", "Q.killed.isEmpty &&"),
    (C, "readings: the second keeps registers over calls", "P.killed.isEmpty && Q.killed.isEmpty &&", "P.killed.isEmpty &&"),
    (C, "readings: the place of the message is not kept", "!kept.contains excLoc &&", ""),
    (C, "readings: as many blocks", "P.blocks.size == Q.blocks.size &&\n", "\n"),
    (C, "headers: read through registers of the source", "return (bases f.after).all known.contains", "return true"),
    (C, "headers: a marked copy is no copy", 'if i.op == "mov" && !i.hdr && d ≠ a', 'if i.op == "mov" && d ≠ a'),
    (C, "headers: asked by zcheck", 'if !basesOk f then throw "a header is read through a register that may be null"\n', "\n"),
    (C, "frame: a try has room", 'i.sym != "rt_try_enter" || within', 'true || within'),
    (C, "frame: a store stays inside", "i.b.isSome || within", "true || within"),
    (C, "frame: from the beginning", "0 ≤ k && k + n", "k + n"),
    (C, "readings: kept registers are not written", "&& p.ops.all (fun o => o.dst?.all fun d => !kept.contains d) &&\n", "&&\n"),
    (W, "floats: the first operand of the comparison", "if a' = a ∧ b' = b then r &&&", "if b' = b then r &&&"),
    (W, "floats: the second operand of the comparison", "if a' = a ∧ b' = b then r &&&", "if a' = a then r &&&"),
    (W, "floats: a comparison that did not hold", "r &&& (if k then m else ~~~m)", "r &&& m"),
    (W, "floats: a comparison that held", "r &&& (if k then m else ~~~m)", "r &&& ~~~m"),
    (W, "floats: one with itself is equal or NaN", "if a = b then y.ways a b &&& 10 else if after", "if after"),
    (W, "floats: the operands the other way round", "then swapMask (y.ways b a) else", "then y.ways b a else"),
    (W, "floats: a question is answered by what is known", "y.rel p q &&& (if b then ~~~m else m) == 0", "true"),
    (W, "floats: answered yes", "(if b then ~~~m else m) == 0", "m == 0"),
    (W, "floats: answered no", "(if b then ~~~m else m) == 0", "~~~m == 0"),
    (W, "idiv: the question asked before", "| .op3 .divBad h l d => y.facts.contains (u, b) || ", "| .op3 .divBad h l d => "),
    (W, "idiv: only that it does not fail", "(!b && h == mkOp2", "(h == mkOp2"),
    (W, "idiv: the upper half is the sign", "!b && h == mkOp2 .sar l (.cst 63) && y", "!b && y"),
    (W, "idiv: the divisor is neither 0 nor -1", "(.cst 63) && y.facts.contains (small d, true))", "(.cst 63))"),
    (W, "division by 0 or -1 as a product", "if y.knows (small d) false then mkOp2 .mul a d else t", "mkOp2 .mul a d"),
    (W, "the smallest int: how the code asks for it", "mkOp2 .ovfSub n (.cst 1)", "mkOp2 .ovfSub n (.cst 2)"),
    (W, "rounding: too large for an int, it is whole", "if y.knows (isMin n) true then some a else if", "if true then some a else if"),
    (W, "rounding: small enough for an int", "if !y.knows (isMin n) false then none", "if false then none"),
    (W, "rounding: cut off on the right side", "else if y.rel w a &&& r.bit = 0 then", "else if true then"),
    (W, "rounding: cut off on the wrong side", "else if y.rel w a &&& ~~~r.bit = 0 then", "else if true then"),
    (W, "rounding: the sign of zero", "then some (mkOp2 .or sign w)", "then some w"),
    (W, "rounding down", "y.round .gt .fsub a", "y.round .lt .fsub a"),
    (W, "rounding up", "y.round .lt .fadd a", "y.round .gt .fadd a"),
    (W, "the smaller of two floats: not equal", "if m &&& 10 = 0 then mk3 .sel (mkRel 1 a b) a b else if m &&& 13 = 0 then mkOp2 .or a b else if m &&& 7 = 0 then", "if m &&& 8 = 0 then mk3 .sel (mkRel 1 a b) a b else if m &&& 13 = 0 then mkOp2 .or a b else if m &&& 7 = 0 then"),
    (W, "the smaller of two floats: none is NaN", "if m &&& 10 = 0 then mk3 .sel (mkRel 1 a b) a b else if m &&& 13 = 0 then mkOp2 .or a b else if m &&& 7 = 0 then", "if m &&& 2 = 0 then mk3 .sel (mkRel 1 a b) a b else if m &&& 13 = 0 then mkOp2 .or a b else if m &&& 7 = 0 then"),
    (W, "the smaller of two floats as `or`: none is NaN", "if m &&& 10 = 0 then mk3 .sel (mkRel 1 a b) a b else if m &&& 13 = 0 then mkOp2 .or a b else if m &&& 7 = 0 then", "if m &&& 10 = 0 then mk3 .sel (mkRel 1 a b) a b else if m &&& 5 = 0 then mkOp2 .or a b else if m &&& 7 = 0 then"),
    (W, "the smaller of two floats as `or`: they are equal", "if m &&& 10 = 0 then mk3 .sel (mkRel 1 a b) a b else if m &&& 13 = 0 then mkOp2 .or a b else if m &&& 7 = 0 then", "if m &&& 10 = 0 then mk3 .sel (mkRel 1 a b) a b else if m &&& 8 = 0 then mkOp2 .or a b else if m &&& 7 = 0 then"),
    (W, "the smaller of two floats as a sum: one is NaN", "if m &&& 10 = 0 then mk3 .sel (mkRel 1 a b) a b else if m &&& 13 = 0 then mkOp2 .or a b else if m &&& 7 = 0 then", "if m &&& 10 = 0 then mk3 .sel (mkRel 1 a b) a b else if m &&& 13 = 0 then mkOp2 .or a b else if true then"),
    (W, "the larger of two floats: not equal", "if m &&& 10 = 0 then mk3 .sel (mkRel 4 a b) a b else if m &&& 13 = 0 then mkOp2 .and a b else if m &&& 7 = 0 then", "if m &&& 8 = 0 then mk3 .sel (mkRel 4 a b) a b else if m &&& 13 = 0 then mkOp2 .and a b else if m &&& 7 = 0 then"),
    (W, "the larger of two floats: none is NaN", "if m &&& 10 = 0 then mk3 .sel (mkRel 4 a b) a b else if m &&& 13 = 0 then mkOp2 .and a b else if m &&& 7 = 0 then", "if m &&& 2 = 0 then mk3 .sel (mkRel 4 a b) a b else if m &&& 13 = 0 then mkOp2 .and a b else if m &&& 7 = 0 then"),
    (W, "the larger of two floats as `and`: none is NaN", "if m &&& 10 = 0 then mk3 .sel (mkRel 4 a b) a b else if m &&& 13 = 0 then mkOp2 .and a b else if m &&& 7 = 0 then", "if m &&& 10 = 0 then mk3 .sel (mkRel 4 a b) a b else if m &&& 5 = 0 then mkOp2 .and a b else if m &&& 7 = 0 then"),
    (W, "the larger of two floats as `and`: they are equal", "if m &&& 10 = 0 then mk3 .sel (mkRel 4 a b) a b else if m &&& 13 = 0 then mkOp2 .and a b else if m &&& 7 = 0 then", "if m &&& 10 = 0 then mk3 .sel (mkRel 4 a b) a b else if m &&& 8 = 0 then mkOp2 .and a b else if m &&& 7 = 0 then"),
    (W, "the larger of two floats as a sum: one is NaN", "if m &&& 10 = 0 then mk3 .sel (mkRel 4 a b) a b else if m &&& 13 = 0 then mkOp2 .and a b else if m &&& 7 = 0 then", "if m &&& 10 = 0 then mk3 .sel (mkRel 4 a b) a b else if m &&& 13 = 0 then mkOp2 .and a b else if true then"),
    (W, "float to int: it fits", "if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t", "if true then n else if !y.knows (isMin n) true then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t"),
    (W, "float to int: it does not fit", "if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t", "if y.knows (isMin n) false then n else if false then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t"),
    (W, "float to int, 0: it is NaN", "if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t", "if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t\n    else if true then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t"),
    (W, "float to int, the largest: it is not NaN", "if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t", "if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 3 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t"),
    (W, "float to int, the largest: it is above 0", "if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t", "if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 8 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t"),
    (W, "float to int, the smallest: it is not NaN", "if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t", "if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 4 = 0 then n else t"),
    (W, "float to int, the smallest: it is not above 0", "if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 12 = 0 then n else t", "if y.knows (isMin n) false then n else if !y.knows (isMin n) true then t\n    else if m &&& 7 = 0 then .cst 0 else if m &&& 11 = 0 then .op1 .not n else if m &&& 8 = 0 then n else t"),
    (W, "branch of the target alone: what it tells, yes", "{ y with facts := (u, b) :: y.facts } c [] (.jmp t)", "{ y with facts := (u, !b) :: y.facts } c [] (.jmp t)"),
    (W, "branch of the target alone: the source waits", "else if c.moved && stay (c.i, c.p) then split ()", "else if false then split ()"),
    (W, "branch of the target alone: only a source that moved waits", "c.moved && stay (c.i, c.p)", "stay (c.i, c.p)"),
    (C, "readings: fma, target", "d == d' && a == a' && b == b' && c == c'", "a == a' && b == b' && c == c'"),
    (C, "readings: fma, first factor", "d == d' && a == a' && b == b' && c == c'", "d == d' && b == b' && c == c'"),
    (C, "readings: fma, second factor", "d == d' && a == a' && b == b' && c == c'", "d == d' && a == a' && c == c'"),
    (C, "readings: fma, summand", "d == d' && a == a' && b == b' && c == c'", "d == d' && a == a' && b == b'"),
    (X, "x86-64: optimize is checked", "  checkOpt f\n  checkTidy f\n  checkCode f\n", "  checkTidy f\n  checkCode f\n"),
    (X, "x86-64: x86_tidy is checked", "  checkOpt f\n  checkTidy f\n  checkCode f\n", "  checkOpt f\n  checkCode f\n"),
    (X, "x86-64: the code is checked", "  checkOpt f\n  checkTidy f\n  checkCode f\n", "  checkOpt f\n  checkTidy f\n"),
    (X, "x86-64: headers", 'if !basesOk f then throw "a header is read through a register that may be null"', 'if false then throw ""'),
    (X, "x86-64: the frame", 'if !framesOk f then throw "a write beside the words of the frame"', 'if false then throw ""'),
    (X, "x86-64: the two readings", "if !bridge P S (xKept.map keptReg) then throw", "if false then throw"),
]
# Without these two the theorem would still be true (the registers of the source can be given the values that the claims compute), but
# the proof in CheckProof.lean takes the simpler way and uses them. No program shows them.
PROOF = {"start: values do not depend on each other", "start: one value for each register"}


def main():
    a, jobs, words = sys.argv[1:], 2, []
    while a:
        x = a.pop(0)
        if x == "--jobs" and a: jobs = int(a.pop(0))
        elif x.startswith("-"): sys.exit(__doc__)
        else: words.append(x)
    tmp = tempfile.mkdtemp(prefix="rules-")
    places = queue.Queue()
    for k in range(jobs):
        d = os.path.join(tmp, str(k))
        shutil.copytree(proofs, d, symlinks=True)
        places.put(d)

    def one(rule):
        f, what, old, new = rule
        d = places.get()
        path = os.path.join(d, f)
        text = open(path).read()
        try:
            if text.count(old) != 1: return what, f"the rule is not in {f} any more (found {text.count(old)} times): this list must follow", True
            open(path, "w").write(text.replace(old, new))
            r = subprocess.run([lake, "build", "Zepto.Cases", "Zepto.CasesX86"], cwd=d, capture_output=True, text=True)
            lines = re.findall(r"error: \S*(Cases(?:X86)?)\.lean:(\d+)", r.stdout)
            lines = sorted({(x, int(y)) for x, y in lines})
            if lines: return what, "shown by " + ", ".join(f"{x}:{y}" for x, y in lines[:6]) + (" ..." if len(lines) > 6 else ""), False
            if r.returncode == 0 and what in PROOF: return what, "only the proof needs it", False
            return what, "NOTHING NOTICES" if r.returncode == 0 else "does not build: " + r.stdout[-400:], True
        finally:
            open(path, "w").write(text)
            places.put(d)

    bad = 0
    rules = [r for r in RULES if not words or any(w in r[1] for w in words)]
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        for what, how, wrong in ex.map(one, rules):
            print(f"{what}: {how}", flush=True); bad += wrong
    shutil.rmtree(tmp)
    print(f"{len(rules)} rules, {bad} that nothing shows, {len([r for r in rules if r[1] in PROOF])} only for the proof")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
