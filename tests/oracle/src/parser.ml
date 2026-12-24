open Ast
open Lexer
type p = { t : (tok * int) array; mutable i : int; mutable nolam : bool }
let tk p = fst p.t.(p.i)
let ln p = snd p.t.(p.i)
let at p k = if p.i + k < Array.length p.t then fst p.t.(p.i + k) else EOF
let adv p = if p.i < Array.length p.t - 1 then p.i <- p.i + 1
let show = function
  | INT i -> Int64.to_string i | BIG s -> s | FLOAT f -> string_of_float f | STR s -> Printf.sprintf "%S" s
  | FSTR _ -> "f-string" | NAME s | KW s | OP s -> s | NL -> "end of line" | EOF -> "end of file"
let isop p o = tk p = OP o
let iskw p k = tk p = KW k
let bad p what = refuse (ln p) "expected %s, found %s" what (show (tk p))
let op p o = if isop p o then adv p else bad p o
let kw p k = if iskw p k then adv p else bad p k
let take p o = isop p o && (adv p; true)
let name p = match tk p with NAME s -> adv p; s | _ -> bad p "a name"
let nls p = while tk p = NL do adv p done
let e ln d = { d; ln }

(* ---- types ---- *)
let rec ty p : texpr =
  let t = match tk p with
    | NAME n ->
      adv p;
      if isop p "." then unsupported (ln p) "a reference to a table"
      else TyName n
    | OP "[" -> adv p; let t = ty p in op p "]"; TyList t
    | OP "{" -> adv p; nls p; let k = ty p in
      if take p ":" then (let v = ty p in nls p; op p "}"; TyMap (k, v)) else (nls p; op p "}"; TySet k)
    | OP "(" -> adv p; let t = ty p in
      if isop p "," then begin
        let l = ref [ t ] in
        while take p "," do if not (isop p ")") then l := ty p :: !l done;
        op p ")";
        if List.length !l < 2 then refuse (ln p) "a tuple has at least two parts";
        TyTuple (List.rev !l)
      end else (op p ")"; t)
    | KW "fn" -> adv p; op p "(";
      let l = ref [] in
      while not (isop p ")") do
        l := ty p :: !l; if not (isop p ")") then op p "," done;
      adv p;
      let r = if take p "->" then Some (ty p) else None in TyFn (List.rev !l, r)
    | _ -> bad p "a type" in
  let t = if isop p "(" then begin adv p; let r = rule p t in op p ")"; TyRule (t, r) end else t in
  let rec opt t = if take p "?" then opt (TyOpt t) else if take p "??" then opt (TyOpt t) else t in
  opt t
and rule p t =
  let l = ln p in
  let r0 = { lo = None; hi = None; re = None; oneof = []; date = false; datetime = false } in
  let num () =
    let s = if take p "-" then -1. else 1. in
    match tk p with INT i -> adv p; s *. Int64.to_float i | FLOAT f -> adv p; s *. f | _ -> bad p "a number" in
  let range () =
    let lo = if isop p ".." then None else Some (num ()) in
    op p "..";
    let hi = if isop p ")" || isop p "," then None else Some (num ()) in
    if lo = None && hi = None then refuse l "an empty rule";
    { r0 with lo; hi } in
  match t, tk p with
  | TyName "str", STR s ->
    adv p; let l = ref [ s ] in
    while take p "|" do (match tk p with STR s -> adv p; l := s :: !l | _ -> bad p "a string") done;
    { r0 with oneof = List.rev !l }
  | TyName "str", NAME "date" -> adv p; { r0 with date = true }
  | TyName "str", NAME "datetime" -> adv p; { r0 with datetime = true }
  | TyName "str", _ ->
    let r = range () in
    if take p "," then (match tk p with STR s -> adv p; { r with re = Some s } | _ -> bad p "a pattern") else r
  | (TyName ("int" | "float" | "big") | TyList _ | TySet _ | TyMap _), _ -> range ()
  | _ -> refuse l "this type takes no rule"

(* ---- expressions ---- *)
(* is the "(" here the start of "(a, b) =>"? *)
let lambda_ahead p =
  let rec go k d = match at p k with
    | OP ("(" | "[" | "{") -> go (k + 1) (d + 1)
    | OP (")" | "]" | "}") -> if d = 1 then at p (k + 1) = OP "=>" else go (k + 1) (d - 1)
    | EOF -> false
    | _ -> go (k + 1) d in
  go 0 0

(* "{" after "=>": a map if a ":" comes before the end of the first line or part *)
let map_ahead p =
  let rec go k d = match at p k with
    | OP ("(" | "[" | "{") -> go (k + 1) (d + 1)
    | OP (")" | "]" | "}") -> if d = 1 then false else go (k + 1) (d - 1)
    | OP ":" when d = 1 -> true
    | (NL | OP (";" | "," | "=" | "=>")) when d = 1 && k > 1 -> false
    | KW ("let" | "return" | "for" | "while" | "try" | "if" | "match") when d = 1 -> false
    | EOF -> false | _ -> go (k + 1) d in
  go 0 0
(* "{3}", "{1, 2}": a set where a statement could start *)
let set_ahead p =
  let rec go k d comma = match at p k with
    | OP ("(" | "[" | "{") -> go (k + 1) (d + 1) comma
    | OP (")" | "]" | "}") -> if d = 1 then comma || k = 2 else go (k + 1) (d - 1) comma
    | OP "," when d = 1 -> go (k + 1) d true
    | (NL | OP (";" | "=")) when d = 1 && k > 1 && not comma -> false
    | KW _ when d = 1 -> false | EOF -> false | _ -> go (k + 1) d comma in
  go 0 0 false
let with_lam p v f = let o = p.nolam in p.nolam <- v;
  let r = f () in p.nolam <- o; r

let rec expr p : expr =
  let l = ln p in
  match tk p with
  | NAME n when at p 1 = OP "=>" && not p.nolam -> adv p; adv p; lam p l [ n, None ]
  | OP "(" when not p.nolam && lambda_ahead p ->
    adv p;
    let ps = ref [] in
    while not (isop p ")") do
      let n = name p in
      let t = if take p ":" then Some (ty p) else None in
      ps := (n, t) :: !ps;
      if not (isop p ")") then op p ","
    done;
    adv p; op p "=>"; lam p l (List.rev !ps)
  | _ ->
    let a = or_ p in
    if not p.nolam && iskw p "if" then begin
      adv p; let c = or_ p in kw p "else"; let b = expr p in
      let s x = [ { s = SExpr x; sl = x.ln } ] in e l (EIf (c, s a, Some (s b)))
    end else a
and lam p l ps =
  if isop p "{" then e l (ELam (ps, LBlock (with_lam p false (fun () -> block p))))
  else e l (ELam (ps, LExpr (expr p)))
(* UNCLEAR 4: "??" binds more tightly than a comparison and more loosely than "|" *)
and coal p =
  let l = ln p in
  let a = bor p in
  if take p "??" then e l (ECoal (a, (match tk p with NAME _ when at p 1 = OP "=>" -> expr p | _ -> coal p))) else a
and or_ p = let l = ln p in let a = ref (and_ p) in
  while iskw p "or" do adv p; a := e l (EOr (!a, and_ p)) done; !a
and and_ p = let l = ln p in let a = ref (not_ p) in
  while iskw p "and" do adv p; a := e l (EAnd (!a, not_ p)) done; !a
and not_ p = let l = ln p in
  if iskw p "not" then (adv p; e l (ENot (not_ p))) else cmp p
and cmp p =
  let l = ln p in
  let a = coal p in
  let rec go acc = match tk p with
    | OP ("==" | "!=" | "<" | "<=" | ">" | ">=" as o) -> adv p; let b = coal p in go ((o, b) :: acc)
    | KW "in" -> adv p; let b = coal p in go (("in", b) :: acc)
    | KW "not" when at p 1 = KW "in" -> adv p; adv p; let b = coal p in go (("not in", b) :: acc)
    | _ -> List.rev acc in
  match go [] with [] -> a | r -> e l (ECmp (a, r))
and left p ops sub =
  let l = ln p in
  let a = ref (sub p) in
  let rec go () = match tk p with
    | OP o when List.mem o ops -> adv p; let b = sub p in a := e l (EBin (o, !a, b)); go ()
    | _ -> () in
  go (); !a
and bor p = left p [ "|" ] bxor
and bxor p = left p [ "^" ] band
and band p = left p [ "&" ] shift
and shift p = left p [ "<<"; ">>" ] add
and add p = left p [ "+"; "-" ] mul
and mul p = left p [ "*"; "/"; "//"; "%" ] unary
and unary p = let l = ln p in match tk p with
  | OP ("-" | "+" | "~" as o) -> adv p; e l (EUn (o, unary p))
  | _ -> power p
and power p = let l = ln p in
  let a = postfix p in
  if take p "**" then e l (EBin ("**", a, unary p)) else a
and postfix p =
  let a = ref (prim p) in
  let rec go () =
    let l = ln p in
    match tk p with
    | OP "(" -> adv p; a := e l (ECall (!a, with_lam p false (fun () -> args p))); go ()
    | OP "[" -> adv p; a := with_lam p false (fun () -> index p l !a); go ()
    | OP "." -> adv p; (match tk p with
        | INT _ -> let i = prim p in a := e l (EIndex (!a, i))
        | _ -> a := e l (EField (!a, name p))); go ()
    | OP "!" -> adv p; a := e l (EUnwrap !a); go ()
    | _ -> () in
  go (); !a
(* UNCLEAR 42: no "a if c else b", no f(x for x in xs), no tuple of one part *)
and args p =
  let r = ref [] and named = ref false in
  while not (isop p ")") do
    (match tk p with
     | NAME n when at p 1 = OP "=" -> adv p; adv p; named := true;
       if List.mem_assoc (Some n) !r then refuse (ln p) "%s is given twice" n;
       r := (Some n, expr p) :: !r
     | _ -> if !named then refuse (ln p) "a plain argument after a named one"; 
       let x = expr p in
       let x = if iskw p "for" then e x.ln (EListC (x, clauses p)) else x in
       r := (None, x) :: !r);
    if not (isop p ")") then op p ","
  done;
  adv p; List.rev !r
and index p l a =
  let part () = match tk p with OP (":" | "]") -> None | _ -> Some (expr p) in
  let x = part () in
  if isop p "]" then begin
    adv p; match x with Some x -> e l (EIndex (a, x)) | None -> refuse l "empty index"
  end else begin
    op p ":"; let y = part () in
    let z = if take p ":" then part () else None in
    op p "]"; e l (ESlice (a, x, y, z))
  end
and clauses p =
  let r = ref [] in
  let rec go () =
    if iskw p "for" then begin
      adv p; let t = targets p in kw p "in"; let x = or_ p in r := CFor (t, x) :: !r; go ()
    end else if iskw p "if" then begin
      adv p; let c = or_ p in r := CIf c :: !r; go () end in
  go (); List.rev !r
and targets p =
  let one () = if take p "(" then (let t = targets p in op p ")"; t) else TgName (name p) in
  let t = one () in
  if isop p "," then begin
    let l = ref [ t ] in while take p "," do l := one () :: !l done; TgTuple (List.rev !l)
  end else t
and prim p : expr =
  let l = ln p in
  match tk p with
  | INT i -> adv p; e l (EInt i) | BIG s -> adv p; e l (EBig s) | FLOAT f -> adv p; e l (EFloat f)
  | STR s -> adv p;
    let s = ref s in
    let rec more () = match tk p with STR t -> adv p; s := !s ^ t; more () | _ -> () in
    more (); e l (EStr !s)
  | FSTR (h, ps) -> adv p; e l (EF (h, fparts ps))
  | KW "true" -> adv p; e l (EBool true) | KW "false" -> adv p; e l (EBool false)
  | KW "none" -> adv p; e l ENone
  | NAME n -> adv p; e l (EName n)
  | OP "(" -> adv p;
    with_lam p false (fun () ->
      let x = expr p in
      if isop p "," then begin
        let r = ref [ x ] in
        while take p "," do if not (isop p ")") then r := expr p :: !r done;
        op p ")";
        if List.length !r < 2 then refuse l "a tuple has at least two parts";
        e l (ETuple (List.rev !r))
      end else (op p ")"; x))
  | OP "[" -> adv p;
    with_lam p false (fun () ->
      if take p "]" then e l (EList [])
      else begin
        let x = expr p in
        if iskw p "for" then (let c = clauses p in op p "]"; e l (EListC (x, c)))
        else begin
          let r = ref [ x ] in
          while take p "," do if not (isop p "]") then r := expr p :: !r done;
          op p "]"; e l (EList (List.rev !r))
        end
      end)
  (* UNCLEAR 28: new lines inside a map or set are allowed after { and , and before } *)
  | OP "{" -> adv p; nls p;
    with_lam p false (fun () ->
      if take p "}" then e l (EMap [])
      else begin
        let item () = let k = expr p in
          if take p ":" then (nls p; let v = expr p in k, Some v) else k, None in
        let k, v = item () in
        nls p;
        if iskw p "for" then begin
          let c = clauses p in nls p; op p "}";
          match v with Some v -> e l (EMapC (k, v, c)) | None -> e l (ESetC (k, c))
        end else begin
          let r = ref [ k, v ] in
          while take p "," do nls p; if not (isop p "}") then (r := item () :: !r; nls p) done;
          op p "}";
          let r = List.rev !r in
          if v = None then
            e l (ESet (List.map (function k, None -> k | _ -> refuse l "map and set mixed") r))
          else e l (EMap (List.map (function k, Some v -> k, v | _ -> refuse l "map and set mixed") r))
        end
      end)
  | KW "if" -> if_ p
  | KW "match" -> match_ p
  | _ -> bad p "an expression"
and fparts ps = List.map (function
    | RLit s -> Lit s
    | RHole (s, l, sp) ->
      let q = { t = tokenize ~inner:true ~line:l s; i = 0; nolam = false } in
      let x = expr q in
      if tk q <> NL || at q 1 <> EOF then bad q "the end of the hole";
      Hole (x, Option.map fparts sp)) ps
and if_ p =
  let l = ln p in
  adv p;
  let c = with_lam p false (fun () -> expr p) in
  let a = block p in
  if iskw p "elif" then (let x = if_ p in e l (EIf (c, a, Some [ { s = SExpr x; sl = x.ln } ])))
  else if iskw p "else" && at p 1 = KW "if" then (adv p; let x = if_ p in e l (EIf (c, a, Some [ { s = SExpr x; sl = x.ln } ])))
  else if iskw p "else" then (adv p; let b = block p in e l (EIf (c, a, Some b)))
  else e l (EIf (c, a, None))
and match_ p =
  let l = ln p in
  adv p;
  let x = with_lam p false (fun () -> expr p) in
  op p "{"; nls p;
  let arms = ref [] in
  while not (isop p "}") do
    let aln = ln p in
    let pats = pattern p in
    let guard = if iskw p "if" then (adv p; Some (with_lam p true (fun () -> expr p))) else None in
    op p "=>";
    let body = with_lam p false (fun () -> if isop p "{" && not (map_ahead p) then block p else [ stmt ~arm:true p ]) in
    arms := { pats; guard; body; aln } :: !arms;
    if isop p "," || tk p = NL then (while isop p "," || tk p = NL do adv p done)
    else if not (isop p "}") then bad p "a new line or a comma"
  done;
  adv p; e l (EMatch (x, List.rev !arms))
and pattern p =
  let a = pat1 p in
  if isop p "|" then begin
    let r = ref [ a ] in while take p "|" do r := pat1 p :: !r done; PAlt (List.rev !r)
  end else a
and pat1 p =
  let l = ln p in
  match tk p with
  | NAME "_" -> adv p; PWild
  | KW "none" -> adv p; PNone
  | INT _ | BIG _ | FLOAT _ | STR _ | KW ("true" | "false") -> PLit (prim p)
  | OP "-" -> adv p; (match tk p with INT _ | FLOAT _ | BIG _ -> PLit (e l (EUn ("-", prim p))) | _ -> bad p "a number")
  | OP "(" -> adv p; let a = pattern p in
    if isop p "," then begin
      let r = ref [ a ] in while take p "," do if not (isop p ")") then r := pattern p :: !r done;
      op p ")"; PTuple (List.rev !r)
    end else (op p ")"; a)
  | NAME n -> adv p;
    let en, n = if take p "." then Some n, name p else None, n in
    if take p "(" then begin
      let r = ref [] in
      while not (isop p ")") do r := pattern p :: !r; if not (isop p ")") then op p "," done;
      adv p; PVariant (en, n, List.rev !r)
    end else if en <> None then PVariant (en, n, []) else PName n
  | _ -> bad p "a pattern"

(* ---- statements ---- *)
and block p : block =
  op p "{";
  let r = ref [] in
  let seps () = while tk p = NL || isop p ";" do adv p done in
  seps ();
  while not (isop p "}") do
    r := stmt p :: !r;
    if tk p = NL || isop p ";" then seps () else if not (isop p "}") then bad p "the end of the statement"
  done;
  adv p; List.rev !r
(* expression, or several with commas: a tuple *)
and exprs ?(arm = false) p =
  let l = ln p in
  let a = expr p in
  if isop p "," && not arm then begin
    let r = ref [ a ] in while take p "," do r := expr p :: !r done; e l (ETuple (List.rev !r))
  end else a
and stmt ?(arm = false) p : stmt =
  let sl = ln p in
  let mk s = { s; sl } in
  match tk p with
  | KW "let" -> adv p;
    let t = targets p in
    let a = match t with TgName _ when take p ":" -> Some (ty p) | _ -> None in
    op p "="; mk (SLet (t, a, exprs ~arm p))
  | KW "return" -> adv p;
    (match tk p with
     | NL | EOF | OP ("}" | ";" | ",") -> mk (SReturn None)
     | _ -> mk (SReturn (Some (exprs ~arm p))))
  | KW "break" -> adv p; mk SBreak
  | KW "continue" -> adv p; mk SContinue
  | KW "while" -> adv p; let c = expr p in mk (SWhile (c, block p))
  | KW "for" -> adv p; let t = targets p in kw p "in"; let x = expr p in mk (SFor (t, x, block p))
  | KW "try" -> adv p; let a = block p in
    kw p "catch"; let n = if isop p "{" then "_" else name p in mk (STry (a, n, block p))
  | KW "fn" -> mk (SFn (fndecl p))
  | OP "{" when not arm && not (map_ahead p) && at p 1 <> OP "}" && not (set_ahead p) ->
    let b = block p in mk (SExpr (e sl (EIf (e sl (EBool true), b, None))))
  | NAME "assert" when (match at p 1 with
      | OP ("=" | "." | "," | ")" | "+=" | "-=" | "*=" | "/=" | "==") | NL | EOF -> false | _ -> true) ->
    adv p; let c = expr p in
    let m = if not arm && take p "," then Some (expr p) else None in mk (SAssert (c, m))
  | _ ->
    let a = exprs ~arm p in
    (match tk p with
     | OP "=" -> adv p; mk (SAssign (a, exprs ~arm p))
     | OP ("+=" | "-=" | "*=" | "/=" | "//=" | "%=" | "**=" | "&=" | "|=" | "^=" | "<<=" | ">>=" | "??=" as o) ->
       adv p; mk (SAug (String.sub o 0 (String.length o - 1), a, expr p))
     | _ -> (match a.d with
         | ETuple _ when p.t.(p.i - 1) |> fst <> OP ")" -> refuse sl "a tuple alone is no statement" | _ -> ());
       mk (SExpr a))
and params p =
  op p "(";
  let r = ref [] and self = ref false in
  while not (isop p ")") do
    let n = name p in
    if n = "self" && !r = [] && not (isop p ":") then self := true
    else begin
      op p ":"; let t = ty p in
      let d = if take p "=" then Some (expr p) else None in
      r := { pn = n; pt = t; pd = d } :: !r
    end;
    if not (isop p ")") then op p ","
  done;
  adv p; !self, List.rev !r
and fndecl p =
  let fln = ln p in
  kw p "fn";
  let fname = name p in
  let self, params = params p in
  let ret = if take p "->" then Some (ty p) else None in
  { fname; self; params; ret; fbody = block p; fln }

(* ---- top level ---- *)
let body p field =
  op p "{"; nls p;
  let fs = ref [] and ms = ref [] in
  while not (isop p "}") do
    if iskw p "fn" then ms := fndecl p :: !ms else fs := field () :: !fs;
    if isop p "," || isop p ";" || tk p = NL then (while isop p "," || isop p ";" || tk p = NL do adv p done)
    else if not (isop p "}") then bad p "a new line or a comma"
  done;
  adv p; List.rev !fs, List.rev !ms
let file src : top list =
  let p = { t = tokenize src; i = 0; nolam = false } in
  let r = ref [] in
  let seps () = while tk p = NL || isop p ";" do adv p done in
  seps ();
  while tk p <> EOF do
    let l = ln p in
    let d = if iskw p "let" && (match at p 2 with OP ("=" | ":") -> false | _ -> true) then begin
        (* let a, b = pair: the pair under a name of its own, then its parts *)
        adv p; let t = targets p in op p "="; let x = exprs p in
        let n = Printf.sprintf "$let%d" p.i in
        r := DLet (n, None, x, l) :: !r;
        let rec go t from = match t with
          | TgName m -> r := DLet (m, None, from, l) :: !r
          | TgTuple ts -> List.iteri (fun i t -> go t (e l (EIndex (from, e l (EInt (Int64.of_int i)))))) ts in
        go t (e l (EName n));
        let d = List.hd !r in r := List.tl !r; d
      end else match tk p, at p 1 with
      | KW "fn", _ -> DFn (fndecl p)
      | KW "struct", _ -> adv p; let n = name p in
        let fs, ms = body p (fun () -> let n = name p in op p ":"; let t = ty p in
          { pn = n; pt = t; pd = if take p "=" then Some (expr p) else None }) in
        DStruct (n, fs, ms, l)
      | KW "enum", _ -> adv p; let n = name p in
        let vs, ms = body p (fun () -> let n = name p in
          n, if take p "(" then begin
            let r = ref [] in
            while not (isop p ")") do
              (match tk p, at p 1 with
               | NAME f, OP ":" -> adv p; adv p; let t = ty p in
                 r := { pn = f; pt = t; pd = if take p "=" then Some (expr p) else None } :: !r
               | _ -> let t = ty p in r := { pn = Printf.sprintf "$%d" (List.length !r); pt = t; pd = None } :: !r);
              if not (isop p ")") then op p "," done;
            adv p; List.rev !r end else []) in
        DEnum (n, vs, ms, l)
      | KW "let", _ -> adv p; let n = name p in
        let t = if take p ":" then Some (ty p) else None in
        op p "="; DLet (n, t, exprs p, l)
      | NAME "type", NAME _ -> adv p; let n = name p in op p "="; DType (n, ty p, l)
      | NAME "test", STR s -> adv p; adv p; DTest (s, block p, l)
      | NAME ("table" | "route" | "every" | "migrate" | "drop" as w), _ -> unsupported l "%s" w
      | _ -> bad p "a declaration" in
    r := d :: !r;
    if tk p <> EOF && tk p <> NL && not (isop p ";") then bad p "the end of the line";
    seps ()
  done;
  List.rev !r
