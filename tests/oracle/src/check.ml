(* Core tree, its evaluator, and the type checker that makes it. *)
open Ast
open Value
open Lib

type x =
  | Const of value | Local of int | Global of int
  | Nonnull of x
  | Op of (value array -> value) * x array
  | And of x * x | Or of x * x | Coal of x * x | IfX of x * x * x
  | Chain of x * ((value -> value -> bool) * x) list
  | Lam of int array * x
  | CallP of callee * int * (int * x) array * (int * (unit -> value)) list
  | CallV of x * x array
  | Block of s array * x
  | MatchX of x * ((value ref array -> value -> bool) * x option * x) list
  | Comp of comp * (x * x) * value ref array clause_ list
and callee = Static of (value array -> value) | Dyn of x
and comp = CList | CSet | CMap
and 'f clause_ = KFor of ('f -> unit -> value option) * ('f -> value -> unit) | KIf of x
and lv = LLocal of int | LGlobal of int | LStore of x array * (value array -> value -> unit) | LTup of (lv * (value -> value)) list
and s =
  | SX of x
  | SBind of (value ref array -> value -> unit) * x
  | SSet of lv * x
  | SAugm of lv * (value array -> value) * (value -> value -> value) * x
  | SAugCoal of lv * (value array -> value) * x
  | SRet of x | SBrk | SCont
  | SIf of x * s array * s array
  | SMatch of x * ((value ref array -> value -> bool) * x option * s array) list
  | SWh of x * s array
  | SForx of (value ref array -> unit -> value option) * (value ref array -> value -> unit) * s array
  | STryx of s array * int * s array
  | SFnx of int * int array * x

exception Ret of value
exception Brk
exception Cont

type gstate = { mutable gv : value; mutable st : int; mutable init : unit -> value; gname : string }
let globals : gstate array ref = ref [||]
let global i =
  let g = !globals.(i) in
  if g.st = 2 then g.gv
  else if g.st = 1 then fail "%s is used before it has a value" g.gname
  else begin
    g.st <- 1;
    match g.init () with v -> if g.st <> 2 then (g.gv <- v; g.st <- 2); g.gv | exception e -> g.st <- 0; raise e end
let dummy = ref Unit

let rec eval (fr : value ref array) x : value = match x with
  | Const v -> v
  | Local i -> !(fr.(i))
  | Global i -> global i
  | Nonnull x -> (match eval fr x with None_ -> fail "the value is none" | v -> v)
  | Op (f, [| a |]) -> f [| eval fr a |]
  | Op (f, [| a; b |]) -> let a = eval fr a in let b = eval fr b in f [| a; b |]
  | Op (f, a) -> f (evals fr a)
  | And (a, b) -> if tobool (eval fr a) then eval fr b else Bool false
  | Or (a, b) -> if tobool (eval fr a) then Bool true else eval fr b
  | Coal (a, b) -> (match eval fr a with None_ -> eval fr b | v -> v)
  | IfX (c, a, b) -> if tobool (eval fr c) then eval fr a else eval fr b
  | Chain (a, l) ->
    let rec go a = function [] -> true | (f, b) :: t -> let b = eval fr b in f a b && go b t in
    Bool (go (eval fr a) l)
  | Lam (ps, body) ->
    let cap = Array.copy fr in
    Fn (fun args -> invoke cap ps body args)
  | CallP (f, n, given, dfl) ->
    let f = match f with Static f -> f | Dyn x -> (match eval fr x with Fn f -> f | _ -> failwith "callp") in
    let a = Array.make n Unit in
    Array.iter (fun (i, x) -> a.(i) <- eval fr x) given;
    List.iter (fun (i, d) -> a.(i) <- d ()) dfl;
    f a
  | CallV (f, a) -> let f = eval fr f in call f (evals fr a)
  | Block (b, x) -> Array.iter (exec fr) b; eval fr x
  | MatchX (x, arms) ->
    let v = eval fr x in
    let rec go = function
      | [] -> fail "no arm of the match fits"
      | (p, g, b) :: t -> if p fr v && (match g with None -> true | Some g -> tobool (eval fr g)) then eval fr b else go t in
    go arms
  | Comp (k, (a, b), cl) ->
    let l = { a = [||]; off = 0; n = 0 } and m = mnew () in
    let rec go = function
      | [] -> (match k with
          | CList -> push l (eval fr a) | CSet -> mset m (eval fr a) Unit
          | CMap -> let a = eval fr a in mset m a (eval fr b))
      | KIf c :: t -> if tobool (eval fr c) then go t
      | KFor (seq, bind) :: t ->
        let next = seq fr in
        let rec loop () = match next () with None -> () | Some v -> bind fr v; go t; loop () in loop () in
    go cl;
    (match k with CList -> List l | CSet -> Set m | CMap -> Map m)
and invoke cap ps body args =
  let fr = Array.copy cap in
  Array.iteri (fun i s -> fr.(s) <- ref args.(i)) ps;
  try eval fr body with Ret v -> v
and evals fr a =
  let n = Array.length a in
  if n = 0 then [||] else begin
    let r = Array.make n Unit in for i = 0 to n - 1 do r.(i) <- eval fr a.(i) done; r end
and store fr lv v = match lv with
  | LLocal i -> fr.(i) := v
  | LGlobal i -> let g = !globals.(i) in g.gv <- v; g.st <- 2
  | LStore (p, f) -> f (evals fr p) v
  | LTup l -> let a = match v with Tuple a -> a | List l -> larr l | _ -> failwith "tuple" in
    if Array.length a <> List.length l then fail "expected %d values, got %d" (List.length l) (Array.length a);
    List.iteri (fun i (lv, c) -> store fr lv (c a.(i))) l
and run fr b = for i = 0 to Array.length b - 1 do exec fr (Array.unsafe_get b i) done
and exec fr s = match s with
  | SX x -> ignore (eval fr x)
  | SBind (b, x) -> b fr (eval fr x)
  | SSet (lv, x) -> let v = eval fr x in store fr lv v
  | SAugm (lv, get, f, x) -> aug fr lv get (fun old -> f old (eval fr x))
  | SAugCoal (lv, get, x) -> aug fr lv get (function None_ -> eval fr x | v -> v)
  | SRet x -> raise_notrace (Ret (eval fr x))
  | SBrk -> raise_notrace Brk
  | SCont -> raise_notrace Cont
  | SIf (c, a, b) -> run fr (if tobool (eval fr c) then a else b)
  | SMatch (x, arms) ->
    let v = eval fr x in
    let rec go = function
      | [] -> ()
      | (p, g, b) :: t -> if p fr v && (match g with None -> true | Some g -> tobool (eval fr g)) then run fr b else go t in
    go arms
  | SWh (c, b) -> (try while tobool (eval fr c) do (try run fr b with Cont -> ()) done with Brk -> ())
  (* UNCLEAR 43: names inside a loop are new in every turn, which closures see *)
  | SForx (seq, bind, b) ->
    let next = seq fr in
    let rec go () = match next () with None -> () | Some v -> bind fr v; (try run fr b with Cont -> ()); go () in
    (try go () with Brk -> ())
  | STryx (a, i, b) ->
    (match run fr a with
     | () -> ()
     | exception Fail m -> fr.(i) <- ref (Str m); run fr b
     | exception Stack_overflow -> fr.(i) <- ref (Str "stack overflow"); run fr b)
  | SFnx (i, ps, body) ->
    let r = ref Unit in
    fr.(i) <- r;
    let cap = Array.copy fr in
    r := Fn (fun args -> invoke cap ps body args)
and aug fr lv get f = match lv with
  | LLocal i -> let v = f !(fr.(i)) in fr.(i) := v
  | LGlobal i -> let v = f (global i) in store fr lv v
  | LStore (p, st) -> let p = evals fr p in st p (f (get p))
  | LTup _ -> failwith "aug"

(* ================= the checker ================= *)
type fsig = { ps : (string * ty * (unit -> value) option) array; rt : ty; mutable go : value array -> value }
(* UNCLEAR 52: `let xs = []` without a type takes it from its first use. When that use is met, the check of the
   whole program starts again with the type noted here. *)
type wkey = int * string
exception Retype of wkey * ty
let found_types : (wkey, ty) Hashtbl.t = Hashtbl.create 8
type var = { vt : ty; slot : int; sg : fsig option; loose : wkey option }        (* slot < 0: global number -1 - slot *)
type ret = { known : ty option; mutable got : ty list }
type env = {
  mutable vars : (string * var) list; mutable facts : (int * string list) list;
  ret : ret; loop : bool; slots : int ref; mutable here : string list }
type tdecl = S of sinfo | E of einfo | A of texpr * int

let types : (string, tdecl) Hashtbl.t = Hashtbl.create 16
let funcs : (string, fsig) Hashtbl.t = Hashtbl.create 16
let methods : (string * string, fsig) Hashtbl.t = Hashtbl.create 16
let variants : (string, einfo * int) Hashtbl.t = Hashtbl.create 16
let statics : (string * string, unit) Hashtbl.t = Hashtbl.create 8  (* written in a type without self, called T.f(...) *)
let variant_defaults : (string * string, (unit -> value) option array) Hashtbl.t = Hashtbl.create 8
let gloose : (string, wkey) Hashtbl.t = Hashtbl.create 8
let gvars : (string, int * ty Lazy.t) Hashtbl.t = Hashtbl.create 16
let keys_seen : (int * ty) list ref = ref []

let mkopt = function TOpt t -> TOpt t | TNone -> TNone | t -> TOpt t   (* UNCLEAR 16: T?? is T? *)
let rec hashable = function
  | TInt | TFloat | TBool | TStr | TNever | TUnk -> true
  | TEnum e -> Array.for_all (fun (_, a) -> a = [||]) e.variants
  | TTuple l -> List.for_all hashable l | TRuled (t, _) -> hashable t | _ -> false
let need_key ln t = if not (hashable t) then refuse ln "%s cannot be a key or an element of a set" (tname t)
let web = [ "Request"; "Response"; "Upload"; "Events" ]
let rec resolve ?(depth = 0) ln t : ty =
  if depth > 50 then refuse ln "a type that contains itself";
  let r = resolve ~depth ln in
  let key k = let k = r k in keys_seen := (ln, k) :: !keys_seen; k in
  match t with
  | TyName n -> (match Hashtbl.find_opt types n with
      | Some (S s) -> TStruct s | Some (E e) -> TEnum e
      | Some (A (t, _)) -> resolve ~depth:(depth + 1) ln t
      | None -> match n with
        | "int" -> TInt | "big" -> TBig | "float" -> TFloat | "bool" -> TBool | "str" -> TStr | "Html" -> THtml
        | _ when List.mem n web -> unsupported ln "%s" n
        | _ -> refuse ln "unknown type %s" n)
  | TyList t -> TList (r t) | TySet t -> TSet (key t) | TyMap (k, v) -> let k = key k in TMap (k, r v)
  | TyTuple l -> TTuple (List.map r l) | TyOpt t -> mkopt (r t)
  | TyFn (a, b) -> TFn (List.map (fun t -> strip (r t)) a, match b with None -> TUnit | Some t -> strip (r t))
  | TyRule (t, u) -> TRuled (r t, u)

(* may a value of type a stand where b is wanted without changing it? [] fits every list *)
let rec fits a b = same a b || match a, b with
  | (TNever | TUnk), _ -> true
  | TNone, TOpt _ -> true
  | TList a, TList b | TSet a, TSet b -> fits a b
  | TMap (a, b), TMap (c, d) -> fits a c && fits b d
  | TTuple a, TTuple b -> List.length a = List.length b && List.for_all2 fits a b
  | TOpt a, TOpt b -> fits a b
  | _ -> false
let id v = v
let rec conv a b : (value -> value) option =
  if fits a b then Some id else match a, b with
    | TInt, TFloat -> Some (fun v -> Float (Int64.to_float (toi v)))
    | TInt, TBig -> Some (fun v -> Big (Big.of_int64 (toi v)))
    | TOpt _, _ -> None
    | _, TOpt b -> conv a b
    | _ -> None
let coerce ln x a b = match conv a b with
  | Some f -> if f == id then x else (match x with Const v -> Const (f v) | _ -> Op ((fun a -> f a.(0)), [| x |]))
  | None -> refuse ln "expected %s, found %s" (tname b) (tname a)
let rec join a b =
  if conv a b <> None then Some b else if conv b a <> None then Some a
  else match a, b with
    | TNone, t | t, TNone -> Some (mkopt t)
    | TOpt a, b | b, TOpt a -> Option.map mkopt (join a b)
    | TTuple a, TTuple b when List.length a = List.length b ->
      let l = List.map2 join a b in if List.mem None l then None else Some (TTuple (List.map Option.get l))
    | TList a, TList b -> Option.map (fun t -> TList t) (join a b)
    | _ -> None
let joinx ln a b = match join a b with Some t -> t | None -> refuse ln "%s and %s do not go together" (tname a) (tname b)
let rec has p t = p t || match t with
  | TFn (a, _) -> List.exists (has p) a
  | TList t | TSet t | TOpt t -> has p t | TMap (a, b) -> has p a || has p b
  | TTuple l -> List.exists (has p) l | _ -> false
let unclear t = has (function TUnk | TNone -> true | _ -> false) t
let settled ln t =
  if t = TUnit then refuse ln "this gives no value";
  if t = TNever then refuse ln "this never gives a value";
  if unclear t then refuse ln "the type is unclear here, write it down"; t
let printable ln t = if has (function TUnit -> true | _ -> false) t then refuse ln "%s cannot be printed" (tname t)
let rec orderable = function
  | TInt | TBig | TFloat | TBool | TStr | TUnk | TNever -> true
  | TList t -> orderable t | TTuple l -> List.for_all orderable l | _ -> false
let need_order ln t = if not (orderable t) then refuse ln "%s has no order" (tname t)
let need_eq ln t = if has (function TFn _ | TUnit -> true | _ -> false) t then refuse ln "%s cannot be compared" (tname t)
let elem ln = function
  | TList t | TSet t | TMap (t, _) -> t | TStr -> TStr
  | t -> refuse ln "%s cannot be gone over" (tname t)
let unopt = function TOpt t -> t | t -> t

let op1 f x = Op ((fun a -> f a.(0)), [| x |])
let op2 f x y = Op ((fun a -> f a.(0) a.(1)), [| x; y |])
let inter a b = List.filter (fun p -> List.mem p b) a
let union a b = List.filter (fun p -> not (List.mem p b)) a @ b
(* UNCLEAR 30: a check holds until the name or a field of that name is assigned; calls do not end it, reading then fails
   if the value is none after all; a T given to a T? counts as a check *)
let kill_var env s = env.facts <- List.filter (fun (v, _) -> v <> s) env.facts
let kill_field env f = env.facts <- List.filter (fun (_, l) -> not (List.mem f l)) env.facts

let find_var env n = match List.assoc_opt n env.vars with
  | Some v -> Some v
  | None -> match Hashtbl.find_opt gvars n with
    | Some (i, t) -> Some { vt = Lazy.force t; slot = -1 - i; sg = None; loose = Hashtbl.find_opt gloose n } | None -> None
let fresh env = let s = !(env.slots) in incr env.slots; s
let declare ?loose ln env n t =
  if n = "_" then fresh env else begin
    (* UNCLEAR 17: a name may be declared again, in an inner block and in the same one *)
    let s = fresh env in
    env.here <- n :: env.here;
    env.vars <- (n, { vt = t; slot = s; sg = None; loose }) :: env.vars; s end
let child ?(loop = None) env = { env with here = []; loop = (match loop with Some l -> l | None -> env.loop) }
let read v = if v.slot < 0 then Global (-1 - v.slot) else Local v.slot
let is_free env n = List.assoc_opt n env.vars = None && not (Hashtbl.mem gvars n) && not (Hashtbl.mem funcs n)
  && not (Hashtbl.mem types n) && not (Hashtbl.mem variants n)
let field s f = let r = ref None in Array.iteri (fun i g -> if g.fn = f then r := Some (i, g)) s.fields; !r

(* names and fields that a block may assign *)
let assigned (b : block) =
  let ns = ref [] and fs = ref [] in
  let rec tgt e = match e.d with
    | EName n -> ns := n :: !ns | EField (_, f) -> fs := f :: !fs | ETuple l -> List.iter tgt l | _ -> () in
  let rec blk b = List.iter st b
  and st s = match s.s with
    | SExpr e | SLet (_, _, e) | SReturn (Some e) -> ex e
    | SAssign (t, e) | SAug (_, t, e) -> tgt t; ex t; ex e
    | SWhile (c, b) -> ex c; blk b | SFor (_, e, b) -> ex e; blk b
    | STry (a, _, b) -> blk a; blk b | SFn f -> blk f.fbody
    | SAssert (e, m) -> ex e; Option.iter ex m
    | SReturn None | SBreak | SContinue -> ()
  and ex e = match e.d with
    | EIf (c, a, b) -> ex c; blk a; Option.iter blk b
    | EMatch (x, arms) -> ex x; List.iter (fun a -> Option.iter ex a.guard; blk a.body) arms
    | ELam (_, LBlock b) -> blk b | ELam (_, LExpr e) -> ex e
    | ECall (f, a) -> ex f; List.iter (fun (_, x) -> ex x) a
    | EList l | ETuple l | ESet l -> List.iter ex l
    | EMap l -> List.iter (fun (a, b) -> ex a; ex b) l
    | EUn (_, a) | ENot a | EField (a, _) | EUnwrap a -> ex a
    | EBin (_, a, b) | EAnd (a, b) | EOr (a, b) | ECoal (a, b) | EIndex (a, b) -> ex a; ex b
    | ECmp (a, l) -> ex a; List.iter (fun (_, b) -> ex b) l
    | EListC (a, _) | ESetC (a, _) -> ex a | EMapC (a, b, _) -> ex a; ex b
    | _ -> () in
  blk b; !ns, !fs
let forget env b =
  let ns, fs = assigned b in
  List.iter (fun n -> match find_var env n with Some v -> kill_var env v.slot | None -> ()) ns;
  List.iter (kill_field env) fs

let num_join ln op a b = match a, b with
  | (TInt | TBig | TFloat), (TInt | TBig | TFloat) -> joinx ln a b
  | _ -> refuse ln "%s does not work on %s and %s" op (tname a) (tname b)
let conv_x a b = Option.get (conv a b)
(* UNCLEAR 37: big with float is refused; int ** int stays int even where a big is wanted *)
let binf ln op a b : (value -> value -> value) * ty =
  let no () = refuse ln "%s does not work on %s and %s" op (tname a) (tname b) in
  match op, a, b with
  | _, TNever, _ | _, _, TNever -> no ()
  | "+", TStr, TStr -> (fun a b -> Str (tos a ^ tos b)), TStr
  | "+", THtml, THtml -> (fun a b -> Html (tos a ^ tos b)), THtml
  | "+", TList _, TList _ -> let t = joinx ln a b in
    if not (fits a t && fits b t) then no (); (fun a b -> concat (tol a) (tol b)), t
  | "*", TStr, TInt -> (fun a b -> rep_str (tos a) (toint b)), TStr
  | "*", TInt, TStr -> (fun a b -> rep_str (tos b) (toint a)), TStr
  | "*", TList _, TInt -> (fun a b -> rep_list (tol a) (toint b)), a
  | "*", TInt, TList _ -> (fun a b -> rep_list (tol b) (toint a)), b
  | ("|" | "&" | "-" | "^"), TSet _, TSet _ -> let t = joinx ln a b in
    (fun a b -> Set (set_op op (tom a) (tom b))), t
  | ("|" | "&" | "^"), TBool, TBool -> arith op, TBool
  | ("|" | "&" | "^" | "<<" | ">>"), (TInt | TBig), (TInt | TBig) | ("+" | "-" | "*" | "/" | "//" | "%" | "**"), (TInt | TBig | TFloat), (TInt | TBig | TFloat) ->
    let t = num_join ln op a b in
    let ca = conv_x a t and cb = conv_x b t in
    let f = arith op in
    (if ca == id && cb == id then f else fun x y -> f (ca x) (cb y)), if op = "/" then TFloat else t
  | _ -> no ()
let rec cmpf ln op a b : value -> value -> bool =
  let pair () = match a, b with
    | (TInt | TBig | TFloat), (TInt | TBig | TFloat) -> num_join ln op a b
    | _ -> match join a b with Some t when conv a t <> None && conv b t <> None -> t
                             | _ -> refuse ln "%s and %s cannot be compared" (tname a) (tname b) in
  let with_ f = let t = pair () in let ca = conv_x a t and cb = conv_x b t in
    if ca == id && cb == id then f else fun x y -> f (ca x) (cb y) in
  match op with
  | "==" | "!=" ->
    (match a, b with
     | TNone, (TOpt _ | TNone) | TOpt _, TNone -> () 
     | TNone, _ | _, TNone -> refuse ln "a value that cannot be none is compared with none" | _ -> ());
    need_eq ln a; need_eq ln b; if op = "==" then with_ eq else with_ (fun x y -> not (eq x y))
  | "<" | "<=" | ">" | ">=" ->
    need_order ln a; need_order ln b;
    with_ (match op with "<" -> lt | "<=" -> le | ">" -> (fun x y -> lt y x) | _ -> (fun x y -> le y x))
  | _ ->
    let neg = op = "not in" in
    let into t = match conv a t with Some c -> c | None -> refuse ln "a %s is never in a %s" (tname a) (tname b) in
    let f = match b with
      | TStr -> if a <> TStr then refuse ln "only a str is in a str"; (fun x y -> find_from (tos y) (tos x) 0 >= 0)
      | TList t -> need_eq ln t; let c = if t = TUnk then id else into t in (fun x y -> let x = c x in let l = tol y in
          let rec go i = i < l.n && (eq (lget l i) x || go (i + 1)) in go 0)
      | TMap (t, _) | TSet t -> let c = if t = TUnk then id else into t in (fun x y -> mfind (tom y) (c x) <> None)
      | TTuple ts -> let cs = List.map (fun t -> cmpf ln "==" a t) ts in
        (fun x y -> match y with Tuple l -> List.exists2 (fun c v -> c x v) cs (Array.to_list l) | _ -> false)
      | _ -> refuse ln "in does not work on %s" (tname b) in
    if neg then fun x y -> not (f x y) else f

(* does a list of patterns cover every value? *)
type sp = W | C of string * sp list | L
let rec expand t p : sp list = match t, p with
  | _, PAlt l -> List.concat_map (expand t) l
  | _, PWild -> [ W ]
  | TOpt _, PNone -> [ C ("none", []) ]
  | TOpt u, PName n -> (match expand u p with [ W ] -> [ W ] | l -> List.map (fun q -> C ("some", [ q ])) l)
  | TOpt u, _ -> List.map (fun q -> C ("some", [ q ])) (expand u p)
  | TEnum e, PName n -> if Array.exists (fun (m, _) -> m = n) e.variants then [ C (n, []) ] else [ W ]
  | TEnum e, PVariant (_, n, ps) ->
    let ts = match List.assoc_opt n (Array.to_list e.variants) with Some a -> List.map (fun (_, t) -> strip t) (Array.to_list a) | None -> [] in
    List.map (fun l -> C (n, l)) (product (List.map2 expand ts ps))
  | TTuple ts, PTuple ps -> List.map (fun l -> C ("tuple", l)) (product (List.map2 expand ts ps))
  | TBool, PLit { d = EBool b } -> [ C (string_of_bool b, []) ]
  | _, PName _ -> [ W ]
  | _ -> [ L ]
and product = function [] -> [ [] ] | l :: r -> let r = product r in List.concat_map (fun x -> List.map (fun t -> x :: t) r) l
let rec covers rows ts = match ts with
  | [] -> rows <> []
  | t :: ts ->
    if List.for_all (fun r -> List.hd r = W) rows then covers (List.map List.tl rows) ts
    else
      let cs = match t with
        | TEnum e -> Some (List.map (fun (n, a) -> n, List.map (fun (_, t) -> strip t) (Array.to_list a)) (Array.to_list e.variants))
        | TBool -> Some [ "true", []; "false", [] ] | TOpt t -> Some [ "none", []; "some", [ t ] ]
        | TTuple l -> Some [ "tuple", l ] | _ -> None in
      match cs with
      | None -> covers (List.filter_map (fun r -> if List.hd r = W then Some (List.tl r) else None) rows) ts
      | Some cs -> List.for_all (fun (n, args) ->
          covers (List.filter_map (fun r -> match r with
              | W :: r -> Some (List.map (fun _ -> W) args @ r)
              | C (m, a) :: r when m = n -> Some (a @ r) | _ -> None) rows) (args @ ts)) cs

let sample = function TInt -> Some (Int 0L) | TBig -> Some (Big Big.zero) | TFloat -> Some (Float 0.) | TStr -> Some (Str "")
                    | THtml -> Some (Html "") | TBool -> Some (Bool true) | _ -> None
let web_fns = [ "serve"; "call"; "fetch"; "fake_fetch"; "send"; "sleep"; "redirect"; "Response"; "Request" ]
let out = Buffer.create 65536
let flush_out () = print_string (Buffer.contents out); Buffer.clear out; flush stdout
let program_args : string list ref = ref []
let sysfail f = try f () with Sys_error m -> fail "%s" m | Unix.Unix_error (e, _, p) -> fail "%s: %s" p (Unix.error_message e)
let chomp s = let n = String.length s in if n > 0 && s.[n-1] = '\r' then String.sub s 0 (n - 1) else s

let rec path env e = match e.d with
  | EName n -> Option.map (fun v -> v.slot, []) (find_var env n)
  | EField (o, f) -> Option.map (fun (s, l) -> s, l @ [ f ]) (path env o)
  | _ -> None

let rec refine env (e : expr) (cur : ty) (t : ty) =
  if not (same cur t) then match e.d with
    | EName n -> (match find_var env n with
        | Some { loose = Some k } when conv cur t <> None || has (function TUnk | TNone -> true | _ -> false) cur -> raise (Retype (k, t)) | _ -> ())
    | EIndex (o, _) | ECall ({ d = EField (o, ("setdefault" | "get")) }, _) -> up env o t
    | _ -> ()
and up env o t = match base_type env o with
  | Some (TMap (k, v) as c) -> refine env o c (TMap (k, t)) | Some (TList _ as c) -> refine env o c (TList t) | _ -> ()
and base_type env e = match e.d with
  | EName n -> Option.map (fun v -> v.vt) (find_var env n)
  | EIndex (o, _) | ECall ({ d = EField (o, ("setdefault" | "get")) }, _) ->
    (match base_type env o with Some (TMap (_, v)) -> Some v | Some (TList v) -> Some v | _ -> None)
  | _ -> None
(* the more exact of what is known and what a use shows *)
let better a b = match join a b with Some t -> t | None -> a

let rec expr env (hint : ty option) (e : expr) : x * ty =
  let ln = e.ln in
  match e.d with
  | EInt i -> Const (Int i), TInt | EBig s -> Const (Big (Big.of_digits s)), TBig
  | EFloat f -> Const (Float f), TFloat | EStr s -> Const (Str s), TStr | EBool b -> Const (Bool b), TBool
  | ENone -> Const None_, TNone
  | EName _ | EField _ ->
    let x, t = place_expr env hint e in
    (match t with
     | TOpt u when (match path env e with Some p -> List.mem p env.facts | None -> false) -> Nonnull x, u
     | _ -> x, t)
  | EF (html, ps) -> fstring env ln html ps
  | EList l -> let h = match hint with Some t -> (match unopt t with TList t -> Some t | _ -> None) | None -> None in
    let xs, t = same_all env ln h l in
    Op (mklist, xs), TList t
  | ESet l -> let h = match hint with Some t -> (match unopt t with TSet t -> Some t | _ -> None) | None -> None in
    let xs, t = same_all env ln h l in
    need_key ln t; Op ((fun a -> let m = mnew () in Array.iter (fun k -> mset m k Unit) a; Set m), xs), TSet t
  | EMap [] when (match hint with Some t -> (match unopt t with TSet _ -> true | _ -> false) | None -> false) ->
    Op ((fun _ -> Set (mnew ())), [||]), unopt (Option.get hint)
  | EMap l ->
    let hk, hv = match hint with Some t -> (match unopt t with TMap (k, v) -> Some k, Some v | _ -> None, None) | None -> None, None in
    let ks, k = same_all env ln hk (List.map fst l) in
    let vs, v = same_all env ln hv (List.map snd l) in
    if l <> [] then need_key ln k;
    let n = Array.length ks in
    Op ((fun a -> let m = mnew () in for i = 0 to n - 1 do mset m a.(2*i) a.(2*i+1) done; Map m),
        Array.init (2 * n) (fun i -> if i land 1 = 0 then ks.(i / 2) else vs.(i / 2))), TMap (k, v)
  | ETuple l ->
    let hs = match hint with Some t -> (match unopt t with TTuple ts when List.length ts = List.length l -> List.map Option.some ts | _ -> List.map (fun _ -> None) l)
                           | None -> List.map (fun _ -> None) l in
    let r = List.map2 (fun h x -> match h with Some t -> check env x t, t
                                             | None -> let v, t = expr env None x in if t = TUnit then ignore (settled ln t); v, t) hs l in
    Op ((fun a -> Tuple a), Array.of_list (List.map fst r)), TTuple (List.map snd r)
  | EListC (a, cl) -> let h = match hint with Some t -> (match unopt t with TList t -> Some t | _ -> None) | None -> None in
    comp env ln cl (fun env -> let x, t = hinted env h a in CList, (x, x), TList t)
  | ESetC (a, cl) -> let h = match hint with Some t -> (match unopt t with TSet t -> Some t | _ -> None) | None -> None in
    comp env ln cl (fun env -> let x, t = hinted env h a in need_key ln t; CSet, (x, x), TSet t)
  | EMapC (a, b, cl) ->
    let hk, hv = match hint with Some t -> (match unopt t with TMap (k, v) -> Some k, Some v | _ -> None, None) | None -> None, None in
    comp env ln cl (fun env -> let x, t = hinted env hk a in let y, u = hinted env hv b in need_key ln t; CMap, (x, y), TMap (t, u))
  | EUn ("-", { d = EBig "9223372036854775808" }) -> Const (Int Int64.min_int), TInt (* UNCLEAR 18 *)
  | EUn (o, a) ->
    let x, t = expr env None a in
    (match o, t with
     | "-", TInt -> op1 (fun v -> Int (sub64 0L (toi v))) x, t | "-", TBig -> op1 (fun v -> Big (Big.neg (tob v))) x, t
     | "-", TFloat -> op1 (fun v -> Float (-. (tof v))) x, t
     | "+", (TInt | TBig | TFloat) -> x, t
     | "~", TInt -> op1 (fun v -> Int (Int64.lognot (toi v))) x, t
     | "~", TBig -> op1 (fun v -> Big (Big.sub (Big.neg (tob v)) Big.one)) x, t
     | _ -> refuse ln "%s does not work on %s" o (tname t))
  | EBin ("**", a, ({ d = EUn ("-", { d = EInt k }) } as b)) when k <> 0L && (match snd (expr env None a) with TInt -> true | _ -> false) ->
    (* UNCLEAR 10: a written negative exponent gives a float *)
    let x = check env a TFloat in op2 (arith "**") x (check env b TFloat), TFloat
  | EBin (o, a, b) ->
    let x, ta = expr env None a in let y, tb = expr env None b in
    let f, t = binf ln o ta tb in op2 f x y, t
  | ECmp (a, l) ->
    let isnone e = e.d = ENone in
    (* next to none, the value is read as it was declared *)
    let sub e other = if isnone other then wide env e else expr env None e in
    let x, ta = sub a (snd (List.hd l)) in
    let rec go ta prev = function
      | [] -> [] | (o, b) :: r ->
        let y, tb = sub b prev in
        (match ta, tb with TNone, u when o <> "==" && o <> "!=" && u <> TNone -> refine env a ta (mkopt u)
                         | u, TNone when o <> "==" && o <> "!=" && u <> TNone -> refine env b tb (mkopt u) | _ -> ());
        let f = cmpf ln o ta tb in (f, y) :: go tb b r in
    Chain (x, go ta a l), TBool
  | EAnd _ | EOr _ | ENot _ -> let x, _, _ = cond env e in x, TBool
  | ECoal (a, b) ->
    let x, t = wide env a in
    (match t with
     | TOpt u -> let y, tb = expr env (Some (match hint with Some (TOpt _) -> TOpt u | _ -> u)) b in
       let j = joinx ln u tb in Coal (coerce_opt ln x u j, coerce ln y tb j), j
     | TNone -> let y, tb = expr env hint b in Coal (x, y), tb
     | _ -> refuse ln "?? needs an optional value on its left")
  | EUnwrap a -> let x, t = wide env a in
    (match t with TOpt u -> Nonnull x, u | _ -> refuse ln "! needs an optional value")
  | EIndex (a, i) -> let ps, get, _, t = index env ln a i in Op (get, ps), t
  | ESlice (a, lo, hi, st) ->
    let x, t = expr env None a in
    (match t with TList _ | TStr -> () | _ -> refuse ln "%s has no slices" (tname t));
    let neg = function Some { d = EUn ("-", { d = EInt _ }) } -> true | _ -> false in
    let lit = neg lo, neg hi in
    let o = Option.map (fun e -> check env e TInt) in
    let lo = o lo in let hi = o hi in let st = o st in
    let l = List.filter_map id [ Some x; lo; hi; st ] in
    let a = lo <> None and b = hi <> None and c = st <> None in
    Op ((fun v -> let i = ref 0 in let next h = if h then (incr i; Some v.(!i)) else None in
          let lo = next a in let hi = next b in let st = next c in slice lit v.(0) lo hi st), Array.of_list l), t
  | ECall (f, args) -> callx env hint ln f args
  | ELam (ps, body) -> lambda env hint ln ps body
  | EIf ({ d = EBool true }, a, None) -> vblock (child env) hint ln a
  | EIf (c, a, b) ->
    let c, yes, no = cond env c in
    let b = match b with Some b -> b | None -> refuse ln "an if that gives a value needs an else" in
    let start = env.facts in
    let go hint = 
      env.facts <- start;
      let r = List.map (fun (f, b) -> let e = child env in e.facts <- union f start; let x, t = vblock e hint ln b in x, t, e.facts) [ yes, a; no, b ] in
      env.facts <- List.fold_left (fun acc (_, t, f) -> if t = TNever then acc else inter acc f) start r;
      List.map (fun (x, t, _) -> x, t) r in
    (match branches ln hint go with [ a; b ], t -> IfX (c, a, b), t | _ -> assert false)
  | EMatch (s, arms) ->
    let x, t = expr env None s in
    let start = env.facts in
    let ps = ref [] in
    let go hint =
      env.facts <- start;
      let r = List.map2 (fun (p, g, e) a -> let e = { e with here = [] } in let x, t = vblock e hint a.aln a.body in x, t, e.facts) !ps arms in
      env.facts <- List.fold_left (fun acc (_, t, f) -> if t = TNever then acc else inter acc f) start r;
      List.map (fun (x, t, _) -> x, t) r in
    ps := match_arms env ln t arms true;
    let l, t = branches ln hint go in
    MatchX (x, List.map2 (fun (p, g, _) b -> p, g, b) !ps l), t
and coerce_opt ln x u j = match conv u j with
  | Some f when f == id -> x | Some f -> op1 (function None_ -> None_ | v -> f v) x
  | None -> refuse ln "%s and %s do not go together" (tname u) (tname j)
(* branches of if/match, elements of a list: one type for all *)
(* UNCLEAR 33: [1, 2.5] is [float]; a ready tuple or list is never converted as a whole *)
and branches ln hint go =
  match hint with
  | Some t when not (unclear t) && t <> TUnit ->
    let r = go hint in
    List.map (fun (x, u) -> coerce ln x u t) r, (if List.for_all (fun (_, u) -> u = TNever) r then TNever else t)
  | _ ->
    let r = go None in
    let t = List.fold_left (fun a (_, t) -> joinx ln a t) TNever r in
    if List.for_all (fun (_, u) -> conv u t <> None) r then List.map (fun (x, u) -> coerce ln x u t) r, t
    else List.map (fun (x, u) -> coerce ln x u t) (go (Some t)), t
and same_all env ln hint l = match hint with
  | Some t when not (unclear t) -> Array.of_list (List.map (fun e -> check env e t) l), t
  | _ ->
    let r = List.map (fun e -> expr env None e) l in
    let t = List.fold_left (fun a (_, t) -> if t = TUnit then ignore (settled ln t); joinx ln a t) TUnk r in
    if List.for_all (fun (_, u) -> conv u t <> None) r then Array.of_list (List.map (fun (x, u) -> coerce ln x u t) r), t
    else Array.of_list (List.map (fun e -> check env e t) l), t
and hinted env h e = match h with
  | Some t when not (unclear t) -> check env e t, t
  | _ -> let x, t = expr env None e in if t = TUnit || t = TNever then ignore (settled e.ln t); x, t
and check env e t =
  let x, u = expr env (Some t) e in
  if unclear u && not (unclear t) then refine env e u t;
  coerce e.ln x u t
(* t may carry rules, which matter for parse_json *)
and checkr env e raw = match e.d with
  | ECall ({ d = EName "parse_json" }, [ None, a ]) when is_free env "parse_json" ->
    let x = check env a TStr in jsonable e.ln raw; op1 (fun s -> decode "value" raw (json_read (tos s))) x
  | _ -> check env e (strip raw)
and jsonable ln t =
  let rec go seen t = match t with
    | TInt | TBig | TFloat | TBool | TStr | TNone | TUnk -> ()
    | TRuled (t, _) | TList t | TOpt t -> go seen t | TTuple l -> List.iter (go seen) l | TSet t -> go seen t
    | TMap (k, v) -> (match strip k with TInt | TStr | TUnk -> () | _ -> refuse ln "a map in JSON has str or int keys"); go seen v
    | TStruct s -> if not (List.mem s.sname seen) then Array.iter (fun f -> go (s.sname :: seen) f.fty) s.fields
    | TEnum e -> if not (List.mem e.ename seen) then Array.iter (fun (_, a) -> Array.iter (fun (_, t) -> go (e.ename :: seen) t) a) e.variants
    | t -> refuse ln "%s has no form in JSON" (tname t) in go [] t
(* a name or field as declared, not narrowed *)
and wide env e = match e.d with EName _ | EField _ -> place_expr env None e | _ -> expr env None e
and place_expr env hint e =
  let ln = e.ln in
  match e.d with
  | EName "_" -> refuse ln "_ has no value"
  | EName n -> (match find_var env n with
      | Some v -> read v, v.vt
      | None ->
        let wrap () = match hint with (* a function by its name *)
          | Some h -> (match unopt h with
              | TFn (ps, _) ->
                let names = List.mapi (fun i _ -> Printf.sprintf "$%d" i) ps in
                let m d = { d; ln } in
                let b = m (ECall (e, List.map (fun n -> None, m (EName n)) names)) in
                Some (lambda env hint ln (List.map (fun n -> n, None) names) (LExpr b))
              | _ -> None) | None -> None in
        match Hashtbl.find_opt funcs n with
        | Some f -> Const (Fn (fun a -> f.go a)), TFn (List.map (fun (_, t, _) -> strip t) (Array.to_list f.ps), strip f.rt)
        | None -> match variant env hint ln None n with
          | Some (en, i) when snd en.variants.(i) = [||] -> Const (Enum (en, i, [||])), TEnum en
          | v -> match n with
            | "pi" when v = None -> Const (Float (4. *. atan 1.)), TFloat | "inf" when v = None -> Const (Float infinity), TFloat
            | _ -> if v = None && List.mem n web_fns then unsupported ln "%s" n;
              match wrap () with Some r -> r | None -> refuse ln "unknown name %s" n)
  | EField ({ d = EName n }, v) when find_var env n = None && (match Hashtbl.find_opt types n with Some (E _) -> true | _ -> false) ->
    (match variant env hint ln (Some n) v with
     | Some (en, i) when snd en.variants.(i) = [||] -> Const (Enum (en, i, [||])), TEnum en
     | Some (en, i) when (match hint with Some h -> (match unopt h with TFn _ -> true | _ -> false) | None -> false) ->
       let ps = match unopt (Option.get hint) with TFn (ps, _) -> ps | _ -> [] in
       let names = List.mapi (fun i _ -> Printf.sprintf "$%d" i) ps in
       let m d = { d; ln } in
       lambda env hint ln (List.map (fun n -> n, None) names) (LExpr (m (ECall (e, List.map (fun n -> None, m (EName n)) names))))
     | Some _ -> refuse ln "%s needs its parts" v | None -> refuse ln "%s has no %s" n v)
  | EField (o, f) ->
    let x, t = expr env None o in
    (match t with
     | TStruct s -> (match field s f with
         | Some (i, g) -> op1 (function Struct (_, a) -> a.(i) | _ -> failwith "field") x, g.fty
         | None -> refuse ln "%s has no field %s" s.sname f)
     | _ -> refuse ln "%s has no field %s" (tname t) f)
  | _ -> expr env None e
and variant env hint ln en n =
  match en with
  | Some t -> (match Hashtbl.find_opt types t with
      | Some (E e) -> let r = ref None in Array.iteri (fun i (m, _) -> if m = n then r := Some (e, i)) e.variants; !r | _ -> None)
  | None -> match Hashtbl.find_all variants n with
    | [] -> None | [ v ] -> Some v
    | l -> (* UNCLEAR 19: the same variant name in two enums *)
      match hint with
      | Some h -> (match List.find_opt (fun (e, _) -> match unopt h with TEnum g -> g == e | _ -> false) l with
          | Some v -> Some v | None -> refuse ln "%s is a variant of several enums" n)
      | None -> refuse ln "%s is a variant of several enums" n
and cond env e : x * (int * string list) list * (int * string list) list =
  let ln = e.ln in
  match e.d with
  | ENot a -> let x, y, n = cond env a in op1 (fun v -> Bool (not (tobool v))) x, n, y
  | EAnd (a, b) ->
    let x, ya, na = cond env a in
    let o = env.facts in env.facts <- union ya o;
    let y, yb, nb = cond env b in env.facts <- o; And (x, y), union ya yb, inter na (union ya nb)
  | EOr (a, b) ->
    let x, ya, na = cond env a in
    let o = env.facts in env.facts <- union na o;
    let y, yb, nb = cond env b in env.facts <- o; Or (x, y), inter ya (union na yb), union na nb
  | ECmp (a, [ ("==" | "!=") as o, b ]) when a.d = ENone || b.d = ENone ->
    let x = fst (expr env None e) in
    let p = match path env (if b.d = ENone then a else b) with Some p -> [ p ] | None -> [] in
    if o = "!=" then x, p, [] else x, [], p
  | _ -> let x, t = expr env (Some TBool) e in
    (match t with TBool | TNever -> x, [], [] | _ -> refuse ln "a condition must be bool, this is %s" (tname t))
and index env ln a i : x array * (value array -> value) * (value array -> value -> unit) option * ty =
  let x, t = expr env None a in
  match t with
  | TList _ | TStr ->
    (* "written literally": a minus and a number *)
    let lit = match i.d with EUn ("-", { d = EInt _ }) -> true | _ -> false in
    let ix = check env i TInt in
    (match t with
     | TStr -> [| x; ix |], (fun a -> let s = tos a.(0) in Str (String.make 1 s.[place lit (String.length s) (toi a.(1)) "str"])), None, TStr
     | TList t -> [| x; ix |], (fun a -> let l = tol a.(0) in lget l (place lit l.n (toi a.(1)) "list")),
       Some (fun a v -> let l = tol a.(0) in l.a.(l.off + place lit l.n (toi a.(1)) "list") <- v), t
     | _ -> assert false)
  | TMap (k, v) ->
    let kx = check env i k in
    [| x; kx |], (fun a -> match mget (tom a.(0)) a.(1) with Some v -> v | None -> fail "key %s is not in the map" (repr [] a.(1))),
    Some (fun a v -> mset (tom a.(0)) a.(1) v), v
  | TTuple ts ->
    let n = List.length ts in
    let k = match i.d with EInt k -> small k | EUn ("-", { d = EInt k }) -> n - small k
                         | _ -> refuse ln "a tuple takes a written number as its index" in
    if k < 0 || k >= n then refuse ln "the tuple has no part %d" k;
    [| x |], (fun a -> match a.(0) with Tuple t -> t.(k) | _ -> failwith "tuple"), None, List.nth ts k
  | _ -> refuse ln "%s has no index" (tname t)
and fstring env ln html ps =
  let xs = ref [] in
  let add x = xs := x :: !xs; List.length !xs - 1 in
  let part = function
    | Lit s -> `Lit s
    | Hole (e, spec) ->
      let x, t = expr env None e in
      if t = TNever then ignore (settled ln t);
      printable ln t;
      let i = add x in
      match spec with
      | None -> `Val (i, t)
      | Some sp ->
        if sample t = None then refuse ln "%s takes no format" (tname t);
        let sp = List.map (function Lit s -> `L s | Hole (e, None) -> let x, t = expr env None e in printable ln t; `V (add x)
                                                  | _ -> refuse ln "format inside a format") sp in
        (match sp with
         | [ `L s ] -> (try ignore (format s (Option.get (sample t))) with Fail m -> refuse ln "%s" m)
         | _ -> ());
        `Fmt (i, sp, t) in
  let ps = List.map part ps in
  let get a = List.fold_left (fun acc p ->
      let ins t s = if html && t <> THtml then html_safe acc s else s in
      acc ^ match p with
      | `Lit s -> s
      | `Val (i, TList THtml) when html -> String.concat "" (List.map text (Array.to_list (larr (tol a.(i)))))
      | `Val (i, t) -> ins t (text a.(i))
      | `Fmt (i, sp, t) -> ins t (format (String.concat "" (List.map (function `L s -> s | `V j -> text a.(j)) sp)) a.(i))) "" ps in
  Op ((fun a -> if html then Html (get a) else Str (get a)), Array.of_list (List.rev !xs)), if html then THtml else TStr
and bind env ln tg t : value ref array -> value -> unit = match tg with
  | TgName n -> let s = declare ln env n t in (fun fr v -> fr.(s) <- ref v)
  | TgTuple l ->
    let k = List.length l in
    let ts = match t with
      | TTuple ts when List.length ts = k -> ts | TList t -> List.map (fun _ -> t) l
      | _ -> refuse ln "%s cannot be taken apart into %d names" (tname t) k in
    let bs = List.map2 (fun g t -> bind env ln g t) l ts in
    (fun fr v -> let a = match v with Tuple a -> a | List l -> larr l | _ -> failwith "bind" in
      if Array.length a <> k then fail "expected %d values, got %d" k (Array.length a);
      List.iteri (fun i b -> b fr a.(i)) bs)
(* what a for goes over; range, enumerate, zip and reversed are not made into lists first *)
and seq env (e : expr) : (value ref array -> unit -> value option) * ty =
  let ln = e.ln in
  match e.d with
  | ECall ({ d = EName ("range" as n) }, args) when is_free env n ->
    let xs = Array.of_list (List.map (function None, a -> check env a TInt | _ -> refuse ln "range takes no names") args) in
    let k = Array.length xs in
    if k < 1 || k > 3 then refuse ln "range takes 1 to 3 numbers";
    (fun fr -> let v = Array.map toi (evals fr xs) in
      let a, b, st = if k = 1 then 0L, v.(0), 1L else v.(0), v.(1), if k = 3 then v.(2) else 1L in
      if st = 0L then fail "the step of range cannot be 0";
      let cur = ref (Some a) in
      fun () -> match !cur with
        | Some c when (if Int64.compare st 0L > 0 then Int64.compare c b < 0 else Int64.compare c b > 0) ->
          cur := (let n = Int64.add c st in if (Int64.compare n c > 0) = (Int64.compare st 0L > 0) then Some n else None); Some (Int c)
        | _ -> None), TInt
  | ECall ({ d = EName ("enumerate" as n) }, (None, a) :: r) when is_free env n ->
    let s, t = seq env a in
    let st = match r with [] -> Const (Int 0L) | [ (None | Some "start"), b ] -> check env b TInt | _ -> refuse ln "enumerate(xs, start)" in
    (fun fr -> let next = s fr in let i = ref (toi (eval fr st)) in
      fun () -> match next () with None -> None | Some v -> let k = !i in i := Int64.add k 1L; Some (Tuple [| Int k; v |])), TTuple [ TInt; t ]
  | ECall ({ d = EName ("zip" as n) }, args) when is_free env n && List.length args >= 2 ->
    let l = List.map (function None, a -> seq env a | _ -> refuse ln "zip takes no names") args in
    (fun fr -> let ns = List.map (fun (s, _) -> s fr) l in
      fun () -> let rec go acc = function [] -> Some (Tuple (Array.of_list (List.rev acc)))
                                        | n :: r -> (match n () with None -> None | Some v -> go (v :: acc) r) in go [] ns),
    TTuple (List.map snd l)
  | ECall ({ d = EName ("reversed" as n) }, [ None, a ]) when is_free env n ->
    let x, t = expr env None a in
    (match t with TList _ | TStr | TMap _ -> () | _ -> refuse ln "reversed does not work on %s" (tname t));
    (fun fr -> match eval fr x with
       | List l -> let i = ref l.n in (fun () -> decr i; if !i >= 0 && !i < l.n then Some (lget l !i) else None)
       | v -> let r = ref (List.rev (Array.to_list (elems v))) in (fun () -> match !r with [] -> None | v :: t -> r := t; Some v)), elem ln t
  | _ -> let x, t = expr env None e in
    let u = elem ln t in (fun fr -> iter_seq (eval fr x)), u
and comp env ln cl k =
  let env = child env in
  let cs = List.map (function
      | CIf c -> let x, y, _ = cond env c in env.facts <- union y env.facts; KIf x
      | CFor (tg, e) -> let s, t = seq env e in
        let t = if t = TUnk then refuse ln "the type is unclear here" else t in
        env.here <- []; KFor (s, bind env ln tg t)) cl in
  let kind, xs, t = k env in Comp (kind, xs, cs), t
and lambda env hint ln ps body =
  let hs, hr = match hint with Some h -> (match unopt h with
      | TFn (a, r) -> if List.length a <> List.length ps then refuse ln "a function with %d parameters is wanted" (List.length a);
        List.map Option.some a, Some r
      | _ -> List.map (fun _ -> None) ps, None) | None -> List.map (fun _ -> None) ps, None in
  let ts = List.map2 (fun (n, t) h -> match t, h with
      | Some t, _ -> strip (resolve ln t)
      | None, Some h when not (unclear h) -> h
      | _ -> refuse ln "the type of %s is unclear, write it down" n) ps hs in
  let go known =
    let ret = { known; got = [] } in
    let e = { env with here = []; loop = false; ret } in
    let slots = Array.of_list (List.map2 (fun (n, _) t -> declare ln e n t) ps ts) in
    e, slots, ret in
  let known = match hr with Some r when not (unclear r) -> Some r | _ -> None in
  match body with
  | LExpr b ->
    let e, slots, _ = go known in
    (match known with
     | Some TUnit -> let x, _ = expr e None b in Lam (slots, Block ([| SX x |], Const Unit)), TFn (ts, TUnit)
     | Some r -> Lam (slots, check e b r), TFn (ts, r)
     | None -> let x, t = expr e None b in Lam (slots, x), TFn (ts, t))
  | LBlock b ->
    let last_value b = match List.rev b with { s = SExpr e; sl } :: r -> List.rev ({ s = SReturn (Some e); sl } :: r) | _ -> b in
    let try_ b known = let e, slots, ret = go known in let s, falls = block e b in s, falls, slots, ret in
    let known, b = match known with
      | Some r -> r, if r = TUnit then b else (match try_ b known with (_, false, _, _) -> b | _ -> last_value b)
      | None ->
        let _, falls, _, ret = try_ b None in
        let of_ got = List.fold_left (joinx ln) TNever got in
        if not falls then of_ ret.got, b
        else match (try let _, f, _, ret = try_ (last_value b) None in if f then None else Some (of_ ret.got) with Refused _ -> None) with
          | Some t when t <> TUnit -> t, last_value b
          | _ -> (if ret.got = [] then TUnit else of_ ret.got), b in
    let s, falls, slots, _ = try_ b (Some known) in
    (* UNCLEAR 20: the last expression of a function's block is its result, if one is wanted *)
    if falls && known <> TUnit then refuse ln "the function can end without a result";
    Lam (slots, Block (s, Const Unit)), TFn (ts, known)
(* a block that gives a value: its last expression *)
and vblock env hint ln (b : block) : x * ty =
  match List.rev b with
  | [] -> refuse ln "an empty block gives no value"
  | last :: r ->
    let r = List.rev r in
    let ok = ref true in
    let ss = List.map (fun s -> let c, f = stmt env s in if not f then ok := false; c) r in
    match last.s with
    | SExpr e -> let x, t = expr env hint e in
      let t = if !ok then t else TNever in
      if t = TUnit then refuse last.sl "this gives no value";
      (if ss = [] then x else Block (Array.of_list ss, x)), t
    | _ -> let s, f = stmt env last in
      if f && !ok then refuse last.sl "the block gives no value";
      Block (Array.of_list (ss @ [ s ]), Const Unit), TNever
and block env (b : block) : s array * bool =
  let ok = ref true in
  let r = List.map (fun s -> let c, f = stmt env s in if not f then ok := false; c) b in
  Array.of_list r, !ok
(* UNCLEAR 31: a match that gives a value must cover everything for every type; UNCLEAR 32: after a none arm a name has type T *)
and match_arms env ln t arms value =
  let none_seen = ref false in
  let rows = ref [] in
  let r = List.map (fun a ->
      let e = child env in
      let p = pattern e a.aln (if !none_seen then `NoNone else `Any) t a.pats in
      if a.guard = None then begin
        rows := List.map (fun p -> [ p ]) (expand t a.pats) @ !rows;
        if List.exists (fun p -> p = C ("none", [])) (expand t a.pats) then none_seen := true end;
      let g = Option.map (fun g -> let x, y, _ = cond e g in e.facts <- union y e.facts; x) a.guard in
      p, g, e) arms in
  let must = value || (match t with TEnum _ -> true | _ -> false) in
  if must && t <> TNever && not (covers !rows [ t ]) then refuse ln "the match does not cover everything";
  r
and pattern env ln mode t p : value ref array -> value -> bool = match p with
  | PWild -> (fun _ _ -> true)
  | PNone -> (match t with TOpt _ | TNone -> (fun _ v -> v = None_) | _ -> refuse ln "%s is never none" (tname t))
  | PAlt l ->
    let start = env.vars in
    let l = List.map (fun p -> let e = child env in let f = pattern e ln mode t p in
                       f, List.sort compare (List.map (fun n -> n) e.here), e) l in
    let _, names, e0 = List.hd l in
    ignore start;
    let var e n = List.assoc n e.vars in
    List.iter (fun (_, ns, e) -> if ns <> names || List.exists (fun n -> not (same (var e n).vt (var e0 n).vt)) names then
                  refuse ln "the alternatives bind different names") l;
    let outs = List.map (fun n -> n, declare ln env n (var e0 n).vt) names in
    let l = List.map (fun (f, _, e) -> f, List.map (fun (n, s) -> (var e n).slot, s) outs) l in
    (fun fr v -> List.exists (fun (p, cp) -> p fr v && (List.iter (fun (a, b) -> fr.(b) <- fr.(a)) cp; true)) l)
  | PName n when (match unopt t with TEnum e -> Array.exists (fun (m, _) -> m = n) e.variants | _ -> false) ->
    pattern env ln mode t (PVariant (None, n, []))
  | PName n ->
    let u = if mode = `NoNone then unopt t else t in
    let s = declare ln env n u in (fun fr v -> fr.(s) <- ref v; true)
  | _ when (match t with TOpt _ -> true | _ -> false) ->
    let q = pattern env ln `Any (unopt t) p in (fun fr v -> v != None_ && q fr v)
  | PLit l -> let x, u = expr env None l in
    let f = cmpf ln "==" t u in let c = eval [||] x in (fun _ v -> f v c)
  | PTuple ps -> (match t with
      | TTuple ts when List.length ts = List.length ps ->
        let l = Array.of_list (List.map2 (pattern env ln `Any) ts ps) in
        (fun fr v -> match v with Tuple a -> Array.for_all2 (fun p v -> p fr v) l a | _ -> false)
      | _ -> refuse ln "the pattern does not fit %s" (tname t))
  | PVariant (en, n, ps) -> (match t with
      | TEnum e ->
        if en <> None && en <> Some e.ename then refuse ln "the value is a %s" e.ename;
        let i = ref (-1) in Array.iteri (fun j (m, _) -> if m = n then i := j) e.variants;
        if !i < 0 then refuse ln "%s has no %s" e.ename n;
        let i = !i in
        let fs = snd e.variants.(i) in
        if Array.length fs <> List.length ps then refuse ln "%s has %d parts" n (Array.length fs);
        let l = Array.of_list (List.map2 (fun (_, t) p -> pattern env ln `Any (strip t) p) (Array.to_list fs) ps) in
        (fun fr v -> match v with Enum (_, j, a) -> i = j && Array.for_all2 (fun p v -> p fr v) l a | _ -> false)
      | _ -> refuse ln "%s is no enum" (tname t))
and lval env (e : expr) : lv * (value array -> value) * ty = match e.d with
  | EName n -> (match find_var env n with
      | Some v -> if v.sg <> None then refuse e.ln "%s is a function" n;
        (if v.slot < 0 then LGlobal (-1 - v.slot) else LLocal v.slot), (fun _ -> Unit), v.vt
      | None -> refuse e.ln "unknown name %s" n)
  | EField (o, f) -> let x, t = expr env None o in
    (match t with
     | TStruct s -> (match field s f with
         | Some (i, g) -> let a = function Struct (_, a) -> a | _ -> failwith "field" in
           LStore ([| x |], (fun p v -> (a p.(0)).(i) <- v)), (fun p -> (a p.(0)).(i)), g.fty
         | None -> refuse e.ln "%s has no field %s" s.sname f)
     | _ -> refuse e.ln "%s has no field %s" (tname t) f)
  | EIndex (a, i) -> (match index env e.ln a i with
      | ps, get, Some set, t -> LStore (ps, set), get, t
      | _, _, None, _ -> refuse e.ln "this cannot be changed")
  | _ -> refuse e.ln "this cannot be assigned"
and loose_let env known e = match e.d, known with
  | ELam (ps, _), None when List.exists (fun (_, t) -> t = None) ps -> Const Unit, TFn (List.map (fun _ -> TUnk) ps, TUnk)
  | ELam _, Some _ -> expr env known e
  | _, Some t -> let x, u = expr env (if unclear t then None else known) e in coerce e.ln x u t, t
  | _ -> expr env None e
and plain_value env e raw = match strip raw with
  | TOpt _ -> (match e.d with
      | ECall ({ d = EName "parse_json" }, _) -> false
      | _ -> let o = env.facts and s = !(env.slots) and p = !pending in
        let _, t = expr env (Some (strip raw)) e in env.facts <- o; pending := p;
        (match t with TOpt _ | TNone | TNever -> false | _ -> true))
  | _ -> false
and narrow env e = match path env e with Some p -> env.facts <- p :: env.facts | None -> ()
and forget_target env e = match e.d with
  | EName n -> (match find_var env n with Some v -> kill_var env v.slot | None -> ())
  | EField (_, f) -> kill_field env f | ETuple l -> List.iter (forget_target env) l | _ -> ()
and stmt env (st : stmt) : s * bool =
  let ln = st.sl in
  let sub ?loop f b = let e = child ~loop env in e.facts <- f; let s, ok = block e b in s, ok, e.facts in
  match st.s with
  | SExpr { d = EIf (c, a, b) } ->
    let c, y, n = cond env c in
    let o = env.facts in
    let a, fa, ea = sub (union y o) a in
    let b, fb, eb = match b with Some b -> sub (union n o) b | None -> [||], true, union n o in
    env.facts <- (match fa, fb with true, true -> inter ea eb | true, false -> ea | false, true -> eb | _ -> o);
    SIf (c, a, b), fa || fb
  | SExpr { d = EMatch (s, arms); ln } ->
    let x, t = expr env None s in
    let o = env.facts in
    let ps = match_arms env ln t arms false in
    let r = List.map2 (fun (p, g, e) a -> let e = { e with here = [] } in let b, f = block e a.body in (p, g, b), f, e.facts) ps arms in
    let full = covers (List.concat_map (fun a -> if a.guard = None then List.map (fun p -> [ p ]) (expand t a.pats) else []) arms) [ t ] in
    env.facts <- List.fold_left (fun acc (_, f, e) -> if f then inter acc e else acc) o r;
    SMatch (x, List.map (fun (a, _, _) -> a) r), not full || List.exists (fun (_, f, _) -> f) r
  | SExpr e -> let x, t = expr env None e in SX x, t <> TNever
  | SLet (tg, ann, e) ->
    (match ann with
     | Some a -> let raw = resolve ln a in
       let x = checkr env e raw in
       let plain = plain_value env e raw in
       let b = bind env ln tg (strip raw) in
       (match tg with TgName n when plain -> narrow env { d = EName n; ln } | _ -> ()); SBind (b, x), snd (expr env (Some (strip raw)) e) <> TNever
     | None ->
       (match tg with
        | TgName n when n <> "_" ->
          let k = ln, n in
          let known = Hashtbl.find_opt found_types k in
          let x, t = loose_let env known e in
          if t = TNever then SX x, false
          else if t = TUnit then (ignore (settled ln t); assert false)
          else begin
            let plain = match known with Some (TOpt _) -> plain_value env e t | _ -> false in
            let s = if unclear t then declare ~loose:k ln env n t else declare ln env n t in
            if plain then narrow env { d = EName n; ln };
            SBind ((fun fr v -> fr.(s) <- ref v), x), true end
        | _ ->
          let x, t = expr env None e in
          if t = TNever then SX x, false else SBind (bind env ln tg (settled ln t), x), true))
  | SAssign ({ d = EIndex (o, i) }, e) when (match base_type env o with Some (TMap _ as t) when unclear t -> true | Some (TList _ as t) -> unclear t | _ -> false)
                                            && (match Option.get (base_type env o), snd (expr env None i), snd (expr env None e) with
                                                | TMap (k, v) as c, i, e -> refine env o c (TMap (better k i, better v e)); false
                                                | TList v as c, _, e -> refine env o c (TList (better v e)); false | _ -> false) -> assert false
  | SAssign ({ d = EName n } as o, e) when (match find_var env n with
      | Some { loose = Some _; vt } when unclear vt -> let t = snd (expr env None e) in refine env o vt (better vt t); false | _ -> false) -> assert false
  | SAug ("+", o, e) when (match base_type env o with
      | Some (TList _ as t) when unclear t -> refine env o t (better t (snd (expr env None e))); false | _ -> false) -> assert false
  | SAssign ({ d = ETuple ts }, e) ->
    let ls = List.map (fun t -> let l, _, ty = lval env t in l, ty) ts in
    let x, t = expr env (Some (TTuple (List.map snd ls))) e in
    if t = TNever then SX x, false else
    let us = match t with TTuple us when List.length us = List.length ts -> us | TList u -> List.map (fun _ -> u) ts
                        | _ -> refuse ln "%s cannot be taken apart into %d places" (tname t) (List.length ts) in
    List.iter (forget_target env) ts;
    SSet (LTup (List.map2 (fun (l, ty) u -> match conv u ty with Some c -> l, c | None -> refuse ln "expected %s, found %s" (tname ty) (tname u)) ls us), x), true
  | SAssign ({ d = EName "_" }, e) -> let x, t = expr env None e in SX x, t <> TNever
  | SAssign (t, e) ->
    let l, _, ty = lval env t in
    let raw = match t.d with EField (o, f) -> (match snd (expr env None o) with TStruct s -> (match field s f with Some (_, g) -> g.fraw | None -> ty) | _ -> ty) | _ -> ty in
    let x = checkr env e raw in
    let plain = plain_value env e raw in
    let ends = snd (expr env (Some ty) e) = TNever in
    forget_target env t; if plain then narrow env t; SSet (l, x), not ends
  | SAug ("??", t, e) ->
    let l, get, ty = lval env t in
    (match ty with TOpt u -> let x = check env e u in SAugCoal (l, get, x), true | _ -> refuse ln "??= needs an optional place")
  | SAug (o, t, e) ->
    let l, get, ty = lval env t in
    let narrowed = match path env t with Some p -> List.mem p env.facts | None -> false in
    let rt = if narrowed then unopt ty else ty in
    let x, u = expr env (match rt with TList _ | TSet _ -> Some rt | _ -> None) e in
    let f, r = binf ln o rt u in
    let c = match conv r rt with Some c -> c | None -> refuse ln "%s= would make a %s out of a %s" o (tname r) (tname rt) in
    let f = match o, rt with
      (* UNCLEAR 21: += on a list changes the list itself, as in Python *)
      | "+", TList _ -> (fun a b -> let l = tol a in Array.iter (push l) (larr (tol b)); a)
      | "*", TList _ -> (fun a b -> let l = tol a in (match rep_list l (toint b) with List r -> lset_all l (larr r) | _ -> ()); a)
      | ("|" | "&" | "-" | "^"), TSet _ -> (fun a b -> let m = tom a in let r = set_op o m (tom b) in
                                             mclear m; miter (fun k v -> mset m k v) r; a)
      | _ -> fun a b -> c (f a b) in
    let f = if narrowed then (fun a b -> if a = None_ then fail "the value is none" else f a b) else f in
    SAugm (l, get, f, x), true
  | SReturn None ->
    (match env.ret.known with Some TUnit -> () | None -> env.ret.got <- TUnit :: env.ret.got
                            | Some t -> refuse ln "return needs a %s" (tname t));
    SRet (Const Unit), false
  | SReturn (Some e) ->
    (match env.ret.known with
     | Some TUnit -> let x, t = expr env None e in if t <> TNever then refuse ln "this function gives nothing back"; SRet x, false
     | Some t -> SRet (checkr env e t), false
     | None -> let x, t = expr env None e in env.ret.got <- t :: env.ret.got; SRet x, false)
  | SBreak -> if not env.loop then refuse ln "break outside of a loop"; SBrk, false
  | SContinue -> if not env.loop then refuse ln "continue outside of a loop"; SCont, false
  | SWhile (c, b) ->
    let lit = c.d = EBool true in
    forget env b;
    let c, y, n = cond env c in
    let o = env.facts in
    let has_break = let rec f b = List.exists (fun s -> match s.s with
        | SBreak -> true | STry (a, _, b) -> f a || f b
        | SExpr e -> g e | _ -> false) b
      and g e = match e.d with EIf (_, a, b) -> f a || (match b with Some b -> f b | None -> false)
                             | EMatch (_, l) -> List.exists (fun a -> f a.body) l | _ -> false in f b in
    let b, _, _ = sub ~loop:true (union y o) b in
    env.facts <- if has_break then o else union n o;
    SWh (c, b), not lit || has_break
  | SFor (tg, e, b) ->
    let s, t = seq env e in
    if unclear t then refuse ln "the type is unclear here";
    forget env b;
    let en = child ~loop:(Some true) env in
    let bi = bind en ln tg t in
    en.here <- en.here;
    let b, _ = block { en with here = [] } b in SForx (s, bi, b), true
  | STry (a, n, b) ->
    let o = env.facts in
    let a', fa, ea = sub o a in
    forget env a;
    let e = child env in
    let i = declare ln e n TStr in
    let b', fb = block { e with here = [] } b in
    env.facts <- (match fa, fb with true, true -> inter ea (inter e.facts env.facts) | true, false -> ea | _ -> env.facts);
    forget env b;
    STryx (a', i, b'), fa || fb
  | SFn f ->
    if f.self then refuse ln "self outside of a type";
    let sg = signature f in
    let i = declare ln env f.fname (sig_type sg) in
    env.vars <- (f.fname, { vt = sig_type sg; slot = i; sg = Some sg; loose = None }) :: List.tl env.vars;
    let ps, x = body { env with here = []; loop = false; ret = { known = Some sg.rt; got = [] } } sg f in
    SFnx (i, ps, x), true
  | SAssert (c, m) ->
    let x, y, _ = cond env c in
    let m = match m with Some m -> check env m TStr | None -> Const (Str "assert") in
    env.facts <- union y env.facts;
    SIf (x, [||], [| SX (op1 (fun v -> fail "%s" (tos v)) m) |]), true
and sig_type sg = TFn (List.map (fun (_, t, _) -> strip t) (Array.to_list sg.ps), strip sg.rt)
and signature (f : fndecl) =
  let seen = ref [] in
  let ps = List.map (fun p ->
      if List.mem p.pn !seen then refuse f.fln "parameter %s twice" p.pn; seen := p.pn :: !seen;
      let t = resolve f.fln p.pt in p.pn, t, Option.map (fun e -> default f.fln e t) p.pd) f.params in
  ignore (List.fold_left (fun o (n, _, d) -> if o && d = None then refuse f.fln "%s needs a default too" n; d <> None) false ps);
  { ps = Array.of_list ps; rt = (match f.ret with Some t -> resolve f.fln t | None -> TUnit); go = (fun _ -> failwith "go") }
(* UNCLEAR 22: a default is worked out anew for every call, and sees only what is global *)
and pending : (unit -> unit) list ref = ref []
and default ln e raw =
  let code = ref (Const Unit) and slots = ref 0 in
  pending := (fun () -> code := checkr (new_env slots TUnit) e raw) :: !pending;
  (fun () -> eval (Array.make !slots dummy) !code)
and new_env slots rt = { vars = []; facts = []; ret = { known = Some rt; got = [] }; loop = false; slots; here = [] }
(* UNCLEAR 46: a function with a result that can reach its end is refused; while true without break has no end *)
and body env sg (f : fndecl) =
  let ps = Array.map (fun (n, t, _) -> declare f.fln env n (strip t)) sg.ps in
  let bl = { env with here = [] } in
  let s, falls = block { bl with here = [] } f.fbody in
  let s, falls = match List.rev f.fbody with
    | { s = SExpr e; sl } :: r when falls && sg.rt <> TUnit -> block bl (List.rev ({ s = SReturn (Some e); sl } :: r))
    | _ -> s, falls in
  if falls && sg.rt <> TUnit then refuse f.fln "%s can end without a result" f.fname;
  ps, Block (s, Const Unit)

(* UNCLEAR 34: everything from left to right as written, defaults last; in an assignment the right side first.
   UNCLEAR 47: functions, methods and variants take named arguments like structs *)
(* ---- calls ---- *)
and arrange env ln name (ps : (string * ty * (unit -> value) option) array) args =
  let n = Array.length ps in
  let used = Array.make n false in
  let given = List.mapi (fun i (nm, e) ->
      let i = match nm with
        | None -> if i >= n then refuse ln "%s takes %d values" name n; i
        | Some nm -> let r = ref (-1) in Array.iteri (fun j (m, _, _) -> if m = nm then r := j) ps;
          if !r < 0 then refuse ln "%s has no parameter %s" name nm; !r in
      if used.(i) then refuse ln "a value of %s is given twice" name;
      used.(i) <- true;
      let _, t, _ = ps.(i) in i, checkr env e t) args in
  let dfl = ref [] in
  Array.iteri (fun i (m, _, d) -> if not used.(i) then match d with
      | Some d -> dfl := (i, d) :: !dfl | None -> refuse ln "%s needs %s" name m) ps;
  n, Array.of_list given, List.rev !dfl
and call_sig env ln name f callee args =
  let n, g, d = arrange env ln name f.ps args in CallP (callee, n, g, d), (if f.rt = TUnit then TUnit else strip f.rt)
and callx env hint ln (f : expr) args : x * ty =
  let make_variant (en, i) name =
    let fs = snd en.variants.(i) in
    if fs = [||] then refuse ln "%s has no parts" name;
    let n, g, d = arrange env ln name (Array.mapi (fun i (n, t) -> n, t, match Hashtbl.find_opt variant_defaults (en.ename, name) with Some d -> d.(i) | None -> None) fs) args in
    CallP (Static (fun a -> Enum (en, i, a)), n, g, d), TEnum en in
  let value () =
    let x, t = match f.d with
      | ELam (ps, _) when List.length ps = List.length args -> expr env (Some (TFn (List.map (fun (_, a) -> snd (expr env None a)) args, TUnk))) f
      | _ -> expr env None f in
    match t with
    | TFn (ps, r) ->
      if List.exists (fun (n, _) -> n <> None) args then refuse ln "a function value takes no named arguments";
      if List.length ps <> List.length args then refuse ln "%d values are wanted here" (List.length ps);
      CallV (x, Array.of_list (List.map2 (fun t (_, a) -> check env a t) ps args)), r
    | t -> refuse ln "%s cannot be called" (tname t) in
  match f.d with
  | EName n when List.mem_assoc n env.vars -> (match List.assoc n env.vars with
      | { loose = Some _; vt = TFn (ps, _) as c } when List.exists unclear ps && List.length ps = List.length args ->
        let ts = List.map (fun (_, a) -> snd (expr env None a)) args in
        if List.exists unclear ts then refuse ln "the types of these values are not known yet";
        refine env f c (TFn (ts, TUnk)); value ()
      | { sg = Some sg } as v -> call_sig env ln n sg (Dyn (read v)) args
      | _ -> value ())
  | EName n when Hashtbl.mem gvars n -> value ()
  | EName n when Hashtbl.mem funcs n -> let g = Hashtbl.find funcs n in call_sig env ln n g (Static (fun a -> g.go a)) args
  | EName n when (match Hashtbl.find_opt types n with Some (S _) -> true | _ -> false) ->
    let s = match Hashtbl.find types n with S s -> s | _ -> assert false in
    let ps = Array.map (fun g -> g.fn, g.fraw, match g.fdef, g.fty with
      | Some d, _ -> Some d | None, TOpt _ -> Some (fun () -> None_) | _ -> None) s.fields in
    let n, g, d = arrange env ln n ps args in CallP (Static (fun a -> Struct (s, a)), n, g, d), TStruct s
  | EName n when Hashtbl.mem variants n -> make_variant (Option.get (variant env hint ln None n)) n
  | EName n -> builtin env hint ln n args
  | EField ({ d = EName t }, v) when find_var env t = None && Hashtbl.mem types t && Hashtbl.mem statics (t, v) ->
    let g = Hashtbl.find methods (t, v) in call_sig env ln v g (Static (fun a -> g.go a)) args
  | EField ({ d = EName t }, v) when find_var env t = None && (match Hashtbl.find_opt types t with Some (E _) -> true | _ -> false) ->
    (match variant env hint ln (Some t) v with Some r -> make_variant r v | None -> refuse ln "%s has no %s" t v)
  | EField (o, m) ->
    let x, t = expr env None o in
    if unclear t then begin
      let ty a = snd (expr env None a) in
      match t, m, args with
      | TList c, "append", [ None, a ] | TList c, "insert", [ _; None, a ] -> refine env o t (TList (better c (ty a)))
      | TList c, "extend", [ None, a ] -> refine env o t (TList (better c (elem ln (ty a))))
      | TSet c, "add", [ None, a ] -> refine env o t (TSet (better c (ty a)))
      | TMap (k, v), "setdefault", [ None, a; None, b ] -> let k = better k (ty a) in refine env o t (TMap (k, better v (ty b)))
      | TMap (k, v), ("get" | "pop"), [ None, a; None, b ] -> let k = better k (ty a) in refine env o t (TMap (k, better v (ty b)))
      | TMap (k, v), ("get" | "pop"), [ None, a ] -> let k = better k (ty a) in refine env o t (TMap (k, v))
      | (TList _ | TMap _ | TSet _), "update", [ None, a ] -> refine env o t (better t (ty a))
      | _ -> ()
    end;
    let user tn = match Hashtbl.find_opt methods (tn, m) with
      | Some _ when Hashtbl.mem statics (tn, m) -> refuse ln "%s takes no self" m
      | Some g -> let n, gi, d = arrange env ln m g.ps args in
        Some (CallP (Static (fun a -> g.go a), n + 1, Array.append [| 0, x |] (Array.map (fun (i, x) -> i + 1, x) gi), List.map (fun (i, d) -> i + 1, d) d), strip g.rt)
      | None -> None in
    (match t with
     | TStruct s -> (match user s.sname with
         | Some r -> r
         | None when field s m <> None -> value ()
         | None when m = "copy" && args = [] -> op1 (function Struct (s, a) -> Struct (s, Array.copy a) | v -> v) x, t
         | None -> refuse ln "%s has no method %s" s.sname m)
     | TEnum e -> (match user e.ename with Some r -> r | None -> refuse ln "%s has no method %s" e.ename m)
     | _ -> meth env hint ln x t m args)
  | _ -> value ()
and positional ln name args = List.map (function None, a -> a | Some n, _ -> refuse ln "%s has no parameter %s" name n) args
and meth env hint ln x t m args : x * ty =
  (* sort takes names; the others only plain values *)
  let no () = refuse ln "%s has no such %s" (tname t) m in
  let c a t = check env a t in
  let app f xs = Op (f, Array.of_list (x :: xs)) in
  match t with
  | TList el when m = "sort" ->
    let key, rev = sort_args env ln el args in
    app (fun a -> let l = tol a.(0) in
          let r = sort_arr (match a.(1) with None_ -> None | f -> Some f) (tobool a.(2)) (larr l) in
          if l.n <> Array.length r then fail "the list was changed while the keys to sort it were calculated"; lset_all l r; Unit) [ key; rev ], TUnit
  | TStr -> 
    let args = match m, args with
      | "split", [ a; (Some "maxsplit", k) ] -> [ a; None, k ] | _ -> args in
    let a = positional ln m args in
    let s v = tos v.(0) in
    let rng v i = (* optional start and end, in bytes *)
      let str = s v in
      let n = String.length str in
      let g k d = if Array.length v > k then Some v.(k) else d in
      let a, b, _ = slice_bounds n (Option.map toint (g i None)) (Option.map toint (g (i + 1) None)) None in
      let over = match g i None with Some p -> toint p > n | None -> false in
      if over || b < a then None else Some (a, String.sub str a (b - a)) in
    let boolm f = app (fun v -> Bool (f (s v))) [], TBool in
    let ints l = List.map (fun e -> c e TInt) l in
    let strs v = of_l (List.map (fun s -> Str s) v) in
    (match m, a with
     | "split", [] -> app (fun v -> strs (split_ws (s v) (-1))) [], TList TStr
     | "split", [ p ] -> app (fun v -> strs (split_sep (s v) (tos v.(1)) (-1))) [ c p TStr ], TList TStr
     | "split", [ p; k ] -> let p = c p TStr in app (fun v -> strs (split_sep (s v) (tos v.(1)) (max (-1) (toint v.(2))))) [ p; c k TInt ], TList TStr
     | ("strip" | "lstrip" | "rstrip"), ([] | [ _ ]) ->
       let l = m <> "rstrip" and r = m <> "lstrip" in
       if a = [] then app (fun v -> Str (strip_with is_sp l r (s v))) [], TStr
       else app (fun v -> let cs = chars (tos v.(1)) in Str (strip_with (fun ch -> List.mem ch cs) l r (s v))) [ c (List.hd a) TStr ], TStr
     | "splitlines", [] -> app (fun v -> strs (splitlines false (s v))) [], TList TStr
     | "splitlines", [ k ] -> app (fun v -> strs (splitlines (tobool v.(1)) (s v))) [ c k TBool ], TList TStr
     | "join", [ l ] -> let y, t = expr env (Some (TList TStr)) l in
       if not (fits (elem ln t) TStr) then refuse ln "join needs texts";
       app (fun v -> Str (String.concat (s v) (List.map tos (Array.to_list (elems v.(1)))))) [ y ], TStr
     | "replace", [ p; q ] -> let p = c p TStr in app (fun v -> Str (replace (s v) (tos v.(1)) (tos v.(2)) (-1))) [ p; c q TStr ], TStr
     | "replace", [ p; q; k ] -> let p = c p TStr in let q = c q TStr in
       app (fun v -> Str (replace (s v) (tos v.(1)) (tos v.(2)) (max (-1) (toint v.(3))))) [ p; q; c k TInt ], TStr
     | ("find" | "rfind"), p :: r when List.length r <= 2 ->
       let p = c p TStr in
       app (fun v -> match rng v 2 with None -> Int (-1L) | Some (o, t) ->
           let i = if m = "find" then find_from t (tos v.(1)) 0 else rfind_in t (tos v.(1)) in i_of (if i < 0 then -1 else i + o)) (p :: ints r), TInt
     | "count", p :: r when List.length r <= 2 -> let p = c p TStr in
       app (fun v -> match rng v 2 with None -> Int 0L | Some (_, t) ->
           let u = tos v.(1) in i_of (if u = "" then nchars t + 1 else List.length (split_sep t u (-1)) - 1)) (p :: ints r), TInt
     | ("startswith" | "endswith"), p :: r when List.length r <= 2 -> let p = c p TStr in
       app (fun v -> match rng v 2 with None -> Bool false | Some (_, t) ->
           let u = tos v.(1) in Bool (if m = "startswith" then String.starts_with ~prefix:u t else String.ends_with ~suffix:u t)) (p :: ints r), TBool
     | "removeprefix", [ p ] -> app (fun v -> let t = s v and u = tos v.(1) in
                                      Str (if String.starts_with ~prefix:u t then String.sub t (String.length u) (String.length t - String.length u) else t)) [ c p TStr ], TStr
     | "removesuffix", [ p ] -> app (fun v -> let t = s v and u = tos v.(1) in
                                      Str (if String.ends_with ~suffix:u t then String.sub t 0 (String.length t - String.length u) else t)) [ c p TStr ], TStr
     | "upper", [] -> app (fun v -> Str (recase up_code (s v))) [], TStr
     | "lower", [] -> app (fun v -> Str (recase low_code (s v))) [], TStr
     | "capitalize", [] -> app (fun v -> Str (match chars (s v) with [] -> "" | c :: r ->
         recase (fun k -> match up_code k with a :: b -> a :: List.concat_map low_code b | l -> l) c ^ recase low_code (String.concat "" r))) [], TStr
     | "isdigit", [] -> boolm (is_all digit) | "isalpha", [] -> boolm (is_all (fun c -> lowc c || upc c))
     | "isalnum", [] -> boolm (is_all (fun c -> digit c || lowc c || upc c))
     | "isspace", [] -> boolm (is_all (fun c -> Char.code c < 128 && is_space_code (Char.code c)))
     | "isupper", [] -> boolm (fun s -> String.exists upc s && not (String.exists lowc s))
     | "islower", [] -> boolm (fun s -> String.exists lowc s && not (String.exists upc s))
     | ("ljust" | "rjust" | "center"), w :: r when List.length r <= 1 ->
       let w = c w TInt in
       app (fun v ->
           let t = s v in let f = if Array.length v > 2 then tos v.(2) else " " in
           if nchars f <> 1 then fail "the fill must be one character";
           let w = toint v.(1) in
           if w > 1_000_000_000 then fail "out of memory";
           let k = max 0 (w - nchars t) in
           let l = match m with "ljust" -> 0 | "rjust" -> k | _ -> k / 2 + (k land w land 1) in
           Str (repeat f l ^ t ^ repeat f (k - l))) (w :: List.map (fun e -> c e TStr) r), TStr
     | "zfill", [ w ] -> app (fun v -> let t = s v in
                               if toint v.(1) > 1_000_000_000 then fail "out of memory";
                               let z = repeat "0" (toint v.(1) - nchars t) in
                               Str (if t <> "" && (t.[0] = '-' || t.[0] = '+') then String.make 1 t.[0] ^ z ^ String.sub t 1 (String.length t - 1) else z ^ t)) [ c w TInt ], TStr
     | "bytes", [] -> app (fun v -> mklist (Array.map (fun c -> i_of (Char.code c)) (Array.of_seq (String.to_seq (s v))))) [], TList TInt
     | _ -> no ())
  | TList el ->
    let l v = tol v.(0) in
    let find v x = let l = l v in let rec go i = if i >= l.n then -1 else if eq (lget l i) x then i else go (i + 1) in go 0 in
    (match m, positional ln m args with
     | "append", [ e ] -> app (fun v -> push (l v) v.(1); Unit) [ c e el ], TUnit
     | "extend", [ e ] -> let y, u = expr env (Some t) e in
       let cv = match conv (elem ln u) el with Some f -> f | None -> refuse ln "expected %s, found %s" (tname t) (tname u) in
       app (fun v -> Array.iter (fun x -> push (l v) (cv x)) (elems v.(1)); Unit) [ y ], TUnit
     | "insert", [ i; e ] -> let i = c i TInt in app (fun v -> insert (l v) (toint v.(1)) v.(2); Unit) [ i; c e el ], TUnit
     | "pop", [] -> app (fun v -> let l = l v in if l.n = 0 then fail "pop from an empty list"; pop_at l (l.n - 1)) [], el
     | "pop", [ i ] -> let lit = match i.d with EUn ("-", { d = EInt _ }) -> true | _ -> false in
       app (fun v -> let l = l v in if l.n = 0 then fail "pop from an empty list"; pop_at l (place lit l.n (toi v.(1)) "pop")) [ c i TInt ], el
     | "remove", [ e ] -> need_eq ln el; app (fun v -> let i = find v v.(1) in if i < 0 then fail "the value is not in the list"; ignore (pop_at (l v) i); Unit) [ c e el ], TUnit
     | "index", [ e ] -> need_eq ln el; app (fun v -> let i = find v v.(1) in if i < 0 then fail "the value is not in the list"; i_of i) [ c e el ], TInt
     | "count", [ e ] -> need_eq ln el; app (fun v -> i_of (Array.fold_left (fun n x -> if eq x v.(1) then n + 1 else n) 0 (larr (l v)))) [ c e el ], TInt
     | "reverse", [] -> app (fun v -> let l = l v in lset_all l (Array.of_list (List.rev (Array.to_list (larr l)))); Unit) [], TUnit
     | "copy", [] -> app (fun v -> copy_list (l v)) [], t
     | "clear", [] -> app (fun v -> lset_all (l v) [||]; Unit) [], TUnit
     | _ -> no ())
  | TMap (k, vt) ->
    let mp v = tom v.(0) in
    (match m, positional ln m args with
     | "get", [ a ] -> app (fun v -> match mget (mp v) v.(1) with Some x -> x | None -> None_) [ c a k ], mkopt vt
     | "get", [ a; d ] -> let a = c a k in app (fun v -> match mget (mp v) v.(1) with Some x -> x | None -> v.(2)) [ a; c d vt ], vt
     | "keys", [] -> app (fun v -> of_l (mkeys (mp v))) [], TList k
     | "values", [] -> app (fun v -> of_l (mvals (mp v))) [], TList vt
     | "items", [] -> app (fun v -> of_l (List.map2 (fun a b -> Tuple [| a; b |]) (mkeys (mp v)) (mvals (mp v)))) [], TList (TTuple [ k; vt ])
     | "pop", ([ _ ] | [ _; _ ] as l) ->
       let ks = c (List.hd l) k in
       app (fun v -> match mget (mp v) v.(1) with
           | Some x -> ignore (mdel (mp v) v.(1)); x
           | None -> if Array.length v > 2 then v.(2) else fail "key %s is not in the map" (repr [] v.(1))) (ks :: List.map (fun e -> c e vt) (List.tl l)), vt
     | "setdefault", [ a; d ] -> let a = c a k in app (fun v -> match mget (mp v) v.(1) with Some x -> x | None -> mset (mp v) v.(1) v.(2); v.(2)) [ a; c d vt ], vt
     | "update", [ o ] -> app (fun v -> miter (mset (mp v)) (mcopy (tom v.(1))); Unit) [ c o t ], TUnit
     | "copy", [] -> app (fun v -> Map (mcopy (mp v))) [], t
     | "clear", [] -> app (fun v -> mclear (mp v); Unit) [], TUnit
     | _ -> no ())
  | TSet k ->
    let mp v = tom v.(0) in
    (match m, positional ln m args with
     | "add", [ a ] -> app (fun v -> mset (mp v) v.(1) Unit; Unit) [ c a k ], TUnit
     | "remove", [ a ] -> app (fun v -> if not (mdel (mp v) v.(1)) then fail "%s is not in the set" (repr [] v.(1)); Unit) [ c a k ], TUnit
     | "discard", [ a ] -> app (fun v -> ignore (mdel (mp v) v.(1)); Unit) [ c a k ], TUnit
     | "copy", [] -> app (fun v -> Set (mcopy (mp v))) [], t
     | "clear", [] -> app (fun v -> mclear (mp v); Unit) [], TUnit
     | "union", [ a ] -> app (fun v -> Set (set_op "|" (mp v) (tom v.(1)))) [ c a t ], t
     | "update", [ a ] -> app (fun v -> miter (fun k _ -> mset (mp v) k Unit) (mcopy (tom v.(1))); Unit) [ c a t ], TUnit
     | "issubset", [ a ] -> app (fun v -> Bool (List.for_all (fun k -> mfind (tom v.(1)) k <> None) (mkeys (mp v)))) [ c a t ], TBool
     | _ -> no ())
  | _ -> no ()
and sort_args env ln el args =
  let key = ref (Const None_) and rev = ref (Const (Bool false)) in
  let kt = ref el in
  List.iter (function
      | Some "key", e -> let x, t = expr env (Some (TFn ([ el ], TUnk))) e in
        (match t with TFn ([ a ], r) when conv el a <> None -> kt := r;
           let c = conv_x el a in key := (if c == id then x else op1 (fun f -> Fn (fun a -> call f [| c a.(0) |])) x)
                    | _ -> refuse ln "key needs a function of %s" (tname el))
      | Some "reverse", e -> rev := check env e TBool
      | Some n, _ -> refuse ln "no parameter %s" n | None, _ -> refuse ln "key= and reverse= are named") args;
  need_order ln !kt; !key, !rev
and builtin env hint ln n args : x * ty =
  let named k = List.assoc_opt (Some k) args in
  let allow l = List.iter (function Some k, _ when not (List.mem k l) -> refuse ln "%s has no parameter %s" n k | _ -> ()) args in
  let pos = List.filter_map (function None, a -> Some a | _ -> None) args in
  let ex e = let x, t = expr env None e in (if t = TUnit || t = TNever then ignore (settled ln t)); x, t in
  let app f l = Op (f, Array.of_list l) in
  let bad () = refuse ln "%s cannot be called like this" n in
  let int1 f = match pos with [ a ] -> app (fun v -> f v.(0)) [ check env a TInt ] | _ -> bad () in
  let str1 f = match pos with [ a ] -> app (fun v -> f (tos v.(0))) [ check env a TStr ] | _ -> bad () in
  let flo a = check env a TFloat in
  let math f = match pos with [ a ] -> let x, t = ex a in
      let x = if t = TBig then op1 (fun v -> Float (big_float (tob v))) x else coerce ln x t TFloat in
      op1 (fun v -> Float (math1 n f (tof v))) x, TFloat | _ -> bad () in
  let ints2 f g = match pos with
    | [ a; b ] -> let x, ta = ex a in let y, tb = ex b in
      (match ta, tb with
       | TInt, TInt -> op2 (fun a b -> f (toi a) (toi b)) x y, TInt
       | (TInt | TBig), (TInt | TBig) -> op2 (fun a b -> Big (g (tob a) (tob b))) x y, TBig | _ -> bad ())
    | _ -> bad () in
  let iter1 () = match pos with [ a ] -> let x, t = expr env (match hint with Some (TList _) -> hint | _ -> None) a in x, elem ln t | _ -> bad () in
  if List.mem n web_fns then unsupported ln "%s" n;
  if not (List.mem n [ "print"; "eprint"; "min"; "max"; "sorted"; "sum"; "enumerate"; "to_json"; "base64_encode"; "base64_decode"; "random_token" ]) then allow [];
  match n with
  | "print" | "eprint" ->
    allow [ "sep"; "end" ];
    (* order of evaluation: as written *)
    let xs = List.map (fun (k, a) -> match k with None -> let x, t = ex a in printable ln t; x | Some _ -> check env a TStr) args in
    let ks = List.map fst args in
    app (fun v ->
        let sep = ref " " and en = ref "\n" and l = ref [] in
        List.iteri (fun i k -> match k with None -> l := text v.(i) :: !l | Some "sep" -> sep := tos v.(i) | _ -> en := tos v.(i)) ks;
        let s = String.concat !sep (List.rev !l) ^ !en in
        if n = "print" then (Buffer.add_string out s; if Buffer.length out > 1_000_000 then flush_out ()) else (prerr_string s; flush stderr); Unit) xs, TUnit
  | "fail" -> (match pos with
      | [ a ] -> app (fun v -> fail "%s" (tos v.(0))) [ check env a TStr ], TNever
      | [ a; b ] -> let a = check env a TInt in app (fun v -> fail "%s" (tos v.(1))) [ a; check env b TStr ], TNever
      | _ -> bad ())
  (* UNCLEAR 50: try does not catch exit; it catches a failed assert *)
  | "exit" -> int1 (fun v -> raise (Exit_now (Int64.to_int (Int64.logand (toi v) 255L)))), TNever
  | "len" -> (match pos with [ a ] -> let x, t = ex a in
                (match t with
                 | TStr -> op1 (fun v -> i_of (String.length (tos v))) x | TList _ -> op1 (fun v -> i_of (tol v).n) x
                 | TMap _ | TSet _ -> op1 (fun v -> i_of (tom v).cnt) x
                 | TTuple l -> op1 (fun _ -> i_of (List.length l)) x | _ -> refuse ln "%s has no len" (tname t)), TInt | _ -> bad ())
  | "range" | "enumerate" | "zip" | "reversed" ->
    if n = "zip" && List.length args < 2 || n = "reversed" && List.length args <> 1 || pos = [] || fst (List.hd args) <> None then bad ();
    let s, t = seq env { d = ECall ({ d = EName n; ln }, args); ln } in
    let slot = fresh env in
    (* a list, unless a for goes over it (UNCLEAR 23) *)
    Comp (CList, (Local slot, Const Unit), [ KFor (s, fun fr v -> fr.(slot) <- ref v) ]), TList t
  | "sorted" -> (match pos with
      | [ a ] -> let x, t = ex a in let el = elem ln t in
        let key, rev = sort_args env ln el (List.filter (fun (k, _) -> k <> None) args) in
        app (fun a -> mklist (sort_arr (match a.(1) with None_ -> None | f -> Some f) (tobool a.(2)) (elems a.(0)))) [ x; key; rev ], TList el
      | _ -> bad ())
  | "min" | "max" ->
    allow [ "key"; "default" ];
    let key el = match named "key" with
      | None -> need_order ln el; Const None_
      | Some e -> fst (sort_args env ln el [ Some "key", e ]) in
    let isless = n = "min" in
    let kf = function None_ -> None | f -> Some f in
    (match pos with
     | [] -> bad ()
     | [ a ] -> let x, t = ex a in let el = elem ln t in
       let k = key el in
       (match named "default" with
        | None -> app (fun v -> best n isless (kf v.(1)) (elems v.(0))) [ x; k ], el
        | Some d -> let d, dt = ex d in let r = joinx ln el dt in
          let ce = conv_x el r in let d = coerce ln d dt r in
          app (fun v -> let a = elems v.(0) in if a = [||] then v.(2) else ce (best n isless (kf v.(1)) a)) [ x; k; d ], r)
     | l -> if named "default" <> None then bad ();
       let xs, t = same_all env ln None l in
       let k = key t in
       let c = Array.length xs in
       Op ((fun v -> best n isless (kf v.(c)) (Array.sub v 0 c)), Array.append xs [| k |]), t)
  | "sum" ->
    allow [ "start" ];
    let x, t = (match pos with a :: _ -> ex a | _ -> bad ()) in
    let el = elem ln t in
    let el = if el = TUnk then TInt else el in
    (match el with TInt | TBig | TFloat -> () | _ -> refuse ln "sum needs numbers");
    let st = match pos, named "start" with [ _; s ], None | [ _ ], Some s -> Some (ex s) | [ _ ], None -> None | _ -> bad () in
    let r = match st with None -> el | Some (_, u) -> num_join ln "sum" el u in
    let zero = match st with Some (s, u) -> coerce ln s u r | None -> Const (match r with TInt -> Int 0L | TBig -> Big Big.zero | _ -> Float 0.) in
    let c = conv_x el r in
    (* UNCLEAR 24: floats with compensation, as Python does it from 3.12 on *)
    app (fun v -> if r <> TFloat then Array.fold_left (fun a b -> arith "+" a (c b)) v.(1) (elems v.(0)) else begin
          let s = ref (tof v.(1)) and e = ref 0. in
          Array.iter (fun b -> let x = tof (c b) in let t = !s +. x in
                       (if Float.abs !s >= Float.abs x then e := !e +. ((!s -. t) +. x) else e := !e +. ((x -. t) +. !s)); s := t) (elems v.(0));
          Float (if !e <> 0. && Float.is_finite !e then !s +. !e else !s) end) [ x; zero ], r
  (* not in SPEC.md, but in Python *)
  | "map" | "filter" -> (match pos with
      | [ g; l ] -> let y, t = ex l in let el = elem ln t in
        let x, ft = expr env (Some (TFn ([ el ], TUnk))) g in
        (match ft with
         | TFn ([ a ], r) when conv el a <> None && r <> TUnit ->
           let c = conv_x el a in
           if n = "map" then op2 (fun f l -> mklist (Array.map (fun v -> call f [| c v |]) (elems l))) x y, TList r
           else if r <> TBool then bad ()
           else op2 (fun f l -> of_l (List.filter (fun v -> tobool (call f [| c v |])) (Array.to_list (elems l)))) x y, TList el
         | _ -> bad ())
      | _ -> bad ())
  | "heapify" -> (match pos with [ h ] -> let x, t = ex h in
                    (match t with TList el -> need_order ln el;
                       op1 (fun h -> let h = tol h in
                             for i = h.n / 2 - 1 downto 0 do (* as heapq: down to a leaf, then up again *)
                               let nw = lget h i in
                               let pos = ref i in let c = ref (2 * i + 1) in
                               while !c < h.n do
                                 if !c + 1 < h.n && not (lt (lget h !c) (lget h (!c + 1))) then incr c;
                                 h.a.(h.off + !pos) <- lget h !c; pos := !c; c := 2 * !pos + 1 done;
                               h.a.(h.off + !pos) <- nw; siftdown h i !pos done; Unit) x, TUnit | _ -> bad ()) | _ -> bad ())
  | "any" | "all" -> let x, el = iter1 () in if el <> TBool && el <> TUnk then refuse ln "%s needs bools" n;
    op1 (fun v -> let a = elems v in Bool (if n = "any" then Array.exists tobool a else Array.for_all tobool a)) x, TBool
  | "abs" -> (match pos with [ a ] -> let x, t = ex a in (match t with
      | TInt -> op1 (fun v -> let i = toi v in Int (if Int64.compare i 0L < 0 then sub64 0L i else i)) x
      | TBig -> op1 (fun v -> Big (Big.abs (tob v))) x | TFloat -> op1 (fun v -> Float (Float.abs (tof v))) x | _ -> bad ()), t | _ -> bad ())
  | "round" -> (match pos with
      | [ a ] -> let x, t = ex a in (match t with TInt | TBig -> x, t | TFloat -> op1 (fun v -> float_to_int (half_even (tof v))) x, TInt | _ -> bad ())
      | [ a; d ] -> let x, t = ex a in let d = check env d TInt in
        (match t with
         | TInt -> op2 (fun v d -> of_big (round_big (tob v) (toint d))) x d | TBig -> op2 (fun v d -> Big (round_big (tob v) (toint d))) x d
         | TFloat -> op2 (fun v d -> let r = round_to (tof v) (toint d) in if Float.is_finite (tof v) && not (Float.is_finite r) then fail "result too large"; Float r) x d | _ -> bad ()), t
      | _ -> bad ())
  | "floor" | "ceil" -> (match pos with [ a ] -> let x, t = ex a in
                           (match t with TInt | TBig -> x, t
                                       | TFloat -> op1 (fun v -> float_to_int ((if n = "floor" then Float.floor else Float.ceil) (tof v))) x, TInt | _ -> bad ()) | _ -> bad ())
  | "divmod" -> (match pos with [ a; b ] -> let x, ta = ex a in let y, tb = ex b in
                   let q, t = binf ln "//" ta tb in let r, _ = binf ln "%" ta tb in
                   op2 (fun a b -> let u = q a b in Tuple [| u; r a b |]) x y, TTuple [ t; t ] | _ -> bad ())
  | "pow" -> (match pos with
      | [ a; b ] -> let x, ta = ex a in let y, tb = ex b in let f, t = binf ln "**" ta tb in op2 f x y, t
      | [ a; b; m ] ->
        let l = List.map ex [ a; b; m ] in
        List.iter (fun (_, t) -> if t <> TInt && t <> TBig then bad ()) l;
        let r = if List.exists (fun (_, t) -> t = TBig) l then TBig else TInt in
        app (fun v -> let b = tob v.(0) and e = tob v.(1) and m = tob v.(2) in
              if Big.is_zero m then fail "pow: the modulus is zero";
              if e.Big.neg then neg_exp ();
              let md a = snd (Big.fdivmod a m) in
              let r = ref (md Big.one) and b = ref (md b) in
              for i = 0 to Big.nbits e - 1 do
                if (e.Big.m.(i / Big.bits) lsr (i mod Big.bits)) land 1 = 1 then r := md (Big.mul !r !b);
                b := md (Big.mul !b !b) done;
              Big !r) (List.map fst l) |> fun x ->
        (if r = TInt then op1 (function Big b -> of_big b | v -> v) x else x), r
      | _ -> bad ())
  | "ord" -> str1 (fun s -> match (if s = "" then None else code s) with Some k when nchars s = 1 -> i_of k | None when String.length s = 1 -> i_of (Char.code s.[0]) (* UNCLEAR 5 *) | _ -> fail "ord needs exactly one character, got %s" (str_repr s)), TInt
  | "chr" -> int1 (fun v -> let i = toint v in if i < 0 || i > 0x10FFFF || not (Uchar.is_valid i) then fail "chr: no such character"; Str (Lexer.utf8 i)), TStr
  | "bytes" -> (match pos with [ a ] -> op1 (fun v -> let l = larr (tol v) in
                                               Str (String.init (Array.length l) (fun i -> let b = toint l.(i) in if b < 0 || b > 255 then fail "bytes: %d is not a byte (0..255)" b; Char.chr b))) (check env a (TList TInt)), TStr | _ -> bad ())
  | "list" -> if pos = [] then Op ((fun _ -> mklist [||]), [||]), TList TUnk else
      let x, el = iter1 () in op1 (fun v -> mklist (elems v)) x, TList el
  | "set" -> if pos = [] then Op ((fun _ -> Set (mnew ())), [||]), TSet TUnk else
      let x, el = iter1 () in need_key ln el;
      op1 (fun v -> let m = mnew () in Array.iter (fun k -> mset m k Unit) (elems v); Set m) x, TSet el
  | "str" -> (match pos with [ a ] -> let x, t = ex a in printable ln t; op1 (fun v -> Str (text v)) x, TStr | _ -> bad ())
  | "int" -> (match pos with
      | [ a ] -> let x, t = ex a in (match t with
          | TInt -> x | TBig -> op1 (fun v -> of_big (tob v)) x | TFloat -> op1 (fun v -> float_to_int (tof v)) x
          | TBool -> op1 (fun v -> Int (if tobool v then 1L else 0L)) x
          | TStr -> op1 (fun v -> match read_big (tos v) with Some b -> of_big b | None -> fail "invalid number for int: %s" (str_repr (tos v))) x
          | _ -> bad ()), TInt
      | [ a; b ] -> let a = check env a TStr in
        app (fun v -> let b = toint v.(1) in if b <> 0 && (b < 2 || b > 36) then fail "int: bad base %d" b;
              match read_big ~b (tos v.(0)) with Some b -> of_big b | None -> fail "invalid number for int: %s" (str_repr (tos v.(0)))) [ a; check env b TInt ], TInt
      | _ -> bad ())
  | "big" -> (match pos with [ a ] -> let x, t = ex a in (match t with
      | TInt -> op1 (fun v -> Big (tob v)) x | TBig -> x | TFloat -> op1 (fun v -> Big (float_to_big (tof v))) x
      | TStr -> op1 (fun v -> match read_big (tos v) with Some b -> Big b | None -> fail "invalid number for big: %s" (str_repr (tos v))) x
      | _ -> bad ()), TBig | _ -> bad ())
  | "float" -> (match pos with [ a ] -> let x, t = ex a in (match t with
      | TInt -> coerce ln x t TFloat | TFloat -> x | TBig -> op1 (fun v -> Float (big_float (tob v))) x
      | TBool -> op1 (fun v -> Float (if tobool v then 1. else 0.)) x
      | TStr -> op1 (fun v -> match read_float (tos v) with Some f -> Float f | None -> fail "invalid number for float: %s" (str_repr (tos v))) x
      | _ -> bad ()), TFloat | _ -> bad ())
  | "bool" -> (match pos with [ a ] -> let x, t = ex a in
                 op1 (fun v -> Bool (match v with
                     | Int i -> i <> 0L | Big b -> not (Big.is_zero b) | Float f -> f <> 0. | Bool b -> b | Str s | Html s -> s <> ""
                     | List l -> l.n > 0 | Map m | Set m -> m.cnt > 0 | None_ -> false | _ -> true)) x, TBool | _ -> bad ())
  | "parse_int" -> str1 (fun s -> match Option.bind (read_big s) Big.to_int64 with Some i -> Int i | None -> None_), TOpt TInt
  | "parse_float" -> str1 (fun s -> match read_float s with Some f -> Float f | None -> None_), TOpt TFloat
  | "wrap64" -> (match pos with [ a ] -> op1 (fun v -> Int (Big.wrap64 (tob v))) (check env a TBig), TInt | _ -> bad ())
  | "trunc_div" -> ints2 (fun a b -> if b = 0L then dz () else if b = -1L then Int (sub64 0L a) else Int (Int64.div a b))
                     (fun a b -> if Big.is_zero b then dz () else fst (Big.tdivmod a b))
  | "trunc_mod" -> ints2 (fun a b -> if b = 0L then dz () else if b = -1L then Int 0L else Int (Int64.rem a b))
                     (fun a b -> if Big.is_zero b then dz () else snd (Big.tdivmod a b))
  | "gcd" -> ints2 (fun a b -> of_big (Big.gcd (Big.of_int64 a) (Big.of_int64 b))) Big.gcd
  | "isqrt" -> (match pos with [ a ] -> let x, t = ex a in
                  let f b = if b.Big.neg then fail "isqrt of a negative number" else Big.isqrt b in
                  (match t with TInt -> op1 (fun v -> of_big (f (tob v))) x | TBig -> op1 (fun v -> Big (f (tob v))) x | _ -> bad ()), t | _ -> bad ())
  | "log2" -> math (fun x -> if x <= 0. then nan else Float.log2 x) | "log10" -> math (fun x -> if x <= 0. then nan else log10 x)
  | "asin" -> math asin | "acos" -> math acos | "atan" -> math atan
  | "sqrt" -> math sqrt | "sin" -> math sin | "cos" -> math cos | "tan" -> math tan | "exp" -> math exp
  | "log" -> let l1 a = let x, t = ex a in (match t with TInt | TBig | TFloat -> op1 log_ x | _ -> bad ()) in
    (match pos with [ a ] -> l1 a, TFloat
                  | [ a; b ] -> let a = l1 a in op2 (fun x y -> if tof y = 0. then dz () else Float (tof x /. tof y)) a (l1 b), TFloat | _ -> bad ())
  | "atan2" -> (match pos with [ a; b ] -> let a = flo a in op2 (fun a b -> Float (Float.atan2 (tof a) (tof b))) a (flo b), TFloat | _ -> bad ())
  | "fma" -> (match pos with [ a; b; c ] -> let a = flo a in let b = flo b in app (fun v -> Float (Float.fma (tof v.(0)) (tof v.(1)) (tof v.(2)))) [ a; b; flo c ], TFloat | _ -> bad ())
  | "heappush" -> (match pos with [ h; e ] -> let x, t = ex h in
                     (match t with TList c when unclear t -> refine env h t (TList (better c (snd (ex e)))) | _ -> ());
                     (match t with TList el -> need_order ln el; op2 (fun h v -> heappush (tol h) v; Unit) x (check env e el), TUnit | _ -> bad ()) | _ -> bad ())
  | "heappop" -> (match pos with [ h ] -> let x, t = ex h in
                    (match t with TList el -> need_order ln el; op1 (fun h -> heappop (tol h)) x, el | _ -> bad ()) | _ -> bad ())
  (* input, files *)
  | "read_all" -> if pos <> [] then bad (); Op ((fun _ -> Str (In_channel.input_all stdin)), [||]), TStr
  (* UNCLEAR 39: \r\n and \r are line ends too *)
  | "read_lines" -> if pos <> [] then bad ();
    Op ((fun _ -> let s = In_channel.input_all stdin in
          let s = String.concat "\n" (split_sep (String.concat "\n" (split_sep s "\r\n" (-1))) "\r" (-1)) in
          let l = String.split_on_char '\n' s in
          let l = match List.rev l with "" :: r -> List.rev r | _ -> l in of_l (List.map (fun s -> Str (chomp s)) l)), [||]), TList TStr
  | "read_line" -> if pos <> [] then bad ();
    Op ((fun _ -> match In_channel.input_line stdin with Some s -> Str (chomp s) | None -> None_), [||]), TOpt TStr
  | "read_file" -> str1 (fun p -> sysfail (fun () -> Str (In_channel.with_open_bin p In_channel.input_all))), TStr
  | "write_file" | "append_file" -> (match pos with
      | [ p; t ] -> let p = check env p TStr in
        op2 (fun p t -> sysfail (fun () -> Out_channel.with_open_gen [ Open_wronly; Open_creat; Open_binary; (if n = "write_file" then Open_trunc else Open_append) ] 0o644 (tos p)
                                    (fun c -> output_string c (tos t))); Unit) p (check env t TStr), TUnit | _ -> bad ())
  | "file_exists" -> str1 (fun p -> Bool (Sys.file_exists p)), TBool
  | "is_dir" -> str1 (fun p -> Bool (Sys.file_exists p && Sys.is_directory p)), TBool
  (* UNCLEAR 48: names sorted; make_dir makes the folders above too and accepts one that exists *)
  | "list_dir" -> str1 (fun p -> sysfail (fun () -> let a = Sys.readdir p in Array.sort compare a; mklist (Array.map (fun s -> Str s) a))), TList TStr
  | "make_dir" -> str1 (fun p -> sysfail (fun () ->
      let rec mk p = if p <> "" && not (Sys.file_exists p) then (mk (Filename.dirname p); Sys.mkdir p 0o755) in mk p); Unit), TUnit
  | "remove_file" -> str1 (fun p -> sysfail (fun () -> Sys.remove p); Unit), TUnit
  | "make_executable" -> str1 (fun p -> sysfail (fun () -> Unix.chmod p ((Unix.stat p).Unix.st_perm lor 0o111)); Unit), TUnit
  | "args" -> if pos <> [] then bad (); Op ((fun _ -> of_l (List.map (fun s -> Str s) !program_args)), [||]), TList TStr
  | "env" -> str1 (fun s -> match Sys.getenv_opt s with Some v when v <> "" -> Str v | _ -> None_), TOpt TStr
  (* JSON *)
  | "parse_json" -> (match hint, pos with
      | Some t, [ a ] when not (unclear t) && t <> TUnit -> jsonable ln t; op1 (fun s -> decode "value" t (json_read (tos s))) (check env a TStr), t
      | _, [ _ ] -> refuse ln "parse_json needs an expected type" | _ -> bad ())
  | "to_json" -> allow [ "indent" ];
    (match pos with
     | [ a ] -> let x, t = ex a in jsonable ln t;
       (match named "indent" with
        | None -> op1 (fun v -> Str (to_json None v)) x | Some i -> op2 (fun v i -> Str (to_json (Some (max 0 (toint i))) v)) x (check env i TInt)), TStr
     | _ -> bad ())
  (* helpers that need no service *)
  | "sha256" -> str1 (fun s -> Str (sha256 s)), TStr
  | "hash_password" -> str1 (fun s -> let salt = string_of_int (Random.bits ()) in Str (salt ^ "$" ^ sha256 (salt ^ s))), TStr
  | "check_password" -> (match pos with
      | [ p; h ] -> let p = check env p TStr in
        op2 (fun p h -> match h with Str h -> (match String.index_opt h '$' with
            | Some i -> let salt = String.sub h 0 i in Bool (h = salt ^ "$" ^ sha256 (salt ^ tos p)) | None -> Bool false) | _ -> Bool false) p (check env h (TOpt TStr)), TBool
      | _ -> bad ())
  | "random_token" -> allow [ "length" ];
    let l = match pos, named "length" with [], None -> Const (Int 32L) | [ a ], None | [], Some a -> check env a TInt | _ -> bad () in
    op1 (fun v -> Str (String.init (max 0 (toint v)) (fun _ -> "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789".[Random.int 62]))) l, TStr
  | "now_ms" -> if pos <> [] then bad (); Op ((fun _ -> Int (Int64.of_float (Unix.gettimeofday () *. 1000.))), [||]), TInt
  | "now" -> if pos <> [] then bad (); Op ((fun _ -> Int (Int64.of_float (Unix.time ()))), [||]), TInt
  | "iso_time" -> int1 (fun v -> Str (iso_time (toi v))), TStr
  | "today" -> if pos <> [] then bad (); Op ((fun _ -> Str (String.sub (iso_time (Int64.of_float (Unix.time ()))) 0 10)), [||]), TStr
  | "add_days" -> (match pos with [ d; k ] -> let d = check env d TStr in
                     op2 (fun d k -> let z, _, rest = date (tos d) in let k = toint k in
                           if abs k > 4_000_000 then fail "the date is out of range"; Str (date_text (z + k) ^ rest)) d (check env k TInt), TStr | _ -> bad ())
  | "days_between" -> (match pos with [ a; b ] -> let a = check env a TStr in
                         op2 (fun a b -> let x, _, _ = date (tos a) in let y, _, _ = date (tos b) in i_of (y - x)) a (check env b TStr), TInt | _ -> bad ())
  | "weekday" -> str1 (fun s -> let z, _, _ = date s in i_of (((z + 3) mod 7 + 7) mod 7)), TInt
  | "unix_time" -> str1 (fun s -> let z, t, _ = date s in i_of (z * 86400 + t)), TInt
  | "csv_rows" -> str1 csv_rows, TList (TList TStr)
  | "csv_text" -> (match pos with [ a ] -> let x, t = ex a in
                     (match t with TList (TList u) -> printable ln u | TList TUnk -> () | _ -> refuse ln "csv_text needs rows"); op1 (fun v -> Str (csv_text (tol v))) x, TStr | _ -> bad ())
  | "quote_url" -> str1 (fun s -> Str (quote_url s)), TStr
  | "base64_encode" | "base64_decode" -> allow [ "url" ];
    let pos, args = match pos with [ a; u ] -> [ a ], (Some "url", u) :: args | _ -> pos, args in
    let named k = List.assoc_opt (Some k) args in
    (match pos with [ a ] -> let a = check env a TStr in
       let u = match named "url" with Some u -> check env u TBool | None -> Const (Bool false) in
       op2 (fun s u -> Str ((if n = "base64_encode" then base64_encode else base64_decode) (tobool u) (tos s))) a u, TStr | _ -> bad ())
  | _ when List.mem n web_fns -> unsupported ln "%s" n
  | _ -> refuse ln "unknown function %s" n
