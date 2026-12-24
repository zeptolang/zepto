(* Types, values, printing, formats, texts. *)
exception Fail of string            (* what try/catch catches *)
exception Exit_now of int
let fail fmt = Printf.ksprintf (fun s -> raise (Fail s)) fmt

type ty =
  | TInt | TBig | TFloat | TBool | TStr | THtml | TUnit
  | TNever                              (* fail, exit: no value at all *)
  | TNone | TUnk                        (* the literal none; element of an empty [] or {} *)
  | TList of ty | TMap of ty * ty | TSet of ty | TTuple of ty list | TOpt of ty
  | TFn of ty list * ty
  | TStruct of sinfo | TEnum of einfo
  | TRuled of ty * Ast.rule
and sinfo = { sname : string; mutable fields : field array }
and field = { fn : string; fty : ty; fraw : ty; fdef : (unit -> value) option; needs : bool }
and einfo = { ename : string; mutable variants : (string * (string * ty) array) array; json : bool }
and key = KI of int64 | KF of float | KB of bool | KS of string | KE of int | KT of key list
and value =
  | Unit | None_ | Int of int64 | Big of Big.t | Float of float | Bool of bool | Str of string | Html of string
  | List of vlist | Map of omap | Set of omap | Tuple of value array
  | Struct of sinfo * value array | Enum of einfo * int * value array
  | Fn of (value array -> value)
and vlist = { mutable a : value array; mutable off : int; mutable n : int }
and omap = {
  mutable tbl : (key, int) Hashtbl.t; mutable ks : value array; mutable vs : value array;
  mutable live : bool array; mutable used : int; mutable cnt : int }

let rec strip = function
  | TRuled (t, _) -> strip t
  | TList t -> TList (strip t) | TMap (k, v) -> TMap (strip k, strip v) | TSet t -> TSet (strip t)
  | TTuple l -> TTuple (List.map strip l) | TOpt t -> TOpt (strip t)
  | TFn (a, r) -> TFn (List.map strip a, strip r)
  | t -> t
let rec same a b = match a, b with
  | TList a, TList b | TSet a, TSet b | TOpt a, TOpt b -> same a b
  | TMap (a, b), TMap (c, d) -> same a c && same b d
  | TTuple a, TTuple b -> List.length a = List.length b && List.for_all2 same a b
  | TFn (a, r), TFn (b, s) -> List.length a = List.length b && List.for_all2 same a b && same r s
  | TStruct a, TStruct b -> a == b | TEnum a, TEnum b -> a == b
  | (TInt|TBig|TFloat|TBool|TStr|THtml|TUnit|TNever|TNone|TUnk), (TInt|TBig|TFloat|TBool|TStr|THtml|TUnit|TNever|TNone|TUnk) -> a = b
  | _ -> false
let rec tname = function
  | TInt -> "int" | TBig -> "big" | TFloat -> "float" | TBool -> "bool" | TStr -> "str" | THtml -> "Html"
  | TUnit -> "nothing" | TNever -> "never" | TNone -> "none" | TUnk -> "?"
  | TList t -> "[" ^ tname t ^ "]" | TMap (k, v) -> "{" ^ tname k ^ ": " ^ tname v ^ "}"
  | TSet t -> "{" ^ tname t ^ "}" | TTuple l -> "(" ^ String.concat ", " (List.map tname l) ^ ")"
  | TOpt t -> tname t ^ "?" | TFn (a, r) -> "fn(" ^ String.concat ", " (List.map tname a) ^ ") -> " ^ tname r
  | TStruct s -> s.sname | TEnum e -> e.ename | TRuled (t, _) -> tname t

(* ---- lists; the front may move, so that pop(0) is cheap ---- *)
let mklist a = List { a; off = 0; n = Array.length a }
let of_l l = mklist (Array.of_list l)
let lget l i = l.a.(l.off + i)
let larr l = Array.sub l.a l.off l.n
let push l v =
  if l.off + l.n >= Array.length l.a then begin
    let b = Array.make (2 * l.n + 4) Unit in
    Array.blit l.a l.off b 0 l.n; l.a <- b; l.off <- 0
  end;
  l.a.(l.off + l.n) <- v; l.n <- l.n + 1
let lset_all l a = l.a <- a; l.off <- 0; l.n <- Array.length a

(* ---- maps and sets in insertion order ---- *)
let rec key = function
  | Int i -> KI i | Float f -> KF (if f = 0. then 0. else f) | Bool b -> KB b | Str s -> KS s
  | Enum (_, i, _) -> KE i | Tuple a -> KT (List.map key (Array.to_list a))
  | _ -> failwith "key"
let mnew () = { tbl = Hashtbl.create 8; ks = [||]; vs = [||]; live = [||]; used = 0; cnt = 0 }
let mfind m k = Hashtbl.find_opt m.tbl (key k)
let mget m k = match mfind m k with Some i -> Some m.vs.(i) | None -> None
let mcompact m cap =
  let ks = Array.make cap Unit and vs = Array.make cap Unit and live = Array.make cap false in
  let j = ref 0 in
  let t = Hashtbl.create (2 * m.cnt + 8) in
  for i = 0 to m.used - 1 do
    if m.live.(i) then begin
      ks.(!j) <- m.ks.(i); vs.(!j) <- m.vs.(i); live.(!j) <- true;
      Hashtbl.replace t (key m.ks.(i)) !j; incr j end
  done;
  m.ks <- ks; m.vs <- vs; m.live <- live; m.used <- !j; m.tbl <- t
let mset m k v = match mfind m k with
  | Some i -> m.vs.(i) <- v
  | None ->
    if m.used >= Array.length m.ks then mcompact m (2 * m.cnt + 4);
    let i = m.used in
    m.ks.(i) <- k; m.vs.(i) <- v; m.live.(i) <- true;
    Hashtbl.replace m.tbl (key k) i; m.used <- i + 1; m.cnt <- m.cnt + 1
let mdel m k = match mfind m k with
  | Some i -> m.live.(i) <- false; m.ks.(i) <- Unit; m.vs.(i) <- Unit;
    Hashtbl.remove m.tbl (key k); m.cnt <- m.cnt - 1; true
  | None -> false
let miter f m = for i = 0 to m.used - 1 do if m.live.(i) then f m.ks.(i) m.vs.(i) done
let mclear m = m.tbl <- Hashtbl.create 8; m.ks <- [||]; m.vs <- [||]; m.live <- [||]; m.used <- 0; m.cnt <- 0
let mcopy m = let r = mnew () in miter (mset r) m; r
let mkeys m = let l = ref [] in miter (fun k _ -> l := k :: !l) m; List.rev !l
let mvals m = let l = ref [] in miter (fun _ v -> l := v :: !l) m; List.rev !l

(* ---- comparing ---- *)
let rec eq a b = match a, b with
  | Int a, Int b -> Int64.equal a b | Big a, Big b -> Big.equal a b | Float a, Float b -> a = b
  | Bool a, Bool b -> a = b | Str a, Str b -> String.equal a b | Html a, Html b -> String.equal a b
  | None_, None_ -> true
  | List a, List b -> a == b && a.n = 0 || (a.n = b.n && (let r = ref true and i = ref 0 in
      while !r && !i < a.n do r := !i < b.n && eq (lget a !i) (lget b !i); incr i done; !r))
  | Tuple a, Tuple b -> Array.for_all2 eq a b
  | Map a, Map b -> a.cnt = b.cnt &&
    (try miter (fun k v -> match mget b k with Some w when eq v w -> () | _ -> raise Exit) a; true with Exit -> false)
  | Set a, Set b -> a.cnt = b.cnt && List.for_all (fun k -> mfind b k <> None) (mkeys a)
  | Struct (_, a), Struct (_, b) -> a == b
  | Enum (_, i, a), Enum (_, j, b) -> i = j && Array.for_all2 eq a b
  | _ -> false
let rec lt a b = match a, b with
  | Int a, Int b -> Int64.compare a b < 0 | Big a, Big b -> Big.compare a b < 0 | Float a, Float b -> a < b
  | Bool a, Bool b -> (not a) && b | Str a, Str b -> String.compare a b < 0
  | List a, List b -> lt_arr (larr a) (larr b)
  | Tuple a, Tuple b -> lt_arr a b
  | _ -> failwith "lt"
and lt_arr a b =
  let la = Array.length a and lb = Array.length b in
  let rec go i = if i >= la || i >= lb then la < lb
    else if eq a.(i) b.(i) then go (i + 1) else lt a.(i) b.(i) in go 0
let rec le a b = match a, b with
  | Float a, Float b -> a <= b
  | (List _, List _) | (Tuple _, Tuple _) ->
    let arr = function List l -> larr l | Tuple a -> a | _ -> [||] in
    let a = arr a and b = arr b in
    let la = Array.length a and lb = Array.length b in
    let rec go i = if i >= la || i >= lb then la <= lb
      else if eq a.(i) b.(i) then go (i + 1) else le a.(i) b.(i) in go 0
  | _ -> not (lt b a)
let order a b = if lt a b then -1 else if lt b a then 1 else 0

(* ---- whole characters; a byte that is no UTF-8 counts as one character (UNCLEAR 5) ---- *)
let chars s =
  let n = String.length s in
  let rec go i acc = if i >= n then List.rev acc else
      let d = String.get_utf_8_uchar s i in
      let l = if Uchar.utf_decode_is_valid d then Uchar.utf_decode_length d else 1 in
      go (i + l) (String.sub s i l :: acc) in
  go 0 []
let nchars s =
  let n = String.length s in
  let rec go i k = if i >= n then k else
      let d = String.get_utf_8_uchar s i in
      go (i + if Uchar.utf_decode_is_valid d then Uchar.utf_decode_length d else 1) (k + 1) in
  go 0 0
let code c = if c = "" then None else let d = String.get_utf_8_uchar c 0 in
  if c <> "" && Uchar.utf_decode_is_valid d then Some (Uchar.to_int (Uchar.utf_decode_uchar d)) else None

(* ---- printing ---- *)
(* shortest digits that read back the same: digits and exponent d.ddd * 10^x *)
let shortest f =
  let rec go p =
    let s = Printf.sprintf "%.*e" p f in
    if p >= 16 || float_of_string s = f then s
    else begin (* next to a power of two the neighbour above may read back though the nearest does not *)
      let e = String.index s 'e' in
      let d = String.concat "" (String.split_on_char '.' (String.sub s 0 e)) in
      let d' = Int64.to_string (Int64.succ (Int64.of_string d)) in
      let t = if p = 0 || String.length d' > String.length d then ""
        else String.sub d' 0 1 ^ "." ^ String.sub d' 1 p ^ String.sub s e (String.length s - e) in
      if t <> "" && float_of_string t = f then t else go (p + 1) end in
  let s = go 0 in
  let e = String.index s 'e' in
  let ds = String.concat "" (String.split_on_char '.' (String.sub s 0 e)) in
  ds, int_of_string (let x = String.sub s (e + 1) (String.length s - e - 1) in
                     if x.[0] = '+' then String.sub x 1 (String.length x - 1) else x)
let exp_str x = Printf.sprintf "e%c%02d" (if x < 0 then '-' else '+') (abs x)
let float_repr f =
  if Float.is_nan f then "nan" else if f = infinity then "inf" else if f = neg_infinity then "-inf"
  else if f = 0. then (if 1. /. f < 0. then "-0.0" else "0.0")
  else begin
    let ds, x = shortest (Float.abs f) in
    let n = String.length ds in
    let body =
      if x < -4 || x >= 16 then
        String.sub ds 0 1 ^ (if n > 1 then "." ^ String.sub ds 1 (n - 1) else "") ^ exp_str x
      else if x < 0 then "0." ^ String.make (-x - 1) '0' ^ ds
      else if n <= x + 1 then ds ^ String.make (x + 1 - n) '0' ^ ".0"
      else String.sub ds 0 (x + 1) ^ "." ^ String.sub ds (x + 1) (n - x - 1) in
    if f < 0. then "-" ^ body else body
  end
let unprintable c =
  c < 32 || (c >= 127 && c <= 160) || c = 0xAD || c = 0x1680 || (c >= 0x2000 && c <= 0x200F)
  || (c >= 0x2028 && c <= 0x202F) || (c >= 0x205F && c <= 0x206F) || c = 0x3000 || c = 0xFEFF
  || (c >= 0xE000 && c <= 0xF8FF) || (c >= 0xFFF0 && c <= 0xFFFB) || c land 0xFFFE = 0xFFFE || c >= 0xE0000
let str_repr s =
  let q = if String.contains s '\'' && not (String.contains s '"') then '"' else '\'' in
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b q;
  List.iter (fun c -> match c with
      | "\n" -> Buffer.add_string b "\\n" | "\t" -> Buffer.add_string b "\\t" | "\r" -> Buffer.add_string b "\\r"
      | "\\" -> Buffer.add_string b "\\\\"
      | _ when c = String.make 1 q -> Buffer.add_char b '\\'; Buffer.add_char b q
      | _ -> match code c with
        | None -> Printf.bprintf b "\\x%02x" (Char.code c.[0])
        | Some k when unprintable k ->
          if k < 256 then Printf.bprintf b "\\x%02x" k else if k < 65536 then Printf.bprintf b "\\u%04x" k
          else Printf.bprintf b "\\U%08x" k
        | Some _ -> Buffer.add_string b c) (chars s);
  Buffer.add_char b q; Buffer.contents b
let str_hook : (string, value -> string) Hashtbl.t = Hashtbl.create 8  (* UNCLEAR 51: a method str decides how a value is printed *)
let rec repr seen v = match v with
  | Str s -> str_repr s
  | List l -> if List.memq v seen || List.exists (function List m -> m == l | _ -> false) seen then "[...]"
    else "[" ^ String.concat ", " (List.map (repr (v :: seen)) (Array.to_list (larr l))) ^ "]"
  | Tuple a -> "(" ^ String.concat ", " (List.map (repr seen) (Array.to_list a)) ^ ")"
  | Map m -> if List.exists (function Map x -> x == m | _ -> false) seen then "{...}"
    else "{" ^ String.concat ", " (List.map2 (fun k x -> repr [] k ^ ": " ^ repr (v :: seen) x) (mkeys m) (mvals m)) ^ "}"
  | Set m -> if m.cnt = 0 then "set()" else "{" ^ String.concat ", " (List.map (repr []) (mkeys m)) ^ "}"
  (* UNCLEAR 6: structs like Python's dataclasses, enum values as they are written *)
  | Struct (s, a) -> if List.exists (function Struct (_, x) -> x == a | _ -> false) seen then "..."
    else s.sname ^ "(" ^ String.concat ", " (List.mapi (fun i x -> s.fields.(i).fn ^ "=" ^ repr (v :: seen) x) (Array.to_list a)) ^ ")"
  | Enum (e, i, a) -> fst e.variants.(i) ^
    (if a = [||] then "" else "(" ^ String.concat ", " (List.map (repr seen) (Array.to_list a)) ^ ")")
  | v -> text v
and text v = match v with
  | Unit -> "" | None_ -> "none" | Int i -> Int64.to_string i | Big b -> Big.to_string b
  | Float f -> float_repr f | Bool b -> string_of_bool b | Str s | Html s -> s
  | Fn _ -> "<function>"
  | Struct ({ sname = n }, _) | Enum ({ ename = n }, _, _) when Hashtbl.mem str_hook n -> Hashtbl.find str_hook n v
  | v -> repr [] v

(* ---- format rules of Python ---- *)
type spec = { fill : string; align : char; sign : char; zneg : bool; alt : bool; zero : bool; width : int;
              group : char; prec : int; kind : char }
let parse_spec s =
  let bad () = fail "bad format '%s'" s in
  let cs = Array.of_list (chars s) in
  let n = Array.length cs in
  let i = ref 0 in
  let is c = !i < n && cs.(!i) = c in
  let isal c = List.mem c [ "<"; ">"; "="; "^" ] in
  let fill, align =
    if n >= 2 && isal cs.(1) then (i := 2; cs.(0), cs.(1).[0])
    else if n >= 1 && isal cs.(0) then (i := 1; " ", cs.(0).[0]) else " ", '\000' in
  let explicit = !i > 0 in
  let sign = if is "+" || is "-" || is " " then (incr i; cs.(!i - 1).[0]) else '-' in
  let zneg = is "z" && (incr i; true) in
  let alt = is "#" && (incr i; true) in
  let zero = is "0" && (incr i; true) in
  let num () =
    let j = !i in
    let v = ref 0 in
    while !i < n && String.length cs.(!i) = 1 && cs.(!i).[0] >= '0' && cs.(!i).[0] <= '9' do
      v := !v * 10 + Char.code cs.(!i).[0] - 48; if !v > 100_000_000 then bad (); incr i done;
    if !i = j then -1 else !v in
  let width = num () in
  let group = if is "," || is "_" then (incr i; cs.(!i - 1).[0]) else '\000' in
  let prec = if is "." then (incr i; let p = num () in if p < 0 then bad () else p) else -1 in
  let kind = if !i < n && String.length cs.(!i) = 1 then (incr i; cs.(!i - 1).[0]) else '\000' in
  if !i < n then bad ();
  let fill = if zero && not (explicit && fill <> " ") && not (explicit && n >= 2 && isal cs.(1)) then "0" else fill in
  let align = if align = '\000' && zero then '=' else align in
  { fill; align; sign; zneg; alt; zero; width = max width 0; group; prec; kind }
let repeat s k = if k <= 0 then "" else String.concat "" (List.init k (fun _ -> s))
(* UNCLEAR 7: widths count characters *)
let pad sp dflt pre body =
  let miss = sp.width - nchars pre - nchars body in
  if miss <= 0 then pre ^ body else
    match if sp.align = '\000' then dflt else sp.align with
    | '<' -> pre ^ body ^ repeat sp.fill miss
    | '^' -> repeat sp.fill (miss / 2) ^ pre ^ body ^ repeat sp.fill (miss - miss / 2)
    | '=' -> pre ^ repeat sp.fill miss ^ body
    | _ -> repeat sp.fill miss ^ pre ^ body
let grouped sep every ds =
  let n = String.length ds in
  let b = Buffer.create (n * 2) in
  String.iteri (fun i c -> if i > 0 && (n - i) mod every = 0 then Buffer.add_char b sep; Buffer.add_char b c) ds;
  Buffer.contents b
(* digits before the point with separators, filled with zeros up to the width where asked *)
let finish sp neg prefix ip rest every =
  let pre = (if neg then "-" else if sp.sign = '-' then "" else String.make 1 sp.sign) ^ prefix in
  let ip =
    if sp.group = '\000' then ip
    else if sp.fill = "0" && sp.align = '=' then begin
      let want = sp.width - String.length pre - String.length rest in
      let d = ref ip in
      while String.length (grouped sp.group every !d) < want do d := "0" ^ !d done;
      grouped sp.group every !d
    end else grouped sp.group every ip in
  pad sp '>' pre (ip ^ rest)
let fmt_float sp f =
  let k = if sp.kind = 'n' then 'g' else sp.kind in
  if not (String.contains "\000eEfFgG%" k) then fail "unknown format code '%c' for float" sp.kind;
  if sp.kind = 'n' && sp.group <> '\000' then fail "cannot specify '%c' with 'n'" sp.group;
  let neg = Float.sign_bit f && not (Float.is_nan f) in
  let a = Float.abs f in
  let up = k = 'E' || k = 'F' || k = 'G' in
  let s =
    if Float.is_nan a then "nan" ^ (if k = '%' then "%" else "")
    else if a = infinity then "inf" ^ (if k = '%' then "%" else "")
    else
      let g p alt =
        let p = if p = 0 then 1 else p in
        let s = Printf.sprintf "%.*e" (p - 1) a in
        let e = String.index s 'e' in
        let x = int_of_string (let t = String.sub s (e+1) (String.length s - e - 1) in if t.[0] = '+' then String.sub t 1 (String.length t - 1) else t) in
        let trimz s = if alt || not (String.contains s '.') then s else begin
            let n = ref (String.length s) in
            while s.[!n - 1] = '0' do decr n done;
            if s.[!n - 1] = '.' then decr n; String.sub s 0 !n end in
        let dot s = if alt && not (String.contains s '.') then s ^ "." else s in
        x, (fun lim -> if x < -4 || x >= lim then trimz (dot (String.sub s 0 e)) ^ exp_str x
             else trimz (dot (Printf.sprintf "%.*f" (max 0 (p - 1 - x)) a))) in
      let p = if sp.prec < 0 then 6 else sp.prec in
      match Char.lowercase_ascii k with
      | 'f' -> let s = Printf.sprintf "%.*f" p a in if sp.alt && p = 0 then s ^ "." else s
      | '%' -> Printf.sprintf "%.*f%s%%" p (a *. 100.) (if sp.alt && p = 0 then "." else "")
      | 'e' -> let s = Printf.sprintf "%.*e" p a in
        if sp.alt && p = 0 then String.sub s 0 1 ^ "." ^ String.sub s 1 (String.length s - 1) else s
      | 'g' -> let p1 = if p = 0 then 1 else p in snd (g p sp.alt) p1
      | _ -> (* no letter: as str, or like g with at least one digit after the point *)
        if sp.prec < 0 then (let s = float_repr a in
          match String.index_opt s 'e' with
          | Some i when sp.alt && not (String.contains s '.') -> String.sub s 0 i ^ "." ^ String.sub s i (String.length s - i)
          | _ -> s)
        else let p1 = if sp.prec = 0 then 1 else sp.prec in
          let x, r = g sp.prec sp.alt in
          let s = r (p1 - 1) in
          if String.contains s 'e' || String.contains s '.' then s else s ^ ".0" in
  let s = if up then String.uppercase_ascii s else s in
  let neg = neg && not (sp.zneg && String.for_all (fun c -> not (c >= '1' && c <= '9')) s) in
  let n = String.length s in
  let j = ref 0 in
  while !j < n && s.[!j] >= '0' && s.[!j] <= '9' do incr j done;
  if !j = 0 then pad sp '>' (if neg then "-" else if sp.sign = '-' then "" else String.make 1 sp.sign) s
  else finish sp neg "" (String.sub s 0 !j) (String.sub s !j (n - !j)) 3
let fmt_big sp (v : Big.t) =
  match sp.kind with
  | '\000' | 'd' | 'n' | 'b' | 'o' | 'x' | 'X' ->
    if sp.prec >= 0 then fail "precision not allowed for a whole number";
    let a = Big.abs v in
    let base, pre = match sp.kind with 'b' -> 2, "0b" | 'o' -> 8, "0o" | 'x' -> 16, "0x" | 'X' -> 16, "0X" | _ -> 10, "" in
    if sp.group = ',' && base <> 10 then fail "cannot specify ',' with '%c'" sp.kind;
    let ds = Big.to_string_base a base Big.lower in
    let ds = if sp.kind = 'X' then String.uppercase_ascii ds else ds in
    finish sp v.neg (if sp.alt then pre else "") ds "" (if base = 10 then 3 else 4)
  | 'c' ->
    if sp.sign <> '-' then fail "sign not allowed with 'c'";
    (match Big.to_int64 v with
     | Some i when Int64.compare i 0L >= 0 && Int64.compare i 0x10FFFFL <= 0 && Uchar.is_valid (Int64.to_int i) ->
       pad sp '<' "" (Lexer.utf8 (Int64.to_int i))
     | _ -> fail "code point out of range")
  | _ ->
    let f = Big.to_float v in
    if Float.is_integer f then fmt_float sp f else fail "number too large for a float"
let format spec v =
  let sp = parse_spec spec in
  match v with
  | Int i -> fmt_big sp (Big.of_int64 i)
  | Big b -> fmt_big sp b
  | Float f -> fmt_float sp f
  (* UNCLEAR 8: the word true or false is padded; in Python it is the number 0 or 1 *)
  | Bool b ->
    if not (sp.kind = 's' || sp.kind = '\000') || sp.sign <> '-' || sp.alt || sp.group <> '\000' then fail "format not allowed for bool";
    pad (if sp.align = '=' then { sp with align = '<' } else sp) '<' "" (string_of_bool b)
  | Str s | Html s ->
    if not (sp.kind = 's' || sp.kind = '\000') then fail "unknown format code '%c' for str" sp.kind;
    if sp.align = '=' && not sp.zero || sp.sign <> '-' || sp.alt || sp.zneg || sp.group <> '\000' then fail "format not allowed for str";
    let sp = if sp.align = '=' then { sp with align = '<' } else sp in
    let s = if sp.prec < 0 then s else String.concat "" (List.filteri (fun i _ -> i < sp.prec) (chars s)) in
    pad sp '<' "" s
  | v -> if spec = "" then text v else fail "this value takes no format"

(* ---- texts ---- *)
let is_space_code c = (c >= 9 && c <= 13) || (c >= 28 && c <= 32) || c = 0x85 || c = 0xA0 || c = 0x1680
  || (c >= 0x2000 && c <= 0x200A) || c = 0x2028 || c = 0x2029 || c = 0x202F || c = 0x205F || c = 0x3000
let is_sp c = match code c with Some k -> is_space_code k | None -> false
let strip_with f left right s =
  let a = Array.of_list (chars s) in
  let i = ref 0 and j = ref (Array.length a) in
  if left then while !i < !j && f a.(!i) do incr i done;
  if right then while !j > !i && f a.(!j - 1) do decr j done;
  String.concat "" (Array.to_list (Array.sub a !i (!j - !i)))
let find_from s sub i =
  let n = String.length s and m = String.length sub in
  let rec go i = if i + m > n then -1
    else if String.sub s i m = sub then i
    else if m = 0 then i else match String.index_from_opt s (i + 1) sub.[0] with
      | Some j -> go j | None -> -1 in
  if i > n then -1 else go i
let rfind_in s sub = (* last place, or -1 *)
  let m = String.length sub in
  let rec go i = if i < 0 then -1 else if String.sub s i m = sub then i else go (i - 1) in
  go (String.length s - m)
let split_ws s maxn =
  let a = Array.of_list (chars s) in
  let n = Array.length a in
  let rec skip i = if i < n && is_sp a.(i) then skip (i + 1) else i in
  let sub i j = String.concat "" (Array.to_list (Array.sub a i (j - i))) in
  let rec go i k acc =
    let i = skip i in
    if i >= n then List.rev acc
    else if k = 0 then List.rev (strip_with is_sp false true (sub i n) :: acc)
    else begin
      let j = ref i in while !j < n && not (is_sp a.(!j)) do incr j done;
      go !j (k - 1) (sub i !j :: acc) end in
  go 0 maxn []
let split_sep s sep maxn =
  if sep = "" then fail "empty separator (use list(s) for the characters)";
  let rec go i k acc =
    let j = if k = 0 then -1 else find_from s sep i in
    if j < 0 then List.rev (String.sub s i (String.length s - i) :: acc)
    else go (j + String.length sep) (k - 1) (String.sub s i (j - i) :: acc) in
  go 0 maxn []
let replace s a b maxn =
  if a = "" then begin
    let cs = chars s in
    let k = ref maxn in
    let ins () = if !k = 0 then "" else (decr k; b) in
    let r = List.concat_map (fun c -> let x = ins () in [ x; c ]) cs in
    String.concat "" r ^ ins ()
  end else String.concat b (split_sep s a maxn)
let splitlines keep s =
  let n = String.length s in
  let out = ref [] in
  let rec go st i =
    if i >= n then (if st < n then out := String.sub s st (n - st) :: !out)
    else
      let l = match s.[i] with
        | '\r' when i + 1 < n && s.[i+1] = '\n' -> 2
        | '\n' | '\r' | '\011' | '\012' | '\028' | '\029' | '\030' -> 1
        | '\xc2' when i + 1 < n && s.[i+1] = '\x85' -> 2
        | '\xe2' when i + 2 < n && s.[i+1] = '\x80' && (s.[i+2] = '\xa8' || s.[i+2] = '\xa9') -> 3
        | _ -> 0 in
      if l = 0 then go st (i + 1)
      else (out := String.sub s st (i - st + if keep then l else 0) :: !out; go (i + l) (i + l)) in
  go 0 0; List.rev !out
(* Capital letters beyond ASCII: Latin-1, Latin Extended-A, Greek and Cyrillic only (noted in STATE.md) *)
(* UNCLEAR 44: upper, lower, strip and split know Unicode, only the is... methods are ASCII *)
let up_code c =
  if (c >= 97 && c <= 122) || (c >= 0xE0 && c <= 0xFE && c <> 0xF7) then [ c - 32 ]
  else if c = 0xDF then [ 83; 83 ] else if c = 0xFF then [ 0x178 ] else if c = 0xB5 then [ 0x39C ]
  else if c = 0x131 then [ 73 ] else if c = 0x17F then [ 83 ] else if c = 0x149 then [ 0x2BC; 78 ]
  else if ((c >= 0x100 && c <= 0x137) || (c >= 0x14A && c <= 0x177)) && c land 1 = 1 then [ c - 1 ]
  else if ((c >= 0x139 && c <= 0x148) || (c >= 0x179 && c <= 0x17E)) && c land 1 = 0 then [ c - 1 ]
  else if c = 0x3AC then [ 0x386 ] else if c >= 0x3AD && c <= 0x3AF then [ c - 37 ]
  else if c = 0x3C2 then [ 0x3A3 ] else if c >= 0x3B1 && c <= 0x3CB then [ c - 32 ]
  else if c = 0x3CC then [ 0x38C ] else if c = 0x3CD || c = 0x3CE then [ c - 63 ]
  else if c >= 0x430 && c <= 0x44F then [ c - 32 ] else if c >= 0x450 && c <= 0x45F then [ c - 80 ]
  else if ((c >= 0x460 && c <= 0x481) || (c >= 0x48A && c <= 0x4BF) || (c >= 0x4D0 && c <= 0x52F)) && c land 1 = 1 then [ c - 1 ]
  else [ c ]
let low_code c =
  if (c >= 65 && c <= 90) || (c >= 0xC0 && c <= 0xDE && c <> 0xD7) then [ c + 32 ]
  else if c = 0x130 then [ 0x69; 0x307 ] else if c = 0x178 then [ 0xFF ]
  else if ((c >= 0x100 && c <= 0x137) || (c >= 0x14A && c <= 0x177)) && c land 1 = 0 then [ c + 1 ]
  else if ((c >= 0x139 && c <= 0x148) || (c >= 0x179 && c <= 0x17E)) && c land 1 = 1 then [ c + 1 ]
  else if c = 0x386 then [ 0x3AC ] else if c >= 0x388 && c <= 0x38A then [ c + 37 ]
  else if c = 0x38C then [ 0x3CC ] else if c = 0x38E || c = 0x38F then [ c + 63 ]
  else if c >= 0x391 && c <= 0x3AB && c <> 0x3A2 then [ c + 32 ]
  else if c >= 0x410 && c <= 0x42F then [ c + 32 ] else if c >= 0x400 && c <= 0x40F then [ c + 80 ]
  else if ((c >= 0x460 && c <= 0x481) || (c >= 0x48A && c <= 0x4BF) || (c >= 0x4D0 && c <= 0x52F)) && c land 1 = 0 then [ c + 1 ]
  else [ c ]
let recase f s = String.concat "" (List.map (fun c -> match code c with
    | Some k -> String.concat "" (List.map Lexer.utf8 (f k)) | None -> c) (chars s))
let is_all f s = s <> "" && String.for_all f s
let digit c = c >= '0' && c <= '9'
let lowc c = c >= 'a' && c <= 'z'
let upc c = c >= 'A' && c <= 'Z'

(* reading numbers as Python does *)
let read_big ?(b = 10) s0 =
  let s = strip_with is_sp true true s0 in
  let n = String.length s in
  let neg = n > 0 && s.[0] = '-' in
  let i = if n > 0 && (s.[0] = '-' || s.[0] = '+') then 1 else 0 in
  let pre c = i + 1 < n && s.[i] = '0' && Char.lowercase_ascii s.[i+1] = c in
  let b, i, auto = match b with
    | 16 when pre 'x' -> 16, i + 2, true | 2 when pre 'b' -> 2, i + 2, true | 8 when pre 'o' -> 8, i + 2, true
    | 0 -> if pre 'x' then 16, i + 2, true else if pre 'b' then 2, i + 2, true else if pre 'o' then 8, i + 2, true else 10, i, false
    | b -> b, i, false in
  let i = if auto && i < n && s.[i] = '_' then i + 1 else i in
  let t = String.sub s i (n - i) in
  let ok = ref (t <> "" && t.[0] <> '_' && t.[String.length t - 1] <> '_') in
  String.iteri (fun j c -> if c = '_' && j > 0 && t.[j-1] = '_' then ok := false) t;
  if not !ok then None else
    match Big.of_digits ~b (String.concat "" (String.split_on_char '_' t)) with
    | v -> Some (if neg then Big.neg v else v) | exception Invalid_argument _ -> None
let read_float s0 =
  let s = String.lowercase_ascii (strip_with is_sp true true s0) in
  let n = String.length s in
  let i = if n > 0 && (s.[0] = '-' || s.[0] = '+') then 1 else 0 in
  let t = String.sub s i (n - i) in
  let sg v = Some (if i = 1 && s.[0] = '-' then -. v else v) in
  match t with
  | "inf" | "infinity" -> sg infinity | "nan" -> sg nan
  | _ ->
    let m = String.length t in
    let digits j = let rec go k = if k < m && digit t.[k] then go (k + 1)
        else if k > j && k + 1 < m && t.[k] = '_' && digit t.[k+1] then go (k + 1) else k in go j in
    let a = digits 0 in
    let b, frac = if a < m && t.[a] = '.' then (let e = digits (a + 1) in e, e - a - 1) else a, 0 in
    if a = 0 && frac = 0 then None else
      let e = if b < m && t.[b] = 'e' then
          let k = if b + 1 < m && (t.[b+1] = '+' || t.[b+1] = '-') then b + 2 else b + 1 in
          let z = digits k in if z = k then -1 else z
        else b in
      if e <> m then None else sg (float_of_string (String.concat "" (String.split_on_char '_' t)))
