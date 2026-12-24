open Ast
type tok =
  | INT of int64 | BIG of string | FLOAT of float | STR of string
  | FSTR of bool * rpart list
  | NAME of string | KW of string | OP of string | NL | EOF
and rpart = RLit of string | RHole of string * int * rpart list option

let keywords = String.split_on_char ' '
  "fn struct enum let if elif else while for in match return break continue try catch and or not true false none"
let ops = [ "**="; "//="; "<<="; ">>="; "??="; "**"; "//"; "<<"; ">>"; "<="; ">="; "=="; "!="; "+="; "-="; "*=";
  "/="; "%="; "&="; "|="; "^="; "=>"; "->"; "??"; ".."; "+"; "-"; "*"; "/"; "%"; "<"; ">"; "="; "("; ")"; "[";
  "]"; "{"; "}"; ","; ":"; ";"; "."; "?"; "!"; "&"; "|"; "^"; "~" ]
(* UNCLEAR 1: "=", "+=" and "=>" carry a line on as well *)
let continues = function
  | OP ("+"|"-"|"*"|"/"|"//"|"%"|"**"|"=="|"!="|"<"|"<="|">"|">="|"&"|"|"|"^"|"<<"|">>"|"??"|","
    |"="|"=>"|"->"|"+="|"-="|"*="|"/="|"//="|"%="|"**="|"&="|"|="|"^="|"<<="|">>=") -> true
  | KW ("and"|"or"|"in") -> true
  | _ -> false

let is_id0 c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
let is_dig c = c >= '0' && c <= '9'
let is_id c = is_id0 c || is_dig c
let utf8 n =
  let b = Buffer.create 4 in Buffer.add_utf_8_uchar b (Uchar.of_int n); Buffer.contents b

(* UNCLEAR 27: a hole may hold any expression, also with the same quotes; no !r, no {x=} *)
(* end of a nested string or hole, for finding where an f-string's hole stops *)
let rec skip_str src ln i fmt =
  let n = String.length src in
  let q = src.[i] in
  let triple = i + 2 < n && src.[i+1] = q && src.[i+2] = q && q = '"' in
  let rec go j =
    if j >= n then refuse ln "string without end"
    else if src.[j] = '\\' then go (j + 2)
    else if triple then
      if j + 2 < n && src.[j] = q && src.[j+1] = q && src.[j+2] = q then j + 3
      else if fmt && src.[j] = '{' then hole j else go (j + 1)
    else if src.[j] = q then j + 1
    else if src.[j] = '\n' then refuse ln "string without end"
    else if fmt && src.[j] = '{' then hole j else go (j + 1)
  and hole j = if j + 1 < n && src.[j+1] = '{' then go (j + 2) else
    let k, _ = skip_hole src ln (j + 1) in
    if src.[k] = '}' then go (k + 1)
    else (* format part *)
      let rec sp k = if k >= n then refuse ln "string without end"
        else if src.[k] = '}' then go (k + 1)
        else if src.[k] = '{' then (let e, _ = skip_hole src ln (k + 1) in sp (e + 1)) else sp (k + 1) in
      sp (k + 1)
  in go (if triple then i + 3 else i + 1)
(* i is just after "{"; gives the place of the ":" or "}" that ends the expression *)
and skip_hole src ln i =
  let n = String.length src in
  let rec go j depth =
    if j >= n then refuse ln "hole in a string without end"
    else match src.[j] with
      | '"' | '\'' ->
        let fmt = j > 0 && ((src.[j-1] = 'f' && (j < 2 || not (is_id src.[j-2])))
          || (j >= 4 && String.sub src (j-4) 4 = "html")) in
        go (skip_str src ln j fmt) depth
      | '(' | '[' | '{' -> go (j + 1) (depth + 1)
      | ')' | ']' -> go (j + 1) (depth - 1)
      | '}' when depth = 0 -> j, ()
      | '}' -> go (j + 1) (depth - 1)
      | ':' when depth = 0 -> j, ()
      | _ -> go (j + 1) depth
  in go i 0

let tokenize ?(inner = false) ?(line = 1) src : (tok * int) array =
  let n = String.length src in
  let out = ref [] and ln = ref line and stack = ref (if inner then ['('] else []) in
  let last () = match !out with (t, _) :: _ -> t | [] -> NL in
  let push t = out := (t, !ln) :: !out in
  let peek i = if i < n then src.[i] else '\000' in
  let hexv s = try int_of_string ("0x" ^ s) with _ -> refuse !ln "bad escape" in
  let ishex c = is_dig c || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F') in
  let escape b i = (* i at the character after the backslash; gives the next place *)
    match peek i with
    | 'n' -> Buffer.add_char b '\n'; i + 1 | 't' -> Buffer.add_char b '\t'; i + 1
    | 'r' -> Buffer.add_char b '\r'; i + 1  (* UNCLEAR 2: the list in SPEC.md is not complete *)
    | 'a' -> Buffer.add_char b '\007'; i + 1 | 'b' -> Buffer.add_char b '\b'; i + 1
    | 'f' -> Buffer.add_char b '\012'; i + 1 | 'v' -> Buffer.add_char b '\011'; i + 1
    | '\\' -> Buffer.add_char b '\\'; i + 1 | '"' -> Buffer.add_char b '"'; i + 1
    | '\'' -> Buffer.add_char b '\''; i + 1 | '0' -> Buffer.add_char b '\000'; i + 1
    | 'x' when ishex (peek (i+1)) && ishex (peek (i+2)) ->
      (* UNCLEAR 3: a code point, as in Python *)
      Buffer.add_string b (utf8 (hexv (String.sub src (i+1) 2))); i + 3
    | 'u' when i + 4 < n && String.for_all ishex (String.sub src (i+1) 4) ->
      let v = hexv (String.sub src (i+1) 4) in
      if not (Uchar.is_valid v) then refuse !ln "bad code point";
      Buffer.add_string b (utf8 v); i + 5
    | 'u' when peek (i+1) = '{' ->
      let e = try String.index_from src i '}' with Not_found -> refuse !ln "bad escape" in
      let h = String.sub src (i+2) (e-i-2) in
      if h = "" || String.length h > 6 || not (String.for_all ishex h) then refuse !ln "bad escape";
      let v = hexv h in
      if not (Uchar.is_valid v) then refuse !ln "bad code point";
      Buffer.add_string b (utf8 v); e + 1
    | _ -> refuse !ln "unknown escape" in
  let ends q triple i = if triple then peek i = q && peek (i+1) = q && peek (i+2) = q else peek i = q in
  let str i = (* plain string, i at the quote *)
    let q = src.[i] in
    let triple = q = '"' && peek (i+1) = q && peek (i+2) = q in
    let b = Buffer.create 16 in
    let rec go i =
      if i >= n then refuse !ln "string without end"
      else if ends q triple i then i + (if triple then 3 else 1)
      else match src.[i] with
        | '\\' -> go (escape b (i + 1))
        | '\n' when not triple -> refuse !ln "string without end"
        | c -> if c = '\n' then incr ln; Buffer.add_char b c; go (i + 1) in
    let l0 = !ln in
    let e = go (i + if triple then 3 else 1) in
    out := (STR (Buffer.contents b), l0) :: !out; e in
  let fstr html i =
    let q = src.[i] in
    let triple = q = '"' && peek (i+1) = q && peek (i+2) = q in
    let l0 = !ln in
    let b = Buffer.create 16 and parts = ref [] in
    let flush () = if Buffer.length b > 0 then (parts := RLit (Buffer.contents b) :: !parts; Buffer.clear b) in
    let rec hole i = (* i after "{" *)
      let e, () = skip_hole src !ln i in
      let text = String.sub src i (e - i) in
      if String.trim text = "" then refuse !ln "empty hole";
      let l = !ln in
      String.iter (fun c -> if c = '\n' then incr ln) text;
      if src.[e] = '}' then e + 1, RHole (text, l, None)
      else begin
        let sb = Buffer.create 8 and sp = ref [] in
        let fl () = if Buffer.length sb > 0 then (sp := RLit (Buffer.contents sb) :: !sp; Buffer.clear sb) in
        let rec spec k =
          if k >= n || src.[k] = '\n' then refuse !ln "hole without end"
          else if src.[k] = '}' then k + 1
          else if src.[k] = '{' then (fl (); let e, h = hole (k + 1) in sp := h :: !sp; spec e)
          else (Buffer.add_char sb src.[k]; spec (k + 1)) in
        let e = spec (e + 1) in
        fl (); e, RHole (text, l, Some (List.rev !sp))
      end in
    let rec go i =
      if i >= n then refuse !ln "string without end"
      else if ends q triple i then i + (if triple then 3 else 1)
      else match src.[i] with
        | '\\' -> go (escape b (i + 1))
        | '\n' when not triple -> refuse !ln "string without end"
        | '{' when peek (i+1) = '{' -> Buffer.add_char b '{'; go (i + 2)
        | '}' when peek (i+1) = '}' -> Buffer.add_char b '}'; go (i + 2)
        | '}' -> refuse !ln "single } in an f-string"
        | '{' -> flush (); let e, h = hole (i + 1) in parts := h :: !parts; go e
        | c -> if c = '\n' then incr ln; Buffer.add_char b c; go (i + 1) in
    let e = go (i + if triple then 3 else 1) in
    flush ();
    out := (FSTR (html, List.rev !parts), l0) :: !out; e in
  let number i =
    let clean s = String.concat "" (String.split_on_char '_' s) in
    let digits ok i = (* digits with single underscores between them *)
      let rec go j = if ok (peek j) then go (j + 1)
        else if peek j = '_' && ok (peek (j+1)) then go (j + 1) else j in go i in
    let int_tok b s = match Big.to_int64 (Big.of_digits ~b s) with
      | Some v -> INT v | None -> BIG (Big.to_string (Big.of_digits ~b s)) in
    let based b ok = 
      let e = digits ok (i + 2) in
      if e = i + 2 then refuse !ln "bad number";
      push (int_tok b (clean (String.sub src (i+2) (e-i-2)))); e in
    let e = match peek i, peek (i+1) with
      | '0', ('x'|'X') -> based 16 ishex
      | '0', ('b'|'B') -> based 2 (fun c -> c = '0' || c = '1')
      | '0', ('o'|'O') -> based 8 (fun c -> c >= '0' && c <= '7')
      | _ ->
        let e = digits is_dig i in
        let e1 = if peek e = '.' && is_dig (peek (e+1)) then digits is_dig (e + 1) else e in
        let e2 = match peek e1 with
          | 'e' | 'E' ->
            let k = if peek (e1+1) = '+' || peek (e1+1) = '-' then e1 + 2 else e1 + 1 in
            if is_dig (peek k) then digits is_dig k else e1
          | _ -> e1 in
        let t = clean (String.sub src i (e2 - i)) in
        if e2 = e then begin
          if String.length t > 1 && t.[0] = '0' && String.exists (fun c -> c <> '0') t then refuse !ln "number with a leading zero";
          push (int_tok 10 t)
        end else push (FLOAT (float_of_string t));
        e2 in
    if is_id (peek e) then refuse !ln "bad number"; e in
  let rec go i =
    if i >= n then ()
    else match src.[i] with
      | ' ' | '\t' | '\r' -> go (i + 1)
      | '#' -> let e = try String.index_from src i '\n' with Not_found -> n in go e
      | '\n' ->
        (* what does the next line that is not empty start with? *)
        let rec next j = match peek j with
          | ' ' | '\t' | '\r' | '\n' when j < n -> next (j + 1)
          | '#' -> next (try String.index_from src j '\n' with Not_found -> n)
          | '/' when peek (j+1) = '/' -> next (try String.index_from src j '\n' with Not_found -> n)
          | _ -> j in
        let j = next i in
        let word w = let l = String.length w in
          j + l <= n && String.sub src j l = w && not (is_id (peek (j + l))) in
        let joined = (peek j = '.' && not (is_dig (peek (j+1)))) || word "and" || word "or"
          || (last () = OP "}" && (word "else" || word "elif" || word "catch")) in
        let inside = match !stack with ('(' | '[') :: _ -> true | _ -> false in
        if not (inside || joined || continues (last ()) || last () = NL) then push NL;
        incr ln; go (i + 1)
      | '"' | '\'' -> go (str i)
      | '/' when peek (i+1) = '/' && (match last () with
          | INT _ | BIG _ | FLOAT _ | STR _ | FSTR _ | NAME _ | KW ("true" | "false" | "none") | OP (")" | "]" | "}" | "!") -> false | _ -> true) ->
        let e = try String.index_from src i '\n' with Not_found -> n in go e
      | c when is_dig c && last () = OP "." -> (* parts of a tuple: p.1.0 *)
        let rec e j = if is_dig (peek j) then e (j + 1) else j in
        let e = e i in push (INT (Int64.of_string (String.sub src i (e - i)))); go e
      | c when is_dig c -> go (number i)
      | c when is_id0 c ->
        let rec e j = if is_id (peek j) then e (j + 1) else j in
        let e = e i in
        let w = String.sub src i (e - i) in
        if (w = "f" || w = "html") && (peek e = '"' || peek e = '\'') then go (fstr (w = "html") e)
        else (push (if List.mem w keywords then KW w else NAME w); go e)
      | _ ->
        (match List.find_opt (fun o -> let l = String.length o in i + l <= n && String.sub src i l = o) ops with
         | None -> refuse !ln "unknown character"
         | Some o ->
           (match o with
            | "(" | "[" | "{" -> stack := o.[0] :: !stack
            | ")" | "]" | "}" -> (match !stack with
                | a :: r when (a = '(' && o = ")") || (a = '[' && o = "]") || (a = '{' && o = "}") -> stack := r
                | _ -> refuse !ln "unexpected %s" o)
            | _ -> ());
           push (OP o); go (i + String.length o)) in
  go 0;
  if not inner && !stack <> [] then refuse !ln "bracket without end";
  push NL; push EOF;
  Array.of_list (List.rev !out)
