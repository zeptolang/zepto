(* What the operators and built-in functions do, on values. *)
open Value
let ov () = fail "integer overflow (use big for larger values)"
let nofit () = fail "the value does not fit in an int"
let dz () = fail "division by zero"
let of_big b = match Big.to_int64 b with Some i -> Int i | None -> nofit ()
let toi = function Int i -> i | _ -> failwith "toi"
let tob = function Big b -> b | Int i -> Big.of_int64 i | _ -> failwith "tob"
let tof = function Float f -> f | _ -> failwith "tof"
let tos = function Str s -> s | Html s -> s | _ -> failwith "tos"
let tol = function List l -> l | _ -> failwith "tol"
let tom = function Map m | Set m -> m | _ -> failwith "tom"
let tobool = function Bool b -> b | _ -> failwith "tobool"
let call f a = match f with Fn g -> g a | _ -> failwith "call"
(* a whole number used as a count or place; outside of OCaml's int it is only "very large" *)
let small i = if Int64.compare i 0x3fffffffffffffffL > 0 then max_int
  else if Int64.compare i (-0x3fffffffffffffffL) < 0 then min_int + 1 else Int64.to_int i
let toint v = small (toi v)
let i_of n = Int (Int64.of_int n)

let add64 a b = let r = Int64.add a b in
  if Int64.compare (Int64.logand (Int64.logxor a r) (Int64.logxor b r)) 0L < 0 then ov () else r
let sub64 a b = let r = Int64.sub a b in
  if Int64.compare (Int64.logand (Int64.logxor a b) (Int64.logxor a r)) 0L < 0 then ov () else r
let mul64 a b =
  if a = 0L || b = 0L then 0L
  else if (a = -1L && b = Int64.min_int) || (b = -1L && a = Int64.min_int) then ov ()
  else let r = Int64.mul a b in if Int64.div r b <> a then ov () else r
let fdiv64 a b = if b = 0L then dz () else if b = -1L then sub64 0L a
  else let q = Int64.div a b and r = Int64.rem a b in
    if r <> 0L && (Int64.compare r 0L < 0) <> (Int64.compare b 0L < 0) then Int64.pred q else q
let fmod64 a b = if b = 0L then dz () else if b = -1L then 0L
  else let r = Int64.rem a b in
    if r <> 0L && (Int64.compare r 0L < 0) <> (Int64.compare b 0L < 0) then Int64.add r b else r
let flt_divmod a b =
  if b = 0. then dz () else begin
    let m = Float.rem a b in
    let d = (a -. m) /. b in
    let m, d = if m <> 0. then (if (b < 0.) <> (m < 0.) then m +. b, d -. 1. else m, d) else Float.copy_sign 0. b, d in
    let q = if d <> 0. then (let f = Float.floor d in if d -. f > 0.5 then f +. 1. else f) else Float.copy_sign 0. (a /. b) in
    q, m end
let big_float b = let f = Big.to_float b in if Float.is_integer f then f else fail "number too large for a float"
(* UNCLEAR 9: the quotient of two whole numbers is the nearest float of the exact quotient, as in Python *)
let int_div a b = 
  if Big.is_zero b then dz () else
    let f = Big.true_div a b in if Float.is_integer f || Float.is_finite f then f else fail "number too large for a float"
let huge n = if n > 400_000_000 then fail "number too large" else n
let rec pow64 a n = if n = 0L then 1L else if n = 1L then a
  else if a = 0L || a = 1L then a else if a = -1L then (if Int64.rem n 2L = 0L then 1L else -1L)
  else begin
    let h = pow64 a (Int64.div n 2L) in
    let h2 = mul64 h h in if Int64.rem n 2L = 1L then mul64 h2 a else h2 end
let neg_exp () = fail "negative exponent for an integer power" (* UNCLEAR 10 *)
let big_pow a b =
  if b.Big.neg then neg_exp ()
  else if Big.is_zero b || Big.equal a Big.one then Big.one else if Big.is_zero a then a
  else if Big.equal (Big.abs a) Big.one then (if b.Big.m.(0) land 1 = 0 then Big.one else a)
  else match Big.to_int64 b with
    | Some n when Int64.compare n 400_000_000L < 0 -> ignore (huge (Big.nbits a * Int64.to_int n)); Big.pow a (Int64.to_int n)
    | _ -> fail "number too large"
let flt_pow a b =
  if a = 0. && b < 0. then fail "zero to a negative power";
  if a < 0. && Float.is_finite a && Float.is_finite b && not (Float.is_integer b) then fail "a negative number to a fractional power";
  let r = Float.pow a b in
  if Float.is_finite a && Float.is_finite b && not (Float.is_finite r) then fail "%s ** %s is too large for a float" (float_repr a) (float_repr b) else r

let arith op a b = match a, b with
  | Int a, Int b -> (match op with
      | "+" -> Int (add64 a b) | "-" -> Int (sub64 a b) | "*" -> Int (mul64 a b)
      | "//" -> Int (fdiv64 a b) | "%" -> Int (fmod64 a b)
      | "/" -> let lim v = Int64.compare (Int64.abs v) 0x20000000000000L <= 0 && v <> Int64.min_int in
        if b = 0L then dz ();
        if lim a && lim b then Float (Int64.to_float a /. Int64.to_float b)
        else Float (int_div (Big.of_int64 a) (Big.of_int64 b))
      | "**" -> if Int64.compare b 0L < 0 then neg_exp () else Int (pow64 a b)
      | "&" -> Int (Int64.logand a b) | "|" -> Int (Int64.logor a b) | "^" -> Int (Int64.logxor a b)
      | "<<" -> if Int64.compare b 0L < 0 then fail "negative shift count"
        else if a = 0L then Int 0L else if Int64.compare b 63L > 0 then ov ()
        else if b = 63L then (if a = -1L then Int Int64.min_int else ov ())
        else let r = Int64.shift_left a (Int64.to_int b) in
          if Int64.shift_right r (Int64.to_int b) = a then Int r else ov ()
      | ">>" -> if Int64.compare b 0L < 0 then fail "negative shift count"
        else Int (Int64.shift_right a (if Int64.compare b 63L > 0 then 63 else Int64.to_int b))
      | _ -> failwith op)
  | Big a, Big b -> (match op with
      | "+" -> Big (Big.add a b) | "-" -> Big (Big.sub a b) | "*" -> Big (Big.mul a b)
      | "//" -> if Big.is_zero b then dz (); Big (fst (Big.fdivmod a b))
      | "%" -> if Big.is_zero b then dz (); Big (snd (Big.fdivmod a b))
      | "/" -> Float (int_div a b) | "**" -> Big (big_pow a b)
      | "&" -> Big (Big.bitop (land) a b) | "|" -> Big (Big.bitop (lor) a b) | "^" -> Big (Big.bitop (lxor) a b)
      | "<<" | ">>" -> if b.Big.neg then fail "negative shift count";
        let n = match Big.to_int64 b with Some n -> small n | None -> max_int in
        if op = ">>" then Big (if n > Big.nbits a then (if a.Big.neg then Big.neg Big.one else Big.zero) else Big.shr a n)
        else if Big.is_zero a then Big a else Big (Big.shl a (huge n))
      | _ -> failwith op)
  | Float a, Float b -> (match op with
      | "+" -> Float (a +. b) | "-" -> Float (a -. b) | "*" -> Float (a *. b)
      | "/" -> if b = 0. then dz () else Float (a /. b)
      | "//" -> Float (fst (flt_divmod a b)) | "%" -> Float (snd (flt_divmod a b))
      | "**" -> Float (flt_pow a b) | _ -> failwith op)
  | Bool a, Bool b -> Bool (match op with "&" -> a && b | "|" -> a || b | _ -> a <> b)
  | _ -> failwith "arith"

let copy_list l = List { a = larr l; off = 0; n = l.n }
let concat a b = mklist (Array.append (larr a) (larr b))
let rep_list l n =
  if n <= 0 || l.n = 0 then mklist [||] else begin
    if n > 200_000_000 / l.n then fail "out of memory";
    let s = larr l in mklist (Array.init (n * l.n) (fun i -> s.(i mod l.n))) end
let rep_str s n = if n <= 0 || s = "" then Str "" else begin
    if n > 2_000_000_000 / String.length s then fail "out of memory";
    let l = String.length s in let b = Bytes.create (l * n) in
    for i = 0 to n - 1 do Bytes.blit_string s 0 b (i * l) l done; Str (Bytes.unsafe_to_string b) end
let set_op op a b =
  let r = mnew () in
  let put k _ = mset r k Unit in
  (match op with
   | "|" -> miter put a; miter put b
   | "&" -> miter (fun k v -> if mfind b k <> None then put k v) a
   | "-" -> miter (fun k v -> if mfind b k = None then put k v) a
   | _ -> miter (fun k v -> if mfind b k = None then put k v) a; miter (fun k v -> if mfind a k = None then put k v) b);
  r

(* place in a list or text; literal = the index is written as a negative number *)
let place literal n i what =
  let i = small i in
  if i < 0 && not literal then fail "index out of range [%d] with length %d" i n;
  let k = if i < 0 then n + i else i in
  if k < 0 || k >= n then (if what = "pop" then fail "pop position %d out of range for a list of %d" i n else fail "index out of range [%d] with length %d" i n); k
let slice_bounds n lo hi step =
  let st = match step with None -> 1 | Some s -> if s = 0 then fail "a slice step cannot be 0" else s in
  let clamp v lo hi = if v < lo then lo else if v > hi then hi else v in
  let fix v = if v < 0 then v + n else v in
  if st > 0 then
    let a = match lo with None -> 0 | Some v -> clamp (fix v) 0 n and b = match hi with None -> n | Some v -> clamp (fix v) 0 n in
    a, b, st
  else
    let a = match lo with None -> n - 1 | Some v -> clamp (fix v) (-1) (n - 1)
    and b = match hi with None -> -1 | Some v -> clamp (fix v) (-1) (n - 1) in
    a, b, st
(* UNCLEAR 26: a computed negative bound of a slice is an error like a computed negative index *)
let slice lit v lo hi step =
  let o = Option.map toint in
  let chk l b = match b with Some b when not l && toint b < 0 -> fail "negative slice bound %d" (toint b) | _ -> () in
  chk (fst lit) lo; chk (snd lit) hi;
  let go n = let a, b, st = slice_bounds n (o lo) (o hi) (o step) in
    let cnt = if st > 0 then (if b > a then (b - a - 1) / st + 1 else 0) else if a > b then (a - b - 1) / (-st) + 1 else 0 in
    a, st, cnt in
  match v with
  | List l -> let a, st, c = go l.n in mklist (Array.init c (fun i -> lget l (a + i * st)))
  | Str s -> let a, st, c = go (String.length s) in
    Str (if st = 1 then String.sub s a c else String.init c (fun i -> s.[a + i * st]))
  | _ -> failwith "slice"

(* going over something, seeing changes as Python does *)
let iter_seq v : unit -> value option = match v with
  | List l -> let i = ref 0 in (fun () -> if !i < l.n then (incr i; Some (lget l (!i - 1))) else None)
  | Str s -> let r = ref (chars s) in (fun () -> match !r with [] -> None | c :: t -> r := t; Some (Str c))
  | Map m | Set m ->
    let i = ref 0 and c = m.cnt in
    (* UNCLEAR 11: changing the size while going over it is an error, as in Python *)
    let rec next () =
      if m.cnt <> c then fail "the map or set changed size during the loop (loop over a copy: list(m))"
      else if !i >= m.used then None
      else (incr i; if m.live.(!i - 1) then Some m.ks.(!i - 1) else next ()) in next
  | _ -> failwith "iter"
let drain f = let r = { a = [||]; off = 0; n = 0 } in
  let rec go () = match f () with Some v -> push r v; go () | None -> () in go (); r
let elems v = match v with List l -> larr l | _ -> larr (drain (iter_seq v))

let sort_arr key rev a =
  let ks = match key with None -> a | Some f -> Array.map (fun v -> call f [| v |]) a in
  let l = List.init (Array.length a) (fun i -> ks.(i), a.(i)) in
  let c (x, _) (y, _) = order x y in
  let l = if rev then List.rev (List.stable_sort c (List.rev l)) else List.stable_sort c l in
  Array.of_list (List.map snd l)
let best name isless key a =
  if Array.length a = 0 then fail "min or max of an empty list";
  let k v = match key with None -> v | Some f -> call f [| v |] in
  let b = ref a.(0) and bk = ref (k a.(0)) in
  for i = 1 to Array.length a - 1 do
    let x = k a.(i) in if (if isless then lt x !bk else lt !bk x) then (b := a.(i); bk := x) done;
  !b

(* heaps exactly as in Python's heapq, since the list can be seen *)
let siftdown h st pos =
  let x = lget h pos in
  let p = ref pos in
  (try while !p > st do
       let q = (!p - 1) / 2 in
       if lt x (lget h q) then (h.a.(h.off + !p) <- lget h q; p := q) else raise Exit done with Exit -> ());
  h.a.(h.off + !p) <- x
let heappush h x = push h x; siftdown h 0 (h.n - 1)
let pop_at l i =
  let v = lget l i in
  if i = 0 then (l.a.(l.off) <- Unit; l.off <- l.off + 1)
  else Array.blit l.a (l.off + i + 1) l.a (l.off + i) (l.n - i - 1);
  l.n <- l.n - 1; v
let heappop h =
  if h.n = 0 then fail "heappop from an empty list";
  let last = pop_at h (h.n - 1) in
  if h.n = 0 then last else begin
    let r = lget h 0 in
    h.a.(h.off) <- last;
    let e = h.n and pos = ref 0 in
    let c = ref 1 in
    while !c < e do
      if !c + 1 < e && not (lt (lget h !c) (lget h (!c + 1))) then incr c;
      h.a.(h.off + !pos) <- lget h !c; pos := !c; c := 2 * !pos + 1 done;
    h.a.(h.off + !pos) <- last; siftdown h 0 !pos; r end
let insert l i v =
  let i = if i < 0 then max 0 (l.n + i) else min i l.n in
  push l v;
  Array.blit l.a (l.off + i) l.a (l.off + i + 1) (l.n - 1 - i); l.a.(l.off + i) <- v

(* ---- numbers ---- *)
let float_to_big f = if Float.is_nan f then fail "nan is no whole number"
  else if not (Float.is_finite f) then fail "infinity is no whole number" else Big.of_float f
let float_to_int f = of_big (float_to_big f)
let half_even x = if Float.abs x >= 4503599627370496. then x else
    let r = Float.round x in if Float.abs (x -. Float.trunc x) = 0.5 then 2. *. Float.round (x /. 2.) else r
let round_to x n =
  if not (Float.is_finite x) then x
  else if n > 330 then x else if n < -308 then Float.copy_sign 0. x
  else if n >= 0 then float_of_string (Printf.sprintf "%.*f" n x)
  else let p = 10. ** float_of_int (-n) in half_even (x /. p) *. p
let round_big v n = if n >= 0 then v else begin
    let p = Big.pow (Big.of_int 10) (min (-n) 100_000) in
    let q, r = Big.fdivmod v p in
    let c = Big.compare (Big.add r r) p in
    let up = c > 0 || (c = 0 && snd (Big.divmod_small q.Big.m 2) = 1) in
    Big.mul (if up then Big.add q Big.one else q) p end
(* UNCLEAR 38: sqrt(-1.0), log(0.0), 1.0 / 0.0 are errors, as in Python *)
let math1 name f x =
  let r = f x in
  if Float.is_nan r && not (Float.is_nan x) then fail "%s: number outside of the domain" name;
  if Float.is_finite x && not (Float.is_finite r) then fail "%s: result too large" name; r
let log_ v = match v with
  | Float x -> if x <= 0. then fail "log: number outside of the domain" else Float (Float.log x)
  | v -> let b = tob v in
    if b.Big.neg || Big.is_zero b then fail "log: number outside of the domain";
    let n = Big.nbits b in
    if n < 1000 then Float (Float.log (Big.to_float b))
    else Float (Float.log (Big.to_float (Big.shr b (n - 64))) +. float_of_int (n - 64) *. Float.log 2.)

(* ---- regular expressions: the whole text must match ---- *)
type re = RSet of (int -> bool) | RSeq of re list | RAlt of re list | RRep of re * int * int * bool | RBeg | REnd | RWord of bool
let re_parse s : re =
  (* \Q...\E: plain text *)
  let s = let b = Buffer.create 16 in
    let n = String.length s in
    let rec go i q = if i < n then
        if i + 1 < n && s.[i] = '\\' && s.[i+1] = (if q then 'E' else 'Q') then go (i + 2) (not q)
        else if q then ((if Char.code s.[i] < 128 && not (digit s.[i] || lowc s.[i] || upc s.[i]) then Buffer.add_char b '\\'); Buffer.add_char b s.[i]; go (i + 1) q)
        else if s.[i] = '\\' && i + 1 < n then (Buffer.add_char b s.[i]; Buffer.add_char b s.[i+1]; go (i + 2) q)
        else (Buffer.add_char b s.[i]; go (i + 1) q) in
    go 0 false; Buffer.contents b in
  let a = Array.of_list (List.map (fun c -> match code c with Some k -> k | None -> Char.code c.[0]) (chars s)) in
  let n = Array.length a in
  let i = ref 0 in
  let bad () = fail "bad pattern %s" s in
  let is c = !i < n && a.(!i) = Char.code c in
  let next () = if !i >= n then bad () else (incr i; a.(!i - 1)) in
  let ch f = fun c -> c < 128 && f (Char.chr c) in
  let word = ch (fun c -> digit c || lowc c || upc c || c = '_') in
  let cls c = match Char.chr (c land 127) with
    | 'd' -> Some (ch digit) | 'D' -> Some (fun c -> not (ch digit c)) | 'w' -> Some word | 'W' -> Some (fun c -> not (word c))
    | 's' -> Some is_space_code | 'S' -> Some (fun c -> not (is_space_code c)) | _ -> None in
  let lit c = match c with 110 -> 10 | 116 -> 9 | 114 -> 13 | 102 -> 12 | 118 -> 11
    | c when ch (fun c -> digit c || lowc c || upc c) c -> bad () | c -> c in
  let rec alt () =
    let r = ref [ seq () ] in while is '|' do incr i; r := seq () :: !r done;
    match !r with [ x ] -> x | l -> RAlt (List.rev l)
  and seq () = let r = ref [] in while !i < n && not (is '|') && not (is ')') do r := rep (atom ()) :: !r done; RSeq (List.rev !r)
  and rep x =
    let q lo hi = let lazy_ = is '?' && (incr i; true) in rep (RRep (x, lo, hi, not lazy_)) in
    if is '*' then (incr i; q 0 max_int) else if is '+' then (incr i; q 1 max_int) else if is '?' then (incr i; q 0 1)
    else if is '{' then begin
      incr i;
      let num () = let j = !i in let v = ref 0 in while !i < n && a.(!i) >= 48 && a.(!i) <= 57 do v := !v * 10 + a.(!i) - 48; incr i done;
        if !i = j then -1 else !v in
      let lo = num () in
      let hi = if is ',' then (incr i; let h = num () in if h < 0 then max_int else h) else lo in
      if not (is '}') || lo < 0 then bad (); incr i; q lo hi end
    else x
  and atom () = match Char.chr (min 127 (let c = next () in decr i; c)) with
    | '(' -> incr i; if is '?' then (incr i; if is ':' then incr i else bad ()); let r = alt () in if is ')' then (incr i; r) else bad ()
    | '.' -> incr i; RSet (fun c -> c <> 10) | '^' -> incr i; RBeg | '$' -> incr i; REnd
    | '*' | '+' | '?' -> bad ()
    | '\\' -> incr i; let c = next () in
      if c = 98 then RWord true else if c = 66 then RWord false
      else (match if c < 128 then cls c else None with Some f -> RSet f | None -> let k = lit c in RSet (fun x -> x = k))
    | '[' -> incr i;
      let neg = is '^' && (incr i; true) in
      let fs = ref [] and first = ref true in
      let one () = let c = next () in if c <> 92 then `C c else let c = next () in
          match if c < 128 then cls c else None with Some f -> `F f | None -> `C (if c = 98 then 8 else lit c) in
      while !first || not (is ']') do
        first := false;
        match one () with
        | `F f -> fs := f :: !fs
        | `C c -> if is '-' && !i + 1 < n && a.(!i + 1) <> 93 then begin
            incr i; match one () with `C d when d >= c -> fs := (fun x -> x >= c && x <= d) :: !fs | _ -> bad () end
          else fs := (fun x -> x = c) :: !fs
      done;
      incr i; let l = !fs in RSet (fun c -> List.exists (fun f -> f c) l <> neg)
    | _ -> let c = next () in RSet (fun x -> x = c) in
  let r = alt () in if !i < n then bad () else r
let re_full s text =
  let r = re_parse s in
  let a = Array.of_list (List.map (fun c -> match code c with Some k -> k | None -> -1) (chars text)) in
  let n = Array.length a in
  let w i = i >= 0 && i < n && a.(i) >= 0 && a.(i) < 128 && (let c = Char.chr a.(i) in digit c || lowc c || upc c || c = '_') in
  let rec m r i k = match r with
    | RSet f -> i < n && f a.(i) && k (i + 1)
    | RSeq l -> (match l with [] -> k i | x :: t -> m x i (fun j -> m (RSeq t) j k))
    | RAlt l -> List.exists (fun x -> m x i k) l
    | RBeg -> i = 0 && k i | REnd -> i = n && k i
    | RWord b -> (w (i - 1) <> w i) = b && k i
    | RRep (x, lo, hi, greedy) ->
      let more () = hi > 0 && m x i (fun j -> (j > i || lo > 0) && m (RRep (x, max 0 (lo - 1), (if hi = max_int then hi else hi - 1), greedy)) j k) in
      if lo > 0 then more () else if greedy then more () || k i else k i || more () in
  m r 0 (fun i -> i = n)

(* ---- dates ---- *)
let days_from_civil y m d =
  let y = if m <= 2 then y - 1 else y in
  let era = (if y >= 0 then y else y - 399) / 400 in
  let yoe = y - era * 400 in
  let doy = (153 * (if m > 2 then m - 3 else m + 9) + 2) / 5 + d - 1 in
  era * 146097 + yoe * 365 + yoe / 4 - yoe / 100 + doy - 719468
let civil z =
  let z = z + 719468 in
  let era = (if z >= 0 then z else z - 146096) / 146097 in
  let doe = z - era * 146097 in
  let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 in
  let doy = doe - (365 * yoe + yoe / 4 - yoe / 100) in
  let mp = (5 * doy + 2) / 153 in
  let m = if mp < 10 then mp + 3 else mp - 9 in
  (yoe + era * 400 + if m <= 2 then 1 else 0), m, doy - (153 * mp + 2) / 5 + 1
(* day number, seconds of the day, the text after the date *)
let parse_date s =
  let n = String.length s in
  let num i l = if i + l <= n && String.for_all digit (String.sub s i l) then int_of_string (String.sub s i l) else -1 in
  let is i c = i < n && s.[i] = c in
  let bad () = None in
  let y = num 0 4 and m = num 5 2 and d = num 8 2 in
  if y < 1 || m < 1 || m > 12 || d < 1 || not (is 4 '-' && is 7 '-') then bad () else
    let z = days_from_civil y m d in
    if civil z <> (y, m, d) then bad ()
    else if n = 10 then Some (z, 0, "")
    else begin
      let h = num 11 2 and mi = num 14 2 in
      if not (is 10 'T' && is 13 ':') || h < 0 || h > 23 || mi < 0 || mi > 59 then bad () else
        let sec, e = if is 16 ':' then num 17 2, 19 else 0, 16 in
        if sec < 0 || sec > 59 then bad () else
          let e = if is e 'Z' then e + 1 else e in
          if e <> n then bad () else Some (z, h * 3600 + mi * 60 + sec, String.sub s 10 (n - 10)) end
let date s = match parse_date s with Some d -> d | None -> fail "not a date or time: '%s'" s
let date_text z = let y, m, d = civil z in
  if y < 1 || y > 9999 then fail "the date is out of range"; Printf.sprintf "%04d-%02d-%02d" y m d
let iso_time s =
  if Int64.compare s (-62135596800L) < 0 || Int64.compare s 253402300799L > 0 then fail "time out of range";
  let s = Int64.to_int s in
  let z = if s >= 0 then s / 86400 else (s - 86399) / 86400 in
  let r = s - z * 86400 in
  Printf.sprintf "%sT%02d:%02d:%02dZ" (date_text z) (r / 3600) (r / 60 mod 60) (r mod 60)

(* ---- sha256, base64, csv, quoting ---- *)
let sha256 s =
  let primes = let r = ref [] and n = ref 2 in
    while List.length !r < 64 do
      if List.for_all (fun p -> !n mod p <> 0) !r then r := !n :: !r; incr n done; Array.of_list (List.rev !r) in
  let m32 = 0xffffffff in
  (* the first 32 bits of the broken part of a root, found with whole numbers *)
  let root k p = (* floor(p^(1/k) * 2^32) mod 2^32 *)
    let t = Big.shl (Big.of_int p) (32 * k) in
    let lo = ref 0 and hi = ref (1 lsl 40) in
    while !hi - !lo > 1 do let mid = (!lo + !hi) / 2 in
      if Big.compare (Big.pow (Big.of_int mid) k) t <= 0 then lo := mid else hi := mid done; !lo land m32 in
  let k = Array.map (root 3) primes and h = Array.map (root 2) (Array.sub primes 0 8) in
  let n = String.length s in
  let len = (n + 9 + 63) / 64 * 64 in
  let b = Bytes.make len '\000' in
  Bytes.blit_string s 0 b 0 n; Bytes.set b n '\x80';
  Bytes.set_int64_be b (len - 8) (Int64.of_int (8 * n));
  let rot x c = ((x lsr c) lor (x lsl (32 - c))) land m32 in
  let w = Array.make 64 0 in
  for bl = 0 to len / 64 - 1 do
    for i = 0 to 15 do w.(i) <- Int32.to_int (Bytes.get_int32_be b (bl * 64 + i * 4)) land m32 done;
    for i = 16 to 63 do
      let a = w.(i-15) and c = w.(i-2) in
      w.(i) <- (w.(i-16) + (rot a 7 lxor rot a 18 lxor (a lsr 3)) + w.(i-7) + (rot c 17 lxor rot c 19 lxor (c lsr 10))) land m32 done;
    let v = Array.copy h in
    for i = 0 to 63 do
      let e = v.(4) and a = v.(0) in
      let t1 = v.(7) + (rot e 6 lxor rot e 11 lxor rot e 25) + ((e land v.(5)) lxor (lnot e land m32 land v.(6))) + k.(i) + w.(i) in
      let t2 = (rot a 2 lxor rot a 13 lxor rot a 22) + ((a land v.(1)) lxor (a land v.(2)) lxor (v.(1) land v.(2))) in
      Array.blit v 0 v 1 7; v.(4) <- (v.(4) + t1) land m32; v.(0) <- (t1 + t2) land m32 done;
    Array.iteri (fun i x -> h.(i) <- (h.(i) + x) land m32) v done;
  String.concat "" (Array.to_list (Array.map (Printf.sprintf "%08x") h))
let b64 url = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789" ^ if url then "-_" else "+/"
let base64_encode url s =
  let al = b64 url in
  let b = Buffer.create 16 and n = String.length s in
  let g i = if i < n then Char.code s.[i] else 0 in
  let i = ref 0 in
  while !i < n do
    let v = (g !i lsl 16) lor (g (!i+1) lsl 8) lor g (!i+2) in
    for j = 0 to 3 do
      if j <= n - !i then Buffer.add_char b al.[(v lsr (18 - 6 * j)) land 63] else if not url then Buffer.add_char b '=' done;
    i := !i + 3 done; Buffer.contents b
let base64_decode url s =
  let al = b64 url in
  let bad () = fail "bad base64" in
  let n = String.length s in
  if not url && n mod 4 <> 0 then bad ();
  let e = if url && n mod 4 <> 0 then n else if n > 0 && s.[n-1] = '=' then (if n > 1 && s.[n-2] = '=' then n - 2 else n - 1) else n in
  if e mod 4 = 1 then bad ();
  let b = Buffer.create 16 and acc = ref 0 and k = ref 0 in
  for i = 0 to e - 1 do
    (match String.index_opt al s.[i] with Some v -> acc := (!acc lsl 6) lor v | None -> bad ());
    k := !k + 6;
    if !k >= 8 then (k := !k - 8; Buffer.add_char b (Char.chr ((!acc lsr !k) land 255)); acc := !acc land (1 lsl !k - 1)) done;
  if !acc <> 0 then bad (); Buffer.contents b
let quote_url s = String.concat "" (List.map (fun c ->
    if digit c || lowc c || upc c || String.contains "-_.~" c then String.make 1 c else Printf.sprintf "%%%02X" (Char.code c))
    (List.of_seq (String.to_seq s)))
let csv_rows t =
  let n = String.length t in
  let rows = ref [] and row = ref [] and b = Buffer.create 16 in
  let cell () = row := Str (Buffer.contents b) :: !row; Buffer.clear b in
  let line () = cell (); rows := of_l (List.rev !row) :: !rows; row := [] in
  let rec go i st = (* st: start of a cell *)
    if i >= n then (if not st || !row <> [] then line ())
    else match t.[i] with
      | '"' when st -> quoted (i + 1)
      | ',' -> cell (); if i + 1 >= n then line () else go (i + 1) true
      | '\r' when i + 1 < n && t.[i+1] = '\n' -> go (i + 1) false
      | '\n' | '\r' -> if st && !row = [] then rows := of_l [] :: !rows else line (); go (i + 1) true
      | c -> Buffer.add_char b c; go (i + 1) false
  and quoted i = if i >= n then line () (* UNCLEAR 53: as Python: the end closes the quote *)
    else if t.[i] = '"' then (if i + 1 < n && t.[i+1] = '"' then (Buffer.add_char b '"'; quoted (i + 2)) else go (i + 1) false)
    else (Buffer.add_char b t.[i]; quoted (i + 1)) in
  go 0 true; of_l (List.rev !rows)
let csv_text rows = (* UNCLEAR 12: an apostrophe before = + - @ unless it is a number; lines end with \r\n as in Python *)
  let cell v = let s = text v in
    let s = match v with Str _ when s <> "" && String.contains "=+-@\t\r" s.[0] && (String.contains "=@\t\r" s.[0] || read_float s = None) -> "'" ^ s | _ -> s in
    if String.exists (fun c -> String.contains ",\"\n\r" c) s then "\"" ^ String.concat "\"\"" (String.split_on_char '"' s) ^ "\"" else s in
  String.concat "" (List.map (fun r -> String.concat "," (List.map cell (Array.to_list (larr (tol r)))) ^ "\r\n") (Array.to_list (larr rows)))
let html_escape s = 
  let b = Buffer.create (String.length s) in
  String.iter (function '&' -> Buffer.add_string b "&amp;" | '<' -> Buffer.add_string b "&lt;" | '>' -> Buffer.add_string b "&gt;"
                      | '"' -> Buffer.add_string b "&quot;" | '\'' -> Buffer.add_string b "&#39;" | c -> Buffer.add_char b c) s;
  Buffer.contents b
(* before = the page up to the inserted value. UNCLEAR 13: which links "could run code" *)
let html_safe before s =
  let b = String.lowercase_ascii before in
  let ends = List.exists (fun a -> String.ends_with ~suffix:(a ^ "=\"") b || String.ends_with ~suffix:(a ^ "='") b)
      [ "href"; "src"; "action"; "formaction" ] in
  let t = String.lowercase_ascii (String.concat "" (List.filter (fun c -> match code c with Some k -> k > 32 | None -> true) (chars s))) in
  if ends && List.exists (fun p -> String.starts_with ~prefix:p t) [ "javascript:"; "data:"; "vbscript:" ] then "#" else html_escape s

(* ---- JSON ---- *)
type js = JN | JB of bool | JNum of string | JS of string | JL of js list | JO of (string * js) list
let json_read t =
  let n = String.length t in
  let i = ref 0 in
  let bad w = fail "bad JSON at byte %d: %s" !i w in
  let rec ws () = if !i < n && String.contains " \t\n\r" t.[!i] then (incr i; ws ()) in
  let is c = !i < n && t.[!i] = c in
  let hex4 () = if !i + 4 > n || not (String.for_all (fun c -> digit c || (Char.lowercase_ascii c >= 'a' && Char.lowercase_ascii c <= 'f')) (String.sub t !i 4)) then bad "escape"
    else (i := !i + 4; int_of_string ("0x" ^ String.sub t (!i - 4) 4)) in
  let str () =
    incr i; let b = Buffer.create 16 in
    let rec go () = if !i >= n then bad "string without end" else
        let c = t.[!i] in incr i;
        if c = '"' then Buffer.contents b
        else if Char.code c < 32 then bad "control character in a string"
        else if c <> '\\' then (Buffer.add_char b c; go ())
        else begin
          if !i >= n then bad "string without end";
          let c = t.[!i] in incr i;
          (match c with
           | '"' | '\\' | '/' -> Buffer.add_char b c | 'n' -> Buffer.add_char b '\n' | 't' -> Buffer.add_char b '\t'
           | 'r' -> Buffer.add_char b '\r' | 'b' -> Buffer.add_char b '\b' | 'f' -> Buffer.add_char b '\012'
           | 'u' -> let u = hex4 () in
             let u = if u >= 0xD800 && u < 0xDC00 && !i + 1 < n && t.[!i] = '\\' && t.[!i+1] = 'u' then begin
                 i := !i + 2; let v = hex4 () in
                 if v < 0xDC00 || v > 0xDFFF then bad "surrogate" else 0x10000 + ((u - 0xD800) lsl 10) + (v - 0xDC00) end else u in
             if Uchar.is_valid u then Buffer.add_string b (Lexer.utf8 u) else bad "surrogate"
           | _ -> bad "escape"); go () end in go () in
  let rec value d =
    if d > 10000 then bad "too deep";
    ws ();
    if !i >= n then bad "a value is missing";
    let word w v = if !i + String.length w <= n && String.sub t !i (String.length w) = w then (i := !i + String.length w; v) else bad "unknown word" in
    let v = match t.[!i] with
      | '{' -> incr i; ws ();
        if is '}' then (incr i; JO []) else begin
          let r = ref [] in
          let rec go () = ws (); if not (is '"') then bad "a key is missing";
            let k = str () in ws (); if not (is ':') then bad "expected :"; incr i;
            r := (k, value (d + 1)) :: !r; 
            if is ',' then (incr i; go ()) else if is '}' then incr i else bad "expected , or }" in
          go (); JO (List.rev !r) end
      | '[' -> incr i; ws ();
        if is ']' then (incr i; JL []) else begin
          let r = ref [] in
          let rec go () = r := value (d + 1) :: !r; if is ',' then (incr i; go ()) else if is ']' then incr i else bad "expected , or ]" in
          go (); JL (List.rev !r) end
      | '"' -> JS (str ())
      | 't' -> word "true" (JB true) | 'f' -> word "false" (JB false) | 'n' -> word "null" JN
      | '-' | '0'..'9' ->
        let st = !i in
        let digs () = let j = !i in while !i < n && digit t.[!i] do incr i done; if !i = j then bad "number" in
        if is '-' then incr i;
        if is '0' then incr i else digs ();
        if is '.' then (incr i; digs ());
        if is 'e' || is 'E' then (incr i; if is '+' || is '-' then incr i; digs ());
        JNum (String.sub t st (!i - st))
      | _ -> bad "unexpected character" in
    ws (); v in
  let v = value 0 in if !i < n then bad "text after the value" else v
let whole s = not (String.exists (fun c -> c = '.' || c = 'e' || c = 'E') s)
let big_of s = if s.[0] = '-' then Big.neg (Big.of_digits (String.sub s 1 (String.length s - 1))) else Big.of_digits s
(* UNCLEAR 40: parse_json checks every rule, with a name or without *)
let check_rule at (r : Ast.rule) v =
  let no w = fail "%s: %s" at w in
  let range x = (match r.lo with Some l when x < l -> no "too small or too short" | _ -> ());
    (match r.hi with Some h when x > h -> no "too large or too long" | _ -> ()) in
  match v with
  | Big b -> range (Big.to_float b) | Map m | Set m -> range (float_of_int m.cnt)
  | Int i -> range (Int64.to_float i) | Float f -> if Float.is_nan f then no "nan"; range f | List l -> range (float_of_int l.n)
  | Str s ->
    if r.oneof <> [] && not (List.mem s r.oneof) then no "value not allowed";
    if r.date && (String.length s <> 10 || parse_date s = None) then no "no date";
    if r.datetime && (String.length s = 10 || parse_date s = None) then no "no time";
    range (float_of_int (nchars s));
    (match r.re with Some p when not (re_full p s) -> no "wrong form" | _ -> ())
  | _ -> ()
(* UNCLEAR 14: an enum value without parts is its name, one with parts {"Name": {"part": ...}} *)
let rec decode at t j : value =
  let wrong () = fail "%s: expected %s" at (tname t) in
  match t, j with
  | TRuled (t, r), _ -> let v = decode at t j in check_rule at r v; v
  | TOpt _, JN -> None_ | TOpt t, _ -> decode at t j
  | TInt, JNum s when whole s -> (match Big.to_int64 (big_of s) with Some i -> Int i | None -> fail "%s: number too large" at)
  | TBig, JNum s when whole s -> Big (big_of s)
  | TFloat, JNum s -> let f = float_of_string s in if Float.is_finite f then Float f else fail "%s: number too large" at
  | TBool, JB b -> Bool b | TStr, JS s -> Str s
  | TList t, JL l -> of_l (List.mapi (fun i x -> decode (Printf.sprintf "%s[%d]" at i) t x) l)
  | TSet t, JL l -> let m = mnew () in List.iteri (fun i x -> mset m (decode (Printf.sprintf "%s[%d]" at i) t x) Unit) l; Set m
  | TTuple ts, JL l when List.length l = List.length ts ->
    Tuple (Array.of_list (List.mapi (fun i (t, x) -> decode (Printf.sprintf "%s[%d]" at i) t x) (List.combine ts l)))
  | TMap (k, vt), JO l ->
    let m = mnew () in
    List.iter (fun (s, x) ->
        let at = at ^ "." ^ s in
        let kv = match strip k with TInt -> (match Option.bind (read_big s) Big.to_int64 with Some i when Int64.to_string i = s -> Int i | _ -> fail "%s: the key is no int" at) | _ -> Str s in
        (match k with TRuled (_, r) -> check_rule at r kv | _ -> ());
        mset m kv (decode at vt x)) l; Map m
  | TStruct s, JO l ->
    Struct (s, Array.map (fun f ->
        match List.assoc_opt f.fn (List.rev l) with
        | Some x -> decode (at ^ "." ^ f.fn) f.fraw x
        | None -> match f.fdef with Some d -> d () | None ->
          match f.fty with TOpt _ -> None_ | _ -> fail "%s.%s is missing" at f.fn) s.fields)
  | TEnum e, _ when e.json -> (match j with
      | JN -> Enum (e, 0, [||]) | JB b -> Enum (e, 1, [| Bool b |])
      | JNum s when whole s && Big.fits (big_of s) -> Enum (e, 2, [| Int (Big.wrap64 (big_of s)) |])
      | JNum s -> Enum (e, 3, [| decode at TFloat j |]) | JS s -> Enum (e, 4, [| Str s |])
      | JL l -> Enum (e, 5, [| decode at (TList t) j |]) | JO _ -> Enum (e, 6, [| decode at (TMap (TStr, t)) j |]))
  | TEnum e, _ ->
    let find n = let r = ref (-1) in Array.iteri (fun i (m, _) -> if m = n then r := i) e.variants; !r in
    (match j with
     | JS n -> let i = find n in if i >= 0 && snd e.variants.(i) = [||] then Enum (e, i, [||]) else wrong ()
     | JO [ n, JL l ] when (let i = find n in i >= 0 && Array.length (snd e.variants.(i)) = List.length l && List.length l > 0 && fst (snd e.variants.(i)).(0) = "$0") ->
       let i = find n in Enum (e, i, Array.of_list (List.map2 (fun (_, t) x -> decode (at ^ "." ^ n) t x) (Array.to_list (snd e.variants.(i))) l))
     | JO [ n, JO l ] -> let i = find n in if i < 0 || snd e.variants.(i) = [||] then wrong () else
         Enum (e, i, Array.map (fun (f, t) -> let at = at ^ "." ^ n ^ "." ^ f in match List.assoc_opt f l with
             | Some x -> decode at t x | None -> if (match t with TOpt _ -> true | _ -> false) then None_ else fail "%s is missing" at) (snd e.variants.(i)))
     | _ -> wrong ())
  | _ -> wrong ()
let json_str s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (function '"' -> Buffer.add_string b "\\\"" | '\\' -> Buffer.add_string b "\\\\" | '\n' -> Buffer.add_string b "\\n"
                      | '\t' -> Buffer.add_string b "\\t" | '\r' -> Buffer.add_string b "\\r" | '\b' -> Buffer.add_string b "\\b"
                      | '\012' -> Buffer.add_string b "\\f" | c when Char.code c < 32 -> Printf.bprintf b "\\u%04x" (Char.code c)
                      | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"'; Buffer.contents b
(* UNCLEAR 15: the layout of Python's json.dumps *)
let to_json indent v =
  let nl d = match indent with None -> "" | Some k -> "\n" ^ String.make (k * d) ' ' in
  let colon = ": " in
  let wrap d o c l = if l = [] then o ^ c else o ^ nl (d + 1) ^ String.concat (if indent = None then ", " else "," ^ nl (d + 1)) l ^ nl d ^ c in
  let rec go d v = if d > 10000 then fail "value too deep for JSON" else match v with
    | None_ -> "null" | Int _ | Big _ | Bool _ -> text v | Str s -> json_str s
    | Float f -> if Float.is_finite f then float_repr f else fail "%s has no form in JSON" (float_repr f)
    | List l -> wrap d "[" "]" (List.map (go (d + 1)) (Array.to_list (larr l)))
    | Set m -> wrap d "[" "]" (List.map (go (d + 1)) (mkeys m))
    | Tuple a -> wrap d "[" "]" (List.map (go (d + 1)) (Array.to_list a))
    | Map m -> obj d (List.map2 (fun k x -> text k, x) (mkeys m) (mvals m))
    | Struct (s, a) -> obj d (List.mapi (fun i x -> s.fields.(i).fn, x) (Array.to_list a))
    | Enum (e, i, a) when e.json -> if i = 0 then "null" else go d a.(0)
    | Enum (e, i, [||]) -> json_str (fst e.variants.(i))
    | Enum (e, i, a) when fst (snd e.variants.(i)).(0) = "$0" -> wrap d "{" "}" [ json_str (fst e.variants.(i)) ^ colon ^ go (d + 1) (Tuple a) ]
    | Enum (e, i, a) -> let n, fs = e.variants.(i) in
      wrap d "{" "}" [ json_str n ^ colon ^ obj (d + 1) (List.mapi (fun i x -> fst fs.(i), x) (Array.to_list a)) ]
    | _ -> failwith "to_json"
  and obj d l = wrap d "{" "}" (List.map (fun (k, x) -> json_str k ^ colon ^ go (d + 1) x) l) in
  go 0 v
