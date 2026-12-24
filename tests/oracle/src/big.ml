(* Whole numbers of any size: sign and magnitude, little-endian digits in base 2^24. *)
type t = { neg : bool; m : int array }
let bits = 24
let base = 1 lsl bits
let mask = base - 1
let trim a =
  let n = ref (Array.length a) in
  while !n > 0 && a.(!n - 1) = 0 do decr n done;
  if !n = Array.length a then a else Array.sub a 0 !n
let mk neg m = let m = trim m in { neg = neg && Array.length m > 0; m }
let zero = { neg = false; m = [||] }
let is_zero a = Array.length a.m = 0
let of_int64 i =
  (* digits are taken from the negative side, so that the smallest int works *)
  let neg = Int64.compare i 0L < 0 in
  let rec go v acc = if v = 0L then List.rev acc
    else go (Int64.div v (Int64.of_int base)) (abs (Int64.to_int (Int64.rem v (Int64.of_int base))) :: acc) in
  mk neg (Array.of_list (go i []))
let of_int i = of_int64 (Int64.of_int i)
let one = of_int 1
let cmp_m a b =
  let la = Array.length a and lb = Array.length b in
  if la <> lb then compare la lb
  else begin
    let r = ref 0 and i = ref (la - 1) in
    while !r = 0 && !i >= 0 do r := compare a.(!i) b.(!i); decr i done; !r
  end
let compare a b = match a.neg, b.neg with
  | false, true -> 1 | true, false -> -1
  | false, false -> cmp_m a.m b.m | true, true -> cmp_m b.m a.m
let equal a b = compare a b = 0
let add_m a b =
  let a, b = if Array.length a >= Array.length b then a, b else b, a in
  let la = Array.length a and lb = Array.length b in
  let r = Array.make (la + 1) 0 in
  let c = ref 0 in
  for i = 0 to la - 1 do
    let s = a.(i) + (if i < lb then b.(i) else 0) + !c in
    r.(i) <- s land mask; c := s lsr bits
  done;
  r.(la) <- !c; r
let sub_m a b = (* a >= b *)
  let la = Array.length a and lb = Array.length b in
  let r = Array.make la 0 in
  let c = ref 0 in
  for i = 0 to la - 1 do
    let s = a.(i) - (if i < lb then b.(i) else 0) - !c in
    if s < 0 then (r.(i) <- s + base; c := 1) else (r.(i) <- s; c := 0)
  done; r
let neg a = mk (not a.neg) a.m
let abs a = mk false a.m
let add a b =
  if a.neg = b.neg then mk a.neg (add_m a.m b.m)
  else if cmp_m a.m b.m >= 0 then mk a.neg (sub_m a.m b.m)
  else mk b.neg (sub_m b.m a.m)
let sub a b = add a (neg b)
let mul a b =
  let la = Array.length a.m and lb = Array.length b.m in
  let r = Array.make (la + lb + 1) 0 in
  for i = 0 to la - 1 do
    let c = ref 0 and x = a.m.(i) in
    for j = 0 to lb - 1 do
      let s = r.(i + j) + x * b.m.(j) + !c in
      r.(i + j) <- s land mask; c := s lsr bits
    done;
    r.(i + lb) <- r.(i + lb) + !c
  done;
  mk (a.neg <> b.neg) r
let divmod_small m d =
  let n = Array.length m in
  let q = Array.make n 0 and r = ref 0 in
  for i = n - 1 downto 0 do
    let c = (!r lsl bits) lor m.(i) in
    q.(i) <- c / d; r := c mod d
  done; q, !r
let nbits a =
  let n = Array.length a.m in
  if n = 0 then 0 else begin
    let t = ref a.m.(n - 1) and k = ref 0 in
    while !t > 0 do incr k; t := !t lsr 1 done;
    (n - 1) * bits + !k
  end
let shl_m m k =
  let w = k / bits and b = k mod bits in
  let n = Array.length m in
  let r = Array.make (n + w + 1) 0 in
  for i = 0 to n - 1 do
    let v = m.(i) lsl b in
    r.(i + w) <- r.(i + w) lor (v land mask);
    r.(i + w + 1) <- v lsr bits
  done; r
let shr_m m k =
  let w = k / bits and b = k mod bits in
  let n = Array.length m - w in
  if n <= 0 then [||]
  else Array.init n (fun i ->
    let hi = if i + w + 1 < Array.length m then m.(i + w + 1) else 0 in
    ((m.(i + w) lsr b) lor (hi lsl (bits - b))) land mask)
(* Knuth's algorithm D on magnitudes *)
let divmod_m a b =
  let b = trim b and a = trim a in
  let n = Array.length b in
  if n = 0 then raise Division_by_zero
  else if cmp_m a b < 0 then [||], a
  else if n = 1 then let q, r = divmod_small a b.(0) in q, [| r |]
  else begin
    let s = ref 0 in
    while (b.(n - 1) lsl !s) land (base lsr 1) = 0 do incr s done;
    let v = trim (shl_m b !s) in
    let u = shl_m a !s in
    let u = if Array.length u = Array.length a then Array.append u [| 0 |] else u in
    let m = Array.length u - n - 1 in
    let q = Array.make (m + 1) 0 in
    for j = m downto 0 do
      let num = (u.(j + n) lsl bits) lor u.(j + n - 1) in
      let qh = ref (num / v.(n - 1)) and rh = ref (num mod v.(n - 1)) in
      while !rh < base && (!qh >= base || !qh * v.(n - 2) > (!rh lsl bits) lor u.(j + n - 2)) do
        decr qh; rh := !rh + v.(n - 1)
      done;
      let br = ref 0 and c = ref 0 in
      for i = 0 to n - 1 do
        let p = !qh * v.(i) + !c in
        c := p lsr bits;
        let t = u.(i + j) - (p land mask) - !br in
        if t < 0 then (u.(i + j) <- t + base; br := 1) else (u.(i + j) <- t; br := 0)
      done;
      let t = u.(j + n) - !c - !br in
      if t < 0 then begin
        u.(j + n) <- t + base; decr qh;
        let c = ref 0 in
        for i = 0 to n - 1 do
          let s = u.(i + j) + v.(i) + !c in
          u.(i + j) <- s land mask; c := s lsr bits
        done;
        u.(j + n) <- (u.(j + n) + !c) land mask
      end else u.(j + n) <- t;
      q.(j) <- !qh
    done;
    q, shr_m (trim (Array.sub u 0 n)) !s
  end
let tdivmod a b =
  let q, r = divmod_m a.m b.m in mk (a.neg <> b.neg) q, mk a.neg r
let fdivmod a b =
  let q, r = tdivmod a b in
  if not (is_zero r) && r.neg <> b.neg then sub q one, add r b else q, r
let shl a k = mk a.neg (shl_m a.m k)
let shr a k = (* rounds down *)
  if a.neg then
    let q = mk true (shr_m a.m k) in
    if equal (shl q k) a then q else sub q one
  else mk false (shr_m a.m k)
let bitop f a b =
  let n = 1 + max (Array.length a.m) (Array.length b.m) in
  let two x =
    let d = Array.init n (fun i -> if i < Array.length x.m then x.m.(i) else 0) in
    if x.neg then begin
      let c = ref 1 in
      Array.map (fun v -> let s = (lnot v land mask) + !c in c := s lsr bits; s land mask) d
    end else d in
  let r = Array.map2 (fun x y -> f x y land mask) (two a) (two b) in
  if r.(n - 1) land (base lsr 1) <> 0 then begin
    let c = ref 1 in
    mk true (Array.map (fun v -> let s = (lnot v land mask) + !c in c := s lsr bits; s land mask) r)
  end else mk false r
let to_string_base a b digits =
  if is_zero a then "0" else begin
    let buf = ref [] and m = ref a.m in
    (* several digits at once *)
    let chunk = ref b and k = ref 1 in
    while !chunk * b < base do chunk := !chunk * b; incr k done;
    while Array.length !m > 0 do
      let q, r = divmod_small !m !chunk in
      m := trim q;
      let r = ref r in
      for _ = 1 to !k do
        if Array.length !m > 0 || !r > 0 then begin
          buf := String.make 1 digits.[!r mod b] :: !buf; r := !r / b end
      done
    done;
    (if a.neg then "-" else "") ^ String.concat "" !buf
  end
let lower = "0123456789abcdefghijklmnopqrstuvwxyz"
let to_string a = to_string_base a 10 lower
let mul_small_add m d c0 =
  let n = Array.length m in
  let r = Array.make (n + 1) 0 and c = ref c0 in
  for i = 0 to n - 1 do
    let s = m.(i) * d + !c in r.(i) <- s land mask; c := s lsr bits
  done;
  r.(n) <- !c; trim r
let of_digits ?(b = 10) s = (* digits only *)
  let m = ref [||] in
  String.iter (fun ch ->
    let v = match ch with '0'..'9' -> Char.code ch - 48 | 'a'..'z' -> Char.code ch - 87 | 'A'..'Z' -> Char.code ch - 55 | _ -> 99 in
    if v >= b then invalid_arg "of_digits";
    m := mul_small_add !m b v) s;
  mk false !m
let min64 = of_int64 Int64.min_int and max64 = of_int64 Int64.max_int
let fits a = compare a min64 >= 0 && compare a max64 <= 0
let wrap64 a =
  let r = ref 0L in
  for i = min 2 (Array.length a.m - 1) downto 0 do
    r := Int64.logor (Int64.shift_left !r bits) (Int64.of_int a.m.(i)) done;
  if a.neg then Int64.neg !r else !r
let to_int64 a = if fits a then Some (wrap64 a) else None
let low62 a = Int64.to_int (wrap64 a)
(* nearest float, ties to even; infinite when too large *)
let to_float_sticky a sticky =
  let n = nbits a in
  let f =
    if n <= 61 then float_of_int (low62 (abs a) * 2 + (if sticky then 1 else 0)) /. 2.
    else begin
      let k = n - 61 in
      let hi = mk false (shr_m a.m k) in
      let lost = sticky || not (equal (shl hi k) (abs a)) in
      ldexp (float_of_int (low62 hi lor (if lost then 1 else 0))) k
    end in
  if a.neg then -. f else f
let to_float a = to_float_sticky a false
let true_div a b =
  let s = max 0 (64 - nbits a + nbits b) in
  let q, r = divmod_m (shl_m a.m s) b.m in
  let f = ldexp (to_float_sticky (mk false q) (Array.length (trim r) > 0)) (-s) in
  if a.neg <> b.neg then -. f else f
let of_float f = (* whole part; f finite *)
  let m, e = Float.frexp (Float.trunc f) in
  let i = of_int64 (Int64.of_float (ldexp m 53)) in
  if e >= 53 then shl i (e - 53) else fst (tdivmod i (shl one (53 - e)))
let rec pow a n = if n = 0 then one
  else let h = pow a (n / 2) in let h2 = mul h h in if n land 1 = 1 then mul h2 a else h2
let rec gcd a b = if is_zero b then abs a else gcd b (snd (tdivmod a b))
let isqrt a =
  if is_zero a then zero else begin
    let x = ref (shl one ((nbits a + 1) / 2)) and go = ref true in
    while !go do
      let y = shr (add !x (fst (tdivmod a !x))) 1 in
      if compare y !x >= 0 then go := false else x := y
    done; !x
  end
