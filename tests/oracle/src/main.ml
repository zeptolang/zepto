(* oracle run|check|test PATH [arguments]
   Exit codes: 0 fine, 1 the program failed while running, 2 refused, 77 not supported here, 70 a fault of this interpreter *)
open Ast
open Value
open Check
let rec files p =
  if Sys.is_directory p then
    List.concat_map (fun f -> if f.[0] = '.' then [] else
                        let q = Filename.concat p f in if Sys.is_directory q || Filename.check_suffix f ".zepto" then files q else [])
      (let a = Sys.readdir p in Array.sort compare a; Array.to_list a)
  else [ p ]
let where = ref ""
let load paths = List.concat_map (fun p -> where := p; List.map (fun d -> p, d) (Parser.file (In_channel.with_open_bin p In_channel.input_all))) paths
let inits : (gstate * (unit -> value)) list ref = ref []
let tests = ref []
let program decls =
  let all f = List.iter (fun (p, d) -> where := p; f d) decls in
  let once ln n = if Hashtbl.mem types n || Hashtbl.mem funcs n || Hashtbl.mem gvars n then refuse ln "%s is declared twice" n in
  (* names of types *)
  all (function
      | DStruct (n, _, _, ln) -> once ln n; Hashtbl.replace types n (S { sname = n; fields = [||] })
      | DEnum (n, _, _, ln) -> once ln n; Hashtbl.replace types n (E { ename = n; variants = [||]; json = false })
      | DType (n, t, ln) -> once ln n; Hashtbl.replace types n (A (t, ln)) | _ -> ());
  if not (Hashtbl.mem types "Json") then begin
    let e = { ename = "Json"; variants = [||]; json = true } in
    let j = TEnum e in
    e.variants <- [| "JNull", [||]; "JBool", [| "value", TBool |]; "JInt", [| "value", TInt |]; "JFloat", [| "value", TFloat |];
                     "JStr", [| "value", TStr |]; "JList", [| "items", TList j |]; "JMap", [| "items", TMap (TStr, j) |] |];
    Hashtbl.replace types "Json" (E e)
  end;
  let dup ln l = ignore (List.fold_left (fun s n -> if List.mem n s then refuse ln "%s is declared twice" n; n :: s) [] l) in
  let bodies = ref [] in
  let mets tn self ms fields =
    List.iter (fun f ->
        if List.mem f.fname fields then refuse f.fln "%s is a field too" f.fname;
        if Hashtbl.mem methods (tn, f.fname) then refuse f.fln "%s is declared twice" f.fname;
        let g = signature f in
        Hashtbl.replace methods (tn, f.fname) g; bodies := (!where, g, f, if f.self then Some self else None) :: !bodies;
        if not f.self then Hashtbl.replace statics (tn, f.fname) ()) ms in
  let n_g = ref 0 and gl = ref [] in
  all (function
      | DStruct (n, fs, ms, ln) ->
        let s = match Hashtbl.find types n with S s -> s | _ -> assert false in
        dup ln (List.map (fun f -> f.pn) fs);
        s.fields <- Array.of_list (List.map (fun f -> let t = resolve ln f.pt in
                                              { fn = f.pn; fraw = t; fty = strip t; fdef = Option.map (fun e -> default ln e t) f.pd; needs = false }) fs)
      | DEnum (n, vs, ms, ln) ->
        let e = match Hashtbl.find types n with E e -> e | _ -> assert false in
        dup ln (List.map fst vs);
        if vs = [] then refuse ln "an enum without variants";
        e.variants <- Array.of_list (List.map (fun (v, a) -> dup ln (List.map (fun p -> p.pn) a);
            Hashtbl.replace variant_defaults (n, v) (Array.of_list (List.map (fun p -> Option.map (fun e -> default ln e (resolve ln p.pt)) p.pd) a));
            v, Array.of_list (List.map (fun p -> p.pn, resolve ln p.pt) a)) vs)
      | DType (_, t, ln) -> ignore (resolve ln t)
      | _ -> ());
  Hashtbl.iter (fun _ t -> match t with E e -> Array.iteri (fun i (v, _) -> Hashtbl.add variants v (e, i)) e.variants | _ -> ()) types;
  List.iter (fun (ln, t) -> need_key ln t) !keys_seen;
  all (function
      | DFn f -> once f.fln f.fname;
        if f.self then refuse f.fln "self outside of a type";
        let g = signature f in Hashtbl.replace funcs f.fname g; bodies := (!where, g, f, None) :: !bodies
      | DStruct (n, fs, ms, _) -> mets n (match Hashtbl.find types n with S s -> TStruct s | _ -> assert false) ms (List.map (fun f -> f.pn) fs)
      | DEnum (n, _, ms, _) -> mets n (match Hashtbl.find types n with E e -> TEnum e | _ -> assert false) ms []
      | DLet (n, t, e, ln) -> once ln n;
        let i = !n_g in incr n_g;
        let w = !where in
        let slots = ref 0 in
        let made = lazy (
          let old = !where in where := w;
          let env = new_env slots TUnit in
          let r = match t with
            | Some t -> let raw = resolve ln t in checkr env e raw, strip raw
            | None -> let k = ln, n in
              let x, t = loose_let env (Hashtbl.find_opt found_types k) e in
              if t = TUnit || t = TNever then ignore (settled ln t);
              if unclear t then Hashtbl.replace gloose n k; x, t in
          where := old; r) in
        let ty = lazy (match t with Some t -> strip (resolve ln t)
                                  | None -> try snd (Lazy.force made) with Lazy.Undefined -> refuse ln "%s depends on itself" n) in
        Hashtbl.replace gvars n (i, ty);
        gl := (made, { gv = Unit; st = 0; gname = n; init = (fun () -> eval (Array.make !slots dummy) (fst (Lazy.force made))) }) :: !gl
      | DTest (n, b, ln) ->
        let w = !where in
        let slots = ref 0 in
        tests := (n, lazy (where := w; let s, _ = block (new_env slots TUnit) b in fun () -> run (Array.make !slots dummy) s)) :: !tests
      | _ -> ());
  Hashtbl.iter (fun (tn, m) g -> if m = "str" && g.ps = [||] && g.rt = TStr then Hashtbl.replace str_hook tn (fun v -> Lib.tos (g.go [| v |]))) methods;
  globals := Array.of_list (List.rev_map snd !gl);
  List.iter (fun (m, _) -> ignore (Lazy.force m)) (List.rev !gl);
  List.iter (fun (w, g, f, self) ->
      where := w;
      let slots = ref 0 in
      let env = new_env slots TUnit in
      let env = { env with ret = { known = Some g.rt; got = [] } } in
      let me = match self with Some t -> [| declare f.fln env "self" t |] | None -> [||] in
      let ps, x = body env g f in
      let ps = Array.append me ps in
      g.go <- (fun a -> let fr = Array.make !slots dummy in
                Array.iteri (fun i s -> fr.(s) <- ref a.(i)) ps;
                try eval fr x with Ret v -> v)) (List.rev !bodies);
  List.iter (fun (_, t) -> ignore (Lazy.force t)) (List.rev !tests);
  while !pending <> [] do let l = !pending in pending := []; List.iter (fun f -> f ()) (List.rev l) done;
  List.iter (fun (ln, t) -> need_key ln t) !keys_seen

(* UNCLEAR 36: globals in source order, a later one is worked out when it is needed *)
let rec whole decls = try program decls with Retype (k, t) ->
  Hashtbl.replace found_types k t;
  Hashtbl.reset types; Hashtbl.reset funcs; Hashtbl.reset methods; Hashtbl.reset variants; Hashtbl.reset gvars; Hashtbl.reset gloose;
  Hashtbl.reset variant_defaults; Hashtbl.reset statics; Hashtbl.reset str_hook; keys_seen := []; pending := []; tests := [];
  whole decls
let start_globals () = Array.iter (fun g -> g.st <- 0; g.gv <- Unit) !globals; Array.iteri (fun i _ -> ignore (global i)) !globals
let stop c = flush_out (); exit c
(* UNCLEAR 25: exit code 1, words of run-time errors; UNCLEAR 41: too deep a recursion is an ordinary error *)
(* gives the message of a failure *)
let attempt f = match f () with
  | () -> None | exception Fail m -> Some m | exception Stack_overflow -> Some "stack overflow"
  | exception Out_of_memory -> Some "out of memory"
let () =
  Random.self_init ();
  set_binary_mode_in stdin true; set_binary_mode_out stdout true;
  match Array.to_list Sys.argv with
  | _ :: ("run" | "check" | "test" as cmd) :: path :: rest ->
    (try
       whole (load (files path));
       if cmd = "check" then stop 0;
       if cmd = "run" then begin
         let m = match Hashtbl.find_opt funcs "main" with
           | Some m when m.ps = [||] && m.rt = TUnit -> m
           | Some _ -> refuse 0 "main takes nothing and gives nothing" | None -> refuse 0 "there is no fn main()" in
         program_args := rest;
         match attempt (fun () -> start_globals (); ignore (m.go [||])) with
         | None -> stop 0
         | Some m -> flush_out (); prerr_endline ("runtime error: " ^ m); exit 1
       end else begin
         let want = match rest with [] -> "" | w :: _ -> w in
         let bad = ref 0 in
         List.iter (fun (n, t) -> if find_from n want 0 >= 0 then
                       match attempt (fun () -> start_globals (); (Lazy.force t) ()) with
                       | None -> flush_out (); print_endline ("ok " ^ n)
                       | Some m -> incr bad; flush_out (); print_endline ("FAILED " ^ n ^ ": " ^ m)) (List.rev !tests);
         stop (if !bad > 0 then 1 else 0)
       end
     with
     | Refused (l, m) -> Printf.eprintf "refused: %s:%d: %s\n" !where l m; exit 2
     | Unsupported (l, m) -> Printf.eprintf "not supported: %s:%d: %s\n" !where l m; exit 77
     | Exit_now c -> stop c
     | (Failure _ | Not_found | Invalid_argument _ | Match_failure _ | Assert_failure _ | Division_by_zero | Ret _ | Brk | Cont) as e ->
       flush_out (); Printf.eprintf "FAULT OF THE ORACLE: %s\n" (Printexc.to_string e); exit 70)
  | _ -> prerr_endline "usage: oracle run|check|test PATH [arguments]"; exit 64
