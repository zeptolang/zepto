exception Refused of int * string          (* SPEC.md forbids the program *)
exception Unsupported of int * string      (* left out of this interpreter *)
let refuse ln fmt = Printf.ksprintf (fun s -> raise (Refused (ln, s))) fmt
let unsupported ln fmt = Printf.ksprintf (fun s -> raise (Unsupported (ln, s))) fmt

type rule = {
  lo : float option; hi : float option;   (* length, value or number of elements *)
  re : string option; oneof : string list; date : bool; datetime : bool }

type texpr =
  | TyName of string | TyList of texpr | TyMap of texpr * texpr | TySet of texpr
  | TyTuple of texpr list | TyOpt of texpr | TyFn of texpr list * texpr option
  | TyRule of texpr * rule

type expr = { d : desc; ln : int }
and desc =
  | EInt of int64 | EBig of string | EFloat of float | EStr of string | EBool of bool | ENone
  | EName of string
  | EF of bool * fpart list               (* true: html"..." *)
  | EList of expr list | ETuple of expr list | ESet of expr list | EMap of (expr * expr) list
  | EListC of expr * clause list | ESetC of expr * clause list | EMapC of expr * expr * clause list
  | EUn of string * expr | EBin of string * expr * expr
  | ECmp of expr * (string * expr) list
  | EAnd of expr * expr | EOr of expr * expr | ENot of expr | ECoal of expr * expr
  | EField of expr * string | EIndex of expr * expr
  | ESlice of expr * expr option * expr option * expr option
  | ECall of expr * (string option * expr) list
  | EUnwrap of expr
  | ELam of (string * texpr option) list * lambody
  | EIf of expr * block * block option
  | EMatch of expr * arm list
and lambody = LExpr of expr | LBlock of block
and fpart = Lit of string | Hole of expr * fpart list option
and clause = CFor of target * expr | CIf of expr
and target = TgName of string | TgTuple of target list
and arm = { pats : pat; guard : expr option; body : block; aln : int }
and pat =
  | PWild | PName of string | PNone | PLit of expr | PVariant of string option * string * pat list
  | PTuple of pat list | PAlt of pat list
and block = stmt list
and stmt = { s : sdesc; sl : int }
and sdesc =
  | SExpr of expr
  | SLet of target * texpr option * expr
  | SAssign of expr * expr
  | SAug of string * expr * expr
  | SReturn of expr option | SBreak | SContinue
  | SWhile of expr * block | SFor of target * expr * block
  | STry of block * string * block
  | SFn of fndecl
  | SAssert of expr * expr option
and param = { pn : string; pt : texpr; pd : expr option }
and fndecl = { fname : string; self : bool; params : param list; ret : texpr option; fbody : block; fln : int }

type top =
  | DFn of fndecl
  | DStruct of string * param list * fndecl list * int
  | DEnum of string * (string * (string * texpr) list) list * fndecl list * int
  | DType of string * texpr * int
  | DLet of string * texpr option * expr * int
  | DTest of string * block * int
