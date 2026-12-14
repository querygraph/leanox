(* Lean 4.36 IR as plain immutable data, decoded from the compacted
   Lean.IR.declMapExt entries of a module's .ir companion. The shapes
   follow src/Lean/Compiler/IR/Basic.lean. Decoding is strict: an object
   with an unexpected tag or field count is an error, never a guess.
   A decoded module holds no reference to the file image, so domains can
   share it freely. *)
open Compact

type ty =
  | Float | Float32 | UInt8 | UInt16 | UInt32 | UInt64 | USize
  | Erased | Object | TObject | Tagged | Void
  | Struct of string option * ty iarray
  | Union of string * ty iarray

type arg = Var of int | Irrelevant
type ctor = { name : string; cidx : int; size : int; usize : int; ssize : int }
type param = { x : int; borrow : bool; ty : ty }

type expr =
  | Ctor of ctor * arg iarray
  | Reset of int * int
  | Reuse of int * ctor * bool * arg iarray
  | Proj of int * int
  | UProj of int * int
  | SProj of int * int * int
  | Fap of string * arg iarray
  | Pap of string * arg iarray
  | Ap of int * arg iarray
  | Box of ty * int
  | Unbox of int
  | Num of Z.t
  | Str of string
  | IsShared of int

type body =
  | Let of int * ty * expr * body
  | Join of int * param iarray * body * body
  | Set of int * int * arg * body
  | SetTag of int * int * body
  | USet of int * int * int * body
  | SSet of int * int * int * int * ty * body
  | Inc of int * int * body
  | Dec of int * int * body
  | Del of int * body
  | Case of string * int * ty * alt iarray
  | Ret of arg
  | Jump of int * arg iarray
  | Unreachable
and alt = Alt of ctor * body | Default of body

type decl = {
  id : string;
  params : param iarray;
  result : ty;
  (* An extern has no body here. The runtime must supply it. *)
  code : body option;
}

type t = { path : string; decls : decl iarray }

let scalar p = if p land 1 = 1 then Some (p lsr 1) else None

let decode_decls image name entries =
  let nat o i = small o i in
  let many f p = Iarray.map f (array image p) in
  let rec ty p = match scalar p with
    | Some 0 -> Float | Some 1 -> UInt8 | Some 2 -> UInt16 | Some 3 -> UInt32
    | Some 4 -> UInt64 | Some 5 -> USize | Some 6 -> Erased | Some 7 -> Object
    | Some 8 -> TObject | Some 9 -> Float32 | Some 12 -> Tagged | Some 13 -> Void
    | Some n -> fail "unknown IR type %d" n
    | None ->
        let o = locate image p in
        match o.tag with
        | 10 ->
            check o 10 2;
            let owner = match scalar (field o 0) with
              | Some 0 -> None
              | _ -> Some (name (field (locate image (field o 0)) 0)) in
            Struct (owner,many ty (field o 1))
        | 11 -> check o 11 2; Union (name (field o 0),many ty (field o 1))
        | t -> fail "unknown IR type constructor %d" t in
  let arg p = match scalar p with
    | Some 1 -> Irrelevant
    | Some n -> fail "unknown IR argument %d" n
    | None -> Var (nat (ctor image p 1) 0) in
  let args = many arg in
  let info p =
    let o = ctor image p 5 in
    {name=name (field o 0);cidx=nat o 1;size=nat o 2;usize=nat o 3;ssize=nat o 4} in
  let param p =
    let o = ctor image p 2 in
    {x=nat o 0;ty=ty (field o 1);borrow=bool o 0} in
  let expr p =
    let o = locate image p in
    let shape n = check o o.tag n in
    match o.tag with
    | 0 -> shape 2; Ctor (info (field o 0),args (field o 1))
    | 1 -> shape 2; Reset (nat o 0,nat o 1)
    | 2 -> shape 3; Reuse (nat o 0,info (field o 1),bool o 0,args (field o 2))
    | 3 -> shape 2; Proj (nat o 0,nat o 1)
    | 4 -> shape 2; UProj (nat o 0,nat o 1)
    | 5 -> shape 3; SProj (nat o 0,nat o 1,nat o 2)
    | 6 -> shape 2; Fap (name (field o 0),args (field o 1))
    | 7 -> shape 2; Pap (name (field o 0),args (field o 1))
    | 8 -> shape 2; Ap (nat o 0,args (field o 1))
    | 9 -> shape 2; Box (ty (field o 0),nat o 1)
    | 10 -> shape 1; Unbox (nat o 0)
    | 11 ->
        shape 1;
        let lit = locate image (field o 0) in
        (match lit.tag with
         | 0 -> check lit 0 1; Num (literal_nat image lit)
         | 1 -> check lit 1 1; Str (string image (field lit 0))
         | t -> fail "unknown IR literal %d" t)
    | 12 -> shape 1; IsShared (nat o 0)
    | t -> fail "unknown IR expression %d" t in
  let rec body p = match scalar p with
    | Some 12 -> Unreachable
    | Some n -> fail "unknown IR statement %d" n
    | None ->
        let o = locate image p in
        let shape n = check o o.tag n in
        let next i = body (field o i) in
        match o.tag with
        | 0 -> shape 4; Let (nat o 0,ty (field o 1),expr (field o 2),next 3)
        | 1 -> shape 4; Join (nat o 0,many param (field o 1),next 2,next 3)
        | 2 -> shape 4; Set (nat o 0,nat o 1,arg (field o 2),next 3)
        | 3 -> shape 3; SetTag (nat o 0,nat o 1,next 2)
        | 4 -> shape 4; USet (nat o 0,nat o 1,nat o 2,next 3)
        | 5 -> shape 6; SSet (nat o 0,nat o 1,nat o 2,nat o 3,ty (field o 4),next 5)
        | 6 -> shape 3; Inc (nat o 0,nat o 1,next 2)
        | 7 -> shape 3; Dec (nat o 0,nat o 1,next 2)
        | 8 -> shape 2; Del (nat o 0,next 1)
        | 9 ->
            shape 4;
            let alt p =
              let a = locate image p in
              match a.tag with
              | 0 -> check a 0 2; Alt (info (field a 0),body (field a 1))
              | 1 -> check a 1 1; Default (body (field a 0))
              | t -> fail "unknown IR alternative %d" t in
            Case (name (field o 0),nat o 1,ty (field o 2),many alt (field o 3))
        | 10 -> shape 1; Ret (arg (field o 0))
        | 11 -> shape 2; Jump (nat o 0,args (field o 1))
        | t -> fail "unknown IR statement constructor %d" t in
  let decl p =
    let o = locate image p in
    match o.tag with
    | 0 ->
        check o 0 5;
        {id=name (field o 0);params=many param (field o 1);result=ty (field o 2);
         code=Some (body (field o 3))}
    | 1 ->
        check o 1 4;
        {id=name (field o 0);params=many param (field o 1);result=ty (field o 2);code=None}
    | t -> fail "unknown IR declaration %d" t in
  many decl entries

(* Read FILE.ir with its FILE.ir.sig. Report failures with the path. *)
let load path =
  try
    if not (Filename.check_suffix path ".ir") then fail "expected an .ir file";
    let impl = part path and signature = part (path ^ ".sig") in
    if signature.base + String.length signature.data > impl.base then
      fail "overlapping IR companions";
    let image = [impl;signature] in
    let src = Olean_decode.read_root path image (ctor image impl.root 5) in
    let name = Olean_decode.name src.names in
    let found = ref [] in
    Iarray.iter (fun p ->
      let entry = ctor image p 2 in
      if name (field entry 0)="Lean.IR.declMapExt" then
        found := decode_decls image name (field entry 1) :: !found) (array image src.entries);
    let decls = match !found with
      | [] -> [::]
      | [ds] -> ds
      | _ -> fail "repeated Lean.IR.declMapExt entry" in
    {path;decls},src.header
  with Failure msg -> fail "%s: %s" path msg
