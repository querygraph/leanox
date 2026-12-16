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

(* A constructor stores its USize words first, followed by packed
   scalars. Compute the rounded size once, before executing the IR. *)
let scalar_words (c:ctor) =
  if c.usize < 0 || c.usize > Sys.max_array_length
     || c.ssize < 0 || c.ssize > Sys.max_string_length then
    fail "invalid scalar area for constructor %s" c.name;
  c.usize + (c.ssize + 7) / 8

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
  (* An extern has no body here. The runtime supplies it, or a Lean
     definition exported under the same symbol does. *)
  code : body option;
  symbol : string option;
}

(* A module's IR: its declarations, the symbols it exports, the modules
   it imports, and its initializers in declaration order: a declaration
   with the function whose result becomes its value, or alone for an
   IO Unit action. A declaration is decoded when first asked for, from
   the module's file read once and kept: a program links thousands of
   modules and runs a small part of them, and the file is one block to
   the collector where its decoded declarations are millions. *)
type entry = { id : string; decode : unit -> decl }
type t = {
  path : string;
  decls : entry iarray;
  exports : (string * string) list;
  imports : string list;
  inits : (string * string option) list;
}

let scalar p = if p land 1 = 1 then Some (p lsr 1) else None

(* Lean.IR.Decl objects as declarations, over any view of Lean objects:
   compacted (a module's .ir) or runtime values (declarations the front
   end compiles, for evalConst). [name] decodes a Name; [decl ctx name]
   decodes one Lean.IR.Decl. *)
module Decls (O : Decode.OBJECTS) = struct
  let decl ctx name =
    let obj p = O.obj ctx p in
    let check o tag n p =
      if O.tag o <> tag || O.fields o <> n then
        fail "at %s expected constructor %d/%d, got %d/%d" (O.describe p) tag n (O.tag o) (O.fields o) in
    let ctor p n = let o = obj p in check o (O.tag o) n p; o in
    let nat o i =
      let p = O.field o i in
      if not (O.is_scalar p) then fail "expected a small Nat at %s" (O.describe p);
      O.small p in
    let bool o off = match O.byte o off with
      | 0 -> false | 1 -> true | _ -> fail "invalid boolean" in
    let scalar p = if O.is_scalar p then Some (O.small p) else None in
    let many f p = Iarray.map f (O.array ctx p) in
    let field = O.field in
    let rec ty p = match scalar p with
      | Some 0 -> Float | Some 1 -> UInt8 | Some 2 -> UInt16 | Some 3 -> UInt32
      | Some 4 -> UInt64 | Some 5 -> USize | Some 6 -> Erased | Some 7 -> Object
      | Some 8 -> TObject | Some 9 -> Float32 | Some 12 -> Tagged | Some 13 -> Void
      | Some n -> fail "unknown IR type %d" n
      | None ->
          let o = obj p in
          match O.tag o with
          | 10 ->
              check o 10 2 p;
              let owner = match scalar (field o 0) with
                | Some 0 -> None
                | _ -> Some (name (field (obj (field o 0)) 0)) in
              Struct (owner,many ty (field o 1))
          | 11 -> check o 11 2 p; Union (name (field o 0),many ty (field o 1))
          | t -> fail "unknown IR type constructor %d" t in
    let arg p = match scalar p with
      | Some 1 -> Irrelevant
      | Some n -> fail "unknown IR argument %d" n
      | None -> Var (nat (ctor p 1) 0) in
    let args = many arg in
    let info p =
      let o = ctor p 5 in
      {name=name (field o 0);cidx=nat o 1;size=nat o 2;usize=nat o 3;ssize=nat o 4} in
    let param p =
      let o = ctor p 2 in
      {x=nat o 0;ty=ty (field o 1);borrow=bool o 0} in
    let expr p =
      let o = obj p in
      let shape n = check o (O.tag o) n p in
      match O.tag o with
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
          let lp = field o 0 in
          let lit = obj lp in
          (match O.tag lit with
           | 0 -> check lit 0 1 lp; Num (O.nat ctx lit 0)
           | 1 -> check lit 1 1 lp; Str (O.string ctx (field lit 0))
           | t -> fail "unknown IR literal %d" t)
      | 12 -> shape 1; IsShared (nat o 0)
      | t -> fail "unknown IR expression %d" t in
    let rec body p = match scalar p with
      | Some 12 -> Unreachable
      | Some n -> fail "unknown IR statement %d" n
      | None ->
          let o = obj p in
          let shape n = check o (O.tag o) n p in
          let next i = body (field o i) in
          match O.tag o with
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
                let a = obj p in
                match O.tag a with
                | 0 -> check a 0 2 p; Alt (info (field a 0),body (field a 1))
                | 1 -> check a 1 1 p; Default (body (field a 0))
                | t -> fail "unknown IR alternative %d" t in
              Case (name (field o 0),nat o 1,ty (field o 2),many alt (field o 3))
          | 10 -> shape 1; Ret (arg (field o 0))
          | 11 -> shape 2; Jump (nat o 0,args (field o 1))
          | t -> fail "unknown IR statement constructor %d" t in
    let rec list f p =
      if O.is_scalar p then [] else
      let o = obj p in check o 1 2 p; f (field o 0) :: list f (field o 1) in
    fun p ->
      let o = obj p in
      match O.tag o with
      | 0 ->
          check o 0 5 p;
          {id=name (field o 0);params=many param (field o 1);result=ty (field o 2);
           code=Some (body (field o 3));symbol=None}
      | 1 ->
          check o 1 4 p;
          let entries = list (fun p -> match scalar p with
            | Some _ -> None
            | None ->
                let e = obj p in
                if O.tag e = 2 then (check e 2 2 p; Some (O.string ctx (field e 1))) else None)
              (* ExternAttrData has one field and is stored as that list. *)
              (field o 3) in
          {id=name (field o 0);params=many param (field o 1);result=ty (field o 2);code=None;
           symbol=List.find_map Fun.id entries}
      | t -> fail "unknown IR declaration %d" t
end

module Compacted = Decls (Olean_decode.Objects)
(* Index a module's declarations by name; decode each on demand. The
   module's names table is shared, so decoding holds the module's lock. *)
let index image name entries =
  let lock = Mutex.create () in
  Iarray.map (fun p ->
    {id=name (field (locate image p) 0);
     decode=(fun () -> Mutex.protect lock (fun () -> Compacted.decl image name p))})
    (array image entries)

let decoded m = Iarray.map (fun e -> e.decode ()) m.decls

(* Symbols a module exports with the export attribute, with the Lean
   definition behind each. They live in the module's main part. *)
let exports path =
  if not (Sys.file_exists path) then [] else
  let image = [part path] in
  let src = Olean_decode.read_root path image (ctor image (List.hd image).root 5) in
  let name = Olean_decode.name src.names in
  List.concat_map (fun p ->
    let entry = ctor image p 2 in
    if name (field entry 0) <> "Lean.exportAttr" then [] else
    List.map (fun p ->
      let pair = ctor image p 2 in
      name (field pair 1),name (field pair 0))
      (Iarray.to_list (array image (field entry 1))))
    (Iarray.to_list (array image src.entries))

(* The [builtin_init] and [init] entries of one module part, in
   declaration order (the attributes preserve it). *)
let init_entries image name entries =
  List.concat_map (fun p ->
    let entry = ctor image p 2 in
    let n = name (field entry 0) in
    if n <> "Lean.builtinInitAttr" && n <> "Lean.regularInitAttr" then [] else
    List.map (fun p ->
      let pair = ctor image p 2 in
      let init = name (field pair 1) in
      name (field pair 0),(if init = "" then None else Some init))
      (Iarray.to_list (array image (field entry 1))))
    (Iarray.to_list entries)

let olean_inits path =
  if not (Sys.file_exists path) then [] else
  let image = [part path] in
  let src = Olean_decode.read_root path image (ctor image (List.hd image).root 5) in
  init_entries image (Olean_decode.name src.names) (array image src.entries)

(* Read FILE.ir with its FILE.ir.sig. Report failures with the path. *)
let load path =
  try
    if not (Filename.check_suffix path ".ir") then fail "expected an .ir file";
    let impl = part path and signature = part (path ^ ".sig") in
    if signature.base + size signature.data > impl.base then
      fail "overlapping IR companions";
    let image = [impl;signature] in
    let src = Olean_decode.read_root path image (ctor image impl.root 5) in
    let name = Olean_decode.name src.names in
    let found = ref [] in
    Iarray.iter (fun p ->
      let entry = ctor image p 2 in
      if name (field entry 0)="Lean.IR.declMapExt" then
        found := index image name (field entry 1) :: !found) (array image src.entries);
    let decls = match !found with
      | [] -> [::]
      | [ds] -> ds
      | _ -> fail "repeated Lean.IR.declMapExt entry" in
    let olean = Filename.chop_suffix path ".ir" ^ ".olean" in
    (* Lean keeps [init] entries in the .ir too; the lists may overlap. *)
    let inits = olean_inits olean in
    let inits = inits @ List.filter (fun e -> not (List.mem e inits))
        (init_entries image name (array image src.entries)) in
    {path;decls;exports=exports olean;inits;
     imports=List.map (fun i -> i.Module_header.id) src.header},src.header
  with Failure msg -> fail "%s: %s" path msg

(* The declaration under the name [f id], calling [f g] for each g. *)
let rename f (d:decl) =
  let expr = function
    | Fap (g,ys) -> Fap (f g,ys)
    | Pap (g,ys) -> Pap (f g,ys)
    | e -> e in
  let rec body = function
    | Let (x,t,e,k) -> Let (x,t,expr e,body k)
    | Join (j,ps,v,k) -> Join (j,ps,body v,body k)
    | Set (x,i,y,k) -> Set (x,i,y,body k)
    | SetTag (x,c,k) -> SetTag (x,c,body k)
    | USet (x,i,y,k) -> USet (x,i,y,body k)
    | SSet (x,n,o,y,t,k) -> SSet (x,n,o,y,t,body k)
    | Inc (x,n,k) -> Inc (x,n,body k)
    | Dec (x,n,k) -> Dec (x,n,body k)
    | Del (x,k) -> Del (x,body k)
    | Case (t,x,ty,alts) ->
        Case (t,x,ty,Iarray.map (function Alt (c,k) -> Alt (c,body k) | Default k -> Default (body k)) alts)
    | (Ret _ | Jump _ | Unreachable) as b -> b in
  {d with id=f d.id;code=Option.map body d.code}

(* Text close to Lean's own IR format, for diagnostics and tools. *)
let show (d:decl) =
  let b = Buffer.create 256 in
  let pr fmt = Printf.bprintf b fmt in
  let rec ty = function
    | Float -> "float" | Float32 -> "float32" | UInt8 -> "u8" | UInt16 -> "u16"
    | UInt32 -> "u32" | UInt64 -> "u64" | USize -> "usize" | Erased -> "◾"
    | Object -> "obj" | TObject -> "tobj" | Tagged -> "tagged" | Void -> "void"
    | Struct (_,ts) -> "struct{" ^ types ts ^ "}"
    | Union (_,ts) -> "union{" ^ types ts ^ "}"
  and types ts = String.concat "," (List.map ty (Iarray.to_list ts)) in
  let arg = function Var x -> Printf.sprintf "x_%d" x | Irrelevant -> "◾" in
  let args ys = String.concat " " (List.map arg (Iarray.to_list ys)) in
  let info c = Printf.sprintf "ctor_%d[%s]%s" c.cidx c.name
      (if c.usize=0 && c.ssize=0 then "" else Printf.sprintf ".%d.%d" c.usize c.ssize) in
  let params ps = String.concat " " (List.map (fun p ->
    Printf.sprintf "(x_%d : %s%s)" p.x (if p.borrow then "@& " else "") (ty p.ty))
    (Iarray.to_list ps)) in
  let expr = function
    | Ctor (c,ys) -> info c ^ " " ^ args ys
    | Reset (n,x) -> Printf.sprintf "reset[%d] x_%d" n x
    | Reuse (x,c,_,ys) -> Printf.sprintf "reuse x_%d in %s %s" x (info c) (args ys)
    | Proj (i,x) -> Printf.sprintf "proj[%d] x_%d" i x
    | UProj (i,x) -> Printf.sprintf "uproj[%d] x_%d" i x
    | SProj (n,o,x) -> Printf.sprintf "sproj[%d, %d] x_%d" n o x
    | Fap (f,ys) -> f ^ " " ^ args ys
    | Pap (f,ys) -> "pap " ^ f ^ " " ^ args ys
    | Ap (x,ys) -> Printf.sprintf "x_%d %s" x (args ys)
    | Box (_,x) -> Printf.sprintf "box x_%d" x
    | Unbox x -> Printf.sprintf "unbox x_%d" x
    | Num n -> Z.to_string n
    | Str s -> Printf.sprintf "%S" s
    | IsShared x -> Printf.sprintf "isShared x_%d" x in
  let rec body pad = function
    | Let (x,t,e,k) -> pr "%slet x_%d : %s := %s;\n" pad x (ty t) (expr e); body pad k
    | Join (j,ps,v,k) ->
        pr "%sblock_%d %s :=\n" pad j (params ps); body (pad ^ "  ") v; body pad k
    | Set (x,i,y,k) -> pr "%sset x_%d[%d] := %s;\n" pad x i (arg y); body pad k
    | SetTag (x,c,k) -> pr "%ssetTag x_%d := %d;\n" pad x c; body pad k
    | USet (x,i,y,k) -> pr "%suset x_%d[%d] := x_%d;\n" pad x i y; body pad k
    | SSet (x,n,o,y,t,k) -> pr "%ssset x_%d[%d, %d] : %s := x_%d;\n" pad x n o (ty t) y; body pad k
    | Inc (x,n,k) -> pr "%sinc[%d] x_%d;\n" pad n x; body pad k
    | Dec (x,n,k) -> pr "%sdec[%d] x_%d;\n" pad n x; body pad k
    | Del (x,k) -> pr "%sdel x_%d;\n" pad x; body pad k
    | Case (_,x,t,alts) ->
        pr "%scase x_%d : %s of\n" pad x (ty t);
        Iarray.iter (function
          | Alt (c,k) -> pr "%s%s →\n" pad c.name; body (pad ^ "  ") k
          | Default k -> pr "%sdefault →\n" pad; body (pad ^ "  ") k) alts
    | Ret x -> pr "%sret %s\n" pad (arg x)
    | Jump (j,ys) -> pr "%sjmp block_%d %s\n" pad j (args ys)
    | Unreachable -> pr "%s⊥\n" pad in
  (match d.code with
   | Some code -> pr "def %s %s : %s :=\n" d.id (params d.params) (ty d.result); body "  " code
   | None -> pr "extern %s %s : %s\n" d.id (params d.params) (ty d.result));
  Buffer.contents b

(* Names and sizes of the extension entries in one module part. *)
let entries path =
  let image = [part path] in
  let src = Olean_decode.read_root path image (ctor image (List.hd image).root 5) in
  Iarray.to_list (Iarray.map (fun p ->
    let entry = ctor image p 2 in
    Olean_decode.name src.names (field entry 0),Iarray.length (array image (field entry 1)))
    (array image src.entries))
