(* Lean 4.36 ConstantInfo, Expr, Level and Name. Layout based on
   slean-olean/decode.rs. Addresses are unique only within one module. *)
open Env
open Term
open Compact

type names = { image : image; table : string Ids.t }
type source = {
  path : string;
  names : names;
  imports : string list;
  header : Module_header.import list;
  modular : bool;
  entries : int;
  constants : (string * int * bool) iarray;
}

let rec name s ptr =
  if ptr = 1 then "" else
  match Ids.find_opt s.table ptr with
  | Some n -> n
  | None ->
      let o = locate s.image ptr in
      if o.fields <> 2 || (o.tag <> 1 && o.tag <> 2) then fail "invalid Name at 0x%x" ptr;
      let prefix = name s (field o 0) in
      let part =
        if o.tag = 1 then Env.name_part (string s.image (field o 1))
        else begin
          let n = String.get_int64_le o.region.data (o.pos+16) in
          if Int64.logand n 1L = 0L then fail "invalid numeric name";
          Int64.to_string (Int64.shift_right_logical n 1)
        end in
      let n = if prefix = "" then part else prefix ^ "." ^ part in
      Ids.add s.table ptr n; n

(* Name.isInternal tests the original components. Quoted strings can
   themselves contain dots, including a dot followed by an underscore. *)
let rec internal img p =
  if p = 1 then false else
  let o = locate img p in
  (o.tag = 1 && String.starts_with ~prefix:"_" (string img (field o 1))) ||
  internal img (field o 0)

let at path f =
  try f () with
  | Failure s | Invalid_argument s -> fail "%s: %s" path s
  | Stack_overflow -> fail "%s: object nesting too deep" path

let imports_of names root =
  let image = names.image in
  Iarray.to_list (array image (field root 0)) |> List.map (fun p ->
    let o = ctor image p 1 in
    Module_header.{id=name names (field o 0); all=bool o 0; exported=bool o 1; meta=bool o 2})

let read_root path image root =
  let names = {image;table=Ids.create 256} in
  let header = imports_of names root in
  let imports = List.map (fun i -> i.Module_header.id) header in
  let keys = array image (field root 1) and values = array image (field root 2) in
  if Iarray.length keys <> Iarray.length values then fail "constant array length mismatch";
  let constants = Iarray.mapi (fun i p ->
    let key = name names p in
    key,Iarray.get values i,internal image p) keys in
  {path;names;imports;header;modular=bool root 0;constants;entries=field root 4}

let read path = at path (fun () ->
  let image,root = open_module path in
  read_root path image root)

let public src = at src.path (fun () ->
  let main = List.hd (List.rev src.names.image) in
  let result = read_root src.path [main] (ctor [main] main.root 5) in
  if result.header<>src.header || result.modular<>src.modular then
    fail "inconsistent module headers";
  result)

type decoder = {
  src : source;
  arena : arena;
  levels : Level.t Ids.t;
  exprs : Term.t Ids.t;
  hidden : binder list Ids.t;
}

let create src index count =
  let arena = {(arena ~shared:true) with next=index;step=count} in
  {src;arena;levels=Ids.create 64;exprs=Ids.create 512;hidden=Ids.create 64}

let rec level d p =
  if p = 1 then Level.Zero else
  match Ids.find_opt d.levels p with
  | Some l -> l
  | None ->
      let o = locate d.src.names.image p in
      let child i = level d (field o i) in
      let l = match o.tag,o.fields with
        | 0,0 -> Level.Zero
        | 1,1 -> Succ (child 0)
        | 2,2 -> Max (child 0,child 1)
        | 3,2 -> Imax (child 0,child 1)
        | 4,1 -> Param (name d.src.names (field o 0))
        | _ -> fail "invalid level at 0x%x" p in
      Ids.add d.levels p l; l

let binders d t = Option.value ~default:[] (Ids.find_opt d.hidden t.id)

let rec expr d p =
  match Ids.find_opt d.exprs p with
  | Some e -> e
  | None ->
      let s = d.src.names in
      let o = locate s.image p in
      let child i = expr d (field o i) in
      let mk = make d.arena in
      let e = match o.tag,o.fields with
        | 0,1 -> mk (Bound (small o 0))
        | 3,1 -> mk (Sort (level d (field o 0)))
        | 4,2 -> mk (Const (name s (field o 0),list s.image (level d) (field o 1)))
        | 5,2 -> mk (App (child 0,child 1))
        | (6|7),3 ->
            let k = match byte o 8 with
              | 0 -> Explicit | 1 -> Implicit | 2 -> Strict | 3 -> Instance
              | _ -> fail "invalid binder info" in
            let dom = child 1 and body = child 2 in
            if o.tag = 6 then mk (Lam (dom,body)) else
            let t = mk (Pi (dom,body)) in
            let bs = Env.cons k (binders d body) in
            if bs <> [] then Ids.add d.hidden t.id bs;
            t
        | 8,4 -> ignore (bool o 8); mk (Let (child 1,child 2,child 3))
        | 9,1 ->
            let lit = locate s.image (field o 0) in
            (match lit.tag,lit.fields with
             | 0,1 -> mk (Nat (literal_nat s.image lit))
             | 1,1 -> mk (Str (string s.image (field lit 0)))
             | _ -> fail "invalid literal at 0x%x" p)
        | 10,2 -> child 1
        | 11,3 -> mk (Proj (name s (field o 0),small o 1,child 2))
        | _ -> fail "invalid or open Expr %d/%d at 0x%x" o.tag o.fields p in
      Ids.add d.exprs p e; e

let hints img = function
  | 1 -> 0 | 3 -> max_int
  | ptr ->
      let o = locate img ptr in
      check o 2 0;
      u32 o 0

type safety = Safe | Unsafe | Partial
type header = { tag : int; value : obj; safety : safety }

let header src ptr =
  let img = src.names.image in
  let ci = locate img ptr in
  let tag = ci.tag in
  if tag > 7 || ci.fields <> 1 then fail "invalid ConstantInfo at 0x%x" ptr;
  let count = match tag with
    | 0 | 4 -> 1 | 1 -> 4 | 2 | 3 -> 3 | 5 -> 6 | 6 -> 5 | _ -> 7 in
  let value = ctor img (field ci 0) count in
  let safety = match tag with
    | 1 -> (match byte value 0 with
        | 0 -> Unsafe | 1 -> Safe | 2 -> Partial | _ -> fail "invalid definition safety")
    | 0 | 3 | 6 -> if bool value 0 then Unsafe else Safe
    | 5 | 7 -> if bool value 1 then Unsafe else Safe
    | _ -> Safe in
  {tag;value;safety}

type constant = { decl : decl; all : string list }

let constant d key h =
  let s = d.src.names and v = h.value in
  let names ptr = list s.image (name s) ptr in
  let cv = ctor s.image (field v 0) 3 in
  let id = name s (field cv 0) in
  if id <> key || id = "" then fail "invalid constant key %s for %s" key id;
  let params = names (field cv 1) in
  if List.length params <> List.length (List.sort_uniq String.compare params) then
    fail "duplicate universe parameter";
  let ty = expr d (field cv 2) in
  let nat = small v and ns i = names (field v i) in
  let kind,all = match h.tag with
    | 0 -> Axiom,[]
    | 1 -> Definition (hints s.image (field v 2),expr d (field v 1)),ns 3
    | 2 -> Theorem (expr d (field v 1)),ns 2
    | 3 -> Opaque (expr d (field v 1)),ns 2
    | 4 ->
        let expected = match byte v 0 with
          | 0 -> "Quot" | 1 -> "Quot.mk" | 2 -> "Quot.lift" | 3 -> "Quot.ind"
          | _ -> fail "invalid quotient kind" in
        if id <> expected then fail "incorrect name for %s" expected;
        Quotient,[]
    | 5 -> Inductive {params=nat 1;indices=nat 2;all=ns 3;ctors=ns 4;nested=nat 5;
                      recursive=bool v 0;reflexive=bool v 2},[]
    | 6 -> Constructor {parent=name s (field v 1);index=nat 2;params=nat 3;fields=nat 4},[]
    | 7 ->
        let rule ptr =
          let o = ctor s.image ptr 3 in
          {ctor=name s (field o 0);fields=small o 1;rhs=expr d (field o 2)} in
        let params = nat 2 and motives = nat 4 and minors = nat 5 in
        Recursor {params;indices=nat 3;motives;minors;prefix=params+motives+minors;
                  k=bool v 0;rules=list s.image rule (field v 6);all=ns 1},[]
    | _ -> fail "invalid constant kind" in
  (* Keep names on the declaration, outside kernel equality. For field
     defaults only the helper's lambda prefix consists of dependencies. *)
  let rec labels tag p =
    let o = locate s.image p in
    if o.tag=tag && o.fields=3 then name s (field o 0) :: labels tag (field o 2)
    else if o.tag=10 && o.fields=2 then labels tag (field o 1)
    else [] in
  let labels = if h.tag=1 && String.ends_with ~suffix:"._default" key
    then labels 6 (field v 1) else labels 7 (field cv 2) in
  {decl={name=id;params;binders=binders d ty;labels;domains=Env.domains (binders d) ty;body_binders=Env.body_binders (binders d) kind;synth_order=[];ty;kind;line=0};all}
