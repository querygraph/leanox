(* Constructor layouts as Lean's compiler fixed them: the entries of
   Lean.Compiler.LCNF.ctorLayoutExt in a module's .olean (LCNF
   ToImpureType, setCtorLayout). Native ports of Lean code read and
   build Lean objects with these offsets, never with offsets written by
   hand, so they follow Lean's representation from release to release. *)
open Compact

(* CtorFieldInfo: where each constructor field lives. *)
type field =
  | Erased
  | Object of int          (* object field index *)
  | Usize of int           (* usize slot *)
  | Scalar of int * int    (* size in bytes, offset in the scalar area *)
  | Void
  | Spilled of int * int   (* spill depth, index in that spill object *)

type t = {
  name : string;           (* the constructor *)
  cidx : int;
  size : int;              (* object fields *)
  usize : int;
  ssize : int;             (* scalar bytes *)
  fields : field array;    (* in the constructor's field order *)
}

let extension = "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt"

let field img p =
  (* Nullary alternatives are boxed scalars: erased 0, void 4. *)
  if p land 1 = 1 then match p lsr 1 with
    | 0 -> Erased | 4 -> Void
    | n -> fail "invalid CtorFieldInfo scalar %d" n
  else
    let o = locate img p in
    match o.tag with
    | 1 -> check o 1 2; Object (small o 0)
    | 2 -> check o 2 1; Usize (small o 0)
    | 3 -> check o 3 3; Scalar (small o 0,small o 1)
    | 5 -> check o 5 3; Spilled (small o 0,small o 1)
    | t -> fail "invalid CtorFieldInfo tag %d at 0x%x" t p

let layout name img p =
  let l = ctor img p 2 in
  let info = ctor img (Compact.field l 0) 5 in
  { name = name (Compact.field info 0); cidx = small info 1; size = small info 2;
    usize = small info 3; ssize = small info 4;
    fields = Iarray.to_array (Iarray.map (field img) (array img (Compact.field l 1))) }

(* The layouts a module's .olean records, by constructor name. *)
let read path =
  Olean_decode.at path (fun () ->
    let img,root = open_module ~view:`Public path in
    let name,entries = Olean_decode.extensions img root in
    Iarray.to_list entries |> List.concat_map (fun p ->
      let entry = ctor img p 2 in
      if name (Compact.field entry 0) <> extension then []
      else Iarray.to_list (array img (Compact.field entry 1)) |> List.map (fun q ->
        let pair = ctor img q 2 in
        name (Compact.field pair 0),layout name img (Compact.field pair 1))))

let show_field = function
  | Erased -> "erased" | Void -> "void"
  | Object i -> Printf.sprintf "obj@%d" i
  | Usize i -> Printf.sprintf "usize@%d" i
  | Scalar (n,off) -> Printf.sprintf "scalar#%d@%d" n off
  | Spilled (d,i) -> Printf.sprintf "obj@%d.%d" d i

(* The constructors of a module with their field names: the binder names
   of each constructor's type after its parameters, in field order, which
   is the order of [fields]. *)
let named path =
  let src = Olean_decode.read path in
  let decoder = Olean_decode.create src 0 1 in
  let layouts = read path in
  List.filter_map (fun (ctor,l) ->
    Iarray.find_map (fun (key,ptr,_) ->
      if key <> ctor then None else
      let d = (Olean_decode.constant decoder key (Olean_decode.header src ptr)).decl in
      match d.kind with
      | Env.Constructor {params;fields;_} when List.length d.labels = params + fields ->
          Some (ctor,(List.filteri (fun i _ -> i >= params) d.labels,l))
      | _ -> None) src.constants) layouts
