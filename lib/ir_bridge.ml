(* Call compiled Lean code from the #eval renderer. Closed kernel terms
   of first-order data types become runtime values, the function runs in
   an IR machine, and the result becomes a term again. The conversion
   follows Lean's object layout: types and proofs are erased, a structure
   with one relevant field is that field, a constructor without relevant
   fields is its index. Anything the conversion does not understand makes
   the call unavailable, and reduction continues in the kernel.
   Only the renderer's checker uses this. Proof checking never does. *)
open Term
open Type_checker
open Ir_value

(* A runtime value with no kernel form, such as a Format, travels through
   terms as a fresh local of its type. The kernel leaves it stuck, and a
   later compiled call receives the value back. *)
type handles = (int,value) Hashtbl.t

exception Unsupported of string
let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt

type layout = Erased | Scalar of Ir.ty | Boxed

let scalar_type = function
  | "UInt8" | "Int8" | "Bool" -> Some Ir.UInt8
  | "UInt16" | "Int16" -> Some Ir.UInt16
  | "UInt32" | "Int32" | "Char" -> Some Ir.UInt32
  | "UInt64" | "Int64" -> Some Ir.UInt64
  | "USize" | "ISize" -> Some Ir.USize
  | "Float" -> Some Ir.Float
  | "Float32" -> Some Ir.Float32
  | _ -> None

(* Lean stores object fields first, then usize fields, then the other
   scalars by decreasing size, each group in declaration order. Offsets
   here count from the end of the usize fields, as in sset and sproj. *)
let scalar_bytes (t:Ir.ty) = match t with
  | UInt8 -> 1 | UInt16 -> 2 | UInt32 | Float32 -> 4 | _ -> 8

let scalar_offsets (types:Ir.ty list) =
  let words = List.length (List.filter ((=) Ir.USize) types) in
  let next = ref (8*words) and word = ref 0 in
  let offsets = Hashtbl.create 8 in
  List.iteri (fun i t -> if t = Ir.USize then (Hashtbl.add offsets i (8 * !word); incr word)) types;
  List.iter (fun size ->
    List.iteri (fun i (t:Ir.ty) ->
      if t <> USize && scalar_bytes t = size then begin
        Hashtbl.add offsets i !next; next := !next + size
      end) types) [8;4;2;1];
  List.mapi (fun i _ -> Hashtbl.find offsets i) types,!next

let inductive c name = match Env.Names.find_opt name c.env.names with
  | Some ({kind=Inductive i;_} as d) -> Some (d,i.params,i.indices,i.ctors)
  | _ -> None

let constructor c name = match Env.Names.find_opt name c.env.names with
  | Some ({kind=Constructor k;_} as d) -> d,k.index,k.params,k.fields
  | _ -> unsupported "%s is not a constructor" name

let is_sort c ty = match (whnf c ty).node with Sort _ -> true | _ -> false
let is_proof_type c ty = match (whnf c (infer c false ty)).node with
  | Sort Level.Zero -> true | _ -> false
let erased c ty = is_sort c ty || is_proof_type c ty

(* The field types of a constructor at the given parameters, each with
   whether the declaration names a type parameter directly. A field's
   type may mention earlier fields, so the caller supplies them in turn. *)
let fields c ctor us params count next =
  let d,_,nparams,nfields = constructor c ctor in
  if nfields <> count then unsupported "field count of %s" ctor;
  let ty = List.fold_left (fun ty p -> let _,b = pi c ty in inst c.a b p)
      (apply_levels c d us d.ty) params in
  let raw = let rec drop n t = if n = 0 then t else match t.node with
      | Pi (_,b) -> drop (n-1) b | _ -> unsupported "constructor type of %s" ctor in
    drop nparams d.ty in
  let rec walk i ty raw acc =
    if i = nfields then List.rev acc else
    let dom,body = pi c ty in
    let generic,raw_rest = match raw.node with
      | Pi ({node=Bound k;_},rest) -> k >= i,rest
      | Pi (_,rest) -> false,rest
      | _ -> false,raw in
    let field = next i dom generic in
    walk (i+1) (inst c.a body (fst field)) raw_rest (field::acc) in
  walk 0 ty raw []

let rec layout c ty =
  if erased c ty then Erased else
  match spine (whnf c ty) with
  | {node=Pi _;_},[] -> Boxed
  | {node=Const (name,_);_},_ when scalar_type name <> None -> Scalar (Option.get (scalar_type name))
  | {node=Const (("Nat"|"Int"|"String"|"Array"),_);_},_ -> Boxed
  | {node=Const (name,us);_},targs ->
      (match inductive c name with
       | Some (_,nparams,0,[ctor]) when List.length targs = nparams ->
           (* A structure with one relevant field is stored as that field. *)
           let x = fresh c.a ty in
           let _,_,_,count = constructor c ctor in
           let shapes = fields c ctor us targs count (fun i dom _ ->
             mk c (Proj (name,i,x)),layout c dom) in
           (match List.filter (fun (_,l) -> l <> Erased) shapes with
            | [_,l] -> l
            | _ -> Boxed)
       | Some (_,_,_,ctors) ->
           (* An enumeration is the smallest machine word for its size. *)
           let n = List.length ctors in
           if n > 1 && List.for_all (fun ctor -> let _,_,_,k = constructor c ctor in k = 0) ctors
           then Scalar (if n <= 256 then UInt8 else if n <= 65536 then UInt16 else UInt32)
           else Boxed
       | None -> unsupported "type %s" name)
  | _ -> unsupported "type %s" (show ty)

type t = {
  machine : Ir_eval.machine;
  handles : handles;
  unavailable : (string,unit) Hashtbl.t;
  mutable note : string;
}

let create program = {machine=Ir_eval.machine ~fuel:0 program;
                      unavailable=Hashtbl.create 64;note="";
                      handles=Hashtbl.create 16}

let string_of_chars cs =
  let b = Buffer.create 16 in
  List.iter (fun v -> Ir_runtime.push_char b (small "character" v)) cs;
  of_string (Buffer.contents b)

let rec encode t c ty term =
  let head,targs = spine (whnf c ty) in
  let value = whnf c term in
  match value.node with
  | Local (id,_) when Hashtbl.mem t.handles id -> Hashtbl.find t.handles id
  | _ ->
  match head.node,targs with
  | Const ("Nat",_),[] ->
      (match value.node with Nat n -> of_z n | _ -> unsupported "stuck natural number")
  | Const ("Int",_),[] ->
      (match spine value with
       | {node=Const ("Int.ofNat",_);_},[n] -> Integer.of_z (to_z (encode t c (const c "Nat") n))
       | {node=Const ("Int.negSucc",_);_},[n] ->
           Integer.of_z (Z.neg (Z.succ (to_z (encode t c (const c "Nat") n))))
       | _ -> unsupported "stuck integer")
  | Const ("String",_),[] ->
      (match spine value with
       | {node=Term.Str s;_},[] -> of_string s
       | {node=Const (("String.ofList"|"String.mk"),_);_},[cs] ->
           let list = mk c (App (mk c (Const ("List",[Level.Zero])),const c "Char")) in
           string_of_chars (list_of "string" (encode t c list cs))
       | _ -> unsupported "stuck string")
  | Const ("Array",us),[elt] ->
      (match spine value with
       | {node=Const ("Array.mk",_);_},[_;xs] ->
           let list = mk c (App (mk c (Const ("List",us)),elt)) in
           of_array (Array.of_list (list_of "array" (encode t c list xs)))
       | _ -> unsupported "stuck array")
  | Const (name,us),_ ->
      let _,nparams,_,ctors = match inductive c name with
        | Some i -> i | None -> unsupported "type %s" name in
      let ctor,args = match spine value with
        | {node=Const (ctor,_);_},args when List.mem ctor ctors -> ctor,args
        | _ ->
            let text = show value in
            unsupported "stuck value of %s: %s" name
              (if String.length text > 300 then String.sub text 0 300 else text) in
      let _,index,_,count = constructor c ctor in
      if List.length args <> nparams + count then unsupported "partial constructor %s" ctor;
      let params = List.take nparams targs and given = Array.of_list (List.drop nparams args) in
      let stored = fields c ctor us params count (fun i dom generic ->
        let l = layout c dom in
        given.(i),(dom,l,generic)) in
      let relevant = List.filter (fun (_,(_,l,_)) -> l <> Erased) stored in
      let slot (_,(_,l,generic)) = match l with
        | Scalar ty when not generic -> Some ty | _ -> None in
      (match ctors,relevant with
       | _ when Ir_index.mem t.machine.program.decls (ctor ^ "._override") ->
           (* A type with computed fields builds its values in Lean code. *)
           Ir_eval.call t.machine (ctor ^ "._override")
             (List.map (fun (x,(dom,_,_)) -> encode t c dom x) relevant)
       | _,[] -> of_int index
       | [_],[x,(dom,_,_)] -> encode t c dom x
       | _ ->
           let objects = List.filter (fun f -> slot f = None) relevant
           and scalars = List.filter (fun f -> slot f <> None) relevant in
           let offsets,size = scalar_offsets (List.filter_map slot scalars) in
           let fields = Array.of_list (List.map (fun (x,(dom,_,_)) -> encode t c dom x) objects) in
           let v = with_scalars index fields (Bytes.make size '\000') in
           (* Scalar offsets count the object fields before them. *)
           let base = 8 * Array.length fields in
           List.iter2 (fun ((x,(dom,_,_)) as f) off ->
             set_scalar v (base + off) (Option.get (slot f)) (encode t c dom x)) scalars offsets;
           v)
  | Pi _,[] ->
      (* A function becomes a closure that reduces in the kernel. Its
         arguments and result cross the same conversion. *)
      let rec arity ty n = match (whnf c ty).node with
        | Pi (_,b) -> arity b (n+1) | _ -> n in
      let run values =
        let rec apply f ty = function
          | [] -> encode t c ty f
          | v::rest ->
              let dom,body = pi c ty in
              let x = if erased c dom then fresh c.a dom else decode t c dom v in
              apply (mk c (App (f,x))) (inst c.a body x) rest in
        apply term ty values in
      closure (Host run) (arity ty 0) []
  | _ -> unsupported "type %s" (show ty)

and decode t c ty v =
  try structural t c ty v
  with Unsupported _ ->
    let x = fresh c.a ty in
    (match x.node with
     | Local (id,_) -> Hashtbl.replace t.handles id v
     | _ -> assert false);
    x

and structural t c ty v =
  let head,targs = spine (whnf c ty) in
  match head.node,targs with
  | Const ("Nat",_),[] when is_num v && Z.sign (to_z v) >= 0 -> nat c (to_z v)
  | Const ("Int",_),[] when Integer.accepts v ->
      let n = Integer.to_z v in
      if Z.sign n >= 0 then mk c (App (const c "Int.ofNat",nat c n))
      else mk c (App (const c "Int.negSucc",nat c (Z.pred (Z.neg n))))
  | Const ("String",_),[] when is_string v -> mk c (Term.Str (to_string v))
  | Const ("Array",us),[elt] when is_array v ->
      let a = to_varray v in
      let nil = mk c (App (mk c (Const ("List.nil",us)),elt)) in
      let cons x rest = apps c.a (mk c (Const ("List.cons",us))) [elt;x;rest] in
      let xs = Array.fold_right (fun x rest -> cons (structural t c elt x) rest)
          (Varray.to_array a) nil in
      apps c.a (mk c (Const ("Array.mk",us))) [elt;xs]
  | Const (name,us),_ when not (List.mem name ["Nat";"Int";"String";"Array"]) ->
      let _,nparams,_,ctors = match inductive c name with
        | Some i -> i | None -> unsupported "type %s" name in
      let params = List.take nparams targs in
      let x0 = fresh c.a ty in
      (* Layouts of the stored fields. A projection stands for a field
         that a later field type mentions before its value is known. *)
      let shape ctor =
        let _,_,_,count = constructor c ctor in
        List.map snd (fields c ctor us params count (fun i dom generic ->
          mk c (Proj (name,i,x0)),(match layout c dom with
            | Scalar _ when generic -> Boxed | l -> l))) in
      let relevant ctor = List.filter ((<>) Erased) (shape ctor) in
      let build ctor objects scalars =
        let _,_,_,count = constructor c ctor in
        let layouts = Array.of_list (shape ctor) in
        let types = List.filter_map (function Scalar ty -> Some ty | _ -> None)
            (Array.to_list layouts) in
        let offsets = ref (fst (scalar_offsets types)) and rest = ref objects in
        let stored = fields c ctor us params count (fun i dom _ ->
          match layouts.(i) with
          | Erased ->
              if is_sort c dom then unsupported "type field in %s" ctor else fresh c.a dom,()
          | Scalar ty ->
              let off = List.hd !offsets in
              offsets := List.tl !offsets;
              (match scalars with
               | Some o -> structural t c dom (scalar o (8 * nfields o + off) ty),()
               | None -> unsupported "missing scalar field of %s" ctor)
          | Boxed ->
              (match !rest with
               | x::more -> rest := more; structural t c dom x,()
               | [] -> unsupported "missing field of %s" ctor)) in
        if !rest <> [] then unsupported "extra fields for %s" ctor;
        apps c.a (mk c (Const (ctor,us))) (params @ List.map fst stored) in
      (match ctors,v with
       | [ctor],_ when List.length (relevant ctor) = 1 ->
           (match relevant ctor,v with
            | [Scalar _],_ when is_num v ->
                (* A wrapped machine word: rebuild through its one field. *)
                let _,_,_,count = constructor c ctor in
                let stored = fields c ctor us params count (fun i dom _ ->
                  match List.nth (shape ctor) i with
                  | Erased -> fresh c.a dom,()
                  | _ -> structural t c dom v,()) in
                apps c.a (mk c (Const (ctor,us))) (params @ List.map fst stored)
            | _ -> build ctor [v] None)
       | _,_ when is_num v && Z.fits_int (to_z v) && Z.sign (to_z v) >= 0
                  && to_int v < List.length ctors ->
           build (List.nth ctors (to_int v)) [] None
       | _,_ when is_ctor v && tag v < List.length ctors ->
           build (List.nth ctors (tag v)) (Array.to_list (Ir_value.fields v)) (Some v)
       | _ -> unsupported "value of %s" name)
  | _ -> unsupported "result of type %s" (show ty)

(* Keep the first few distinct reasons for the stuck diagnostic. *)
let remark t text =
  if String.length t.note < 600 && not (String.ends_with ~suffix:text t.note) then
    t.note <- t.note ^ text

(* The hook for Type_checker. None leaves the term to the kernel. *)
let call t c (d:Env.decl) us args =
  if Hashtbl.mem t.unavailable d.name then None else
  match Ir_eval.compiled_decl t.machine.program d.name with
  | Some ir when Iarray.length ir.params = List.length args ->
      (try
        let rec convert ty args acc = match args with
          | [] -> List.rev acc,ty
          | x::rest ->
              let dom,body = pi c ty in
              let v = if erased c dom then unit else encode t c dom x in
              convert (inst c.a body x) rest (v::acc) in
        let values,result = convert (apply_levels c d us d.ty) args [] in
        t.machine.fuel <- c.fuel;
        let v = Ir_eval.call t.machine d.name values in
        c.fuel <- t.machine.fuel;
        (* The kernel can still unfold a definition whose result has no
           kernel form. Only an opaque constant needs a handle. *)
        Some (match d.kind with
          | Opaque _ -> decode t c result v
          | _ -> structural t c result v)
      with
      | Unsupported why ->
          remark t (Printf.sprintf " (compiled %s unavailable: %s)" d.name why);
          None
      | Failure msg when msg <> "IR step budget exhausted"
                         && msg <> "kernel step budget exhausted" ->
          remark t (Printf.sprintf " (compiled %s failed: %s)" d.name msg);
          None)
  (* A partial application stays in the kernel until it is saturated. *)
  | Some _ -> None
  | None -> Hashtbl.replace t.unavailable d.name (); None
