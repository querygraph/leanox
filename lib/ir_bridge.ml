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

type layout = Erased | Scalar | Boxed

let scalar_types =
  ["UInt8";"UInt16";"UInt32";"UInt64";"USize";"Char";"Bool";"Float";"Float32";
   "Int8";"Int16";"Int32";"Int64";"ISize"]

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
  | {node=Const (name,_);_},_ when List.mem name scalar_types -> Scalar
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
            | [] -> Scalar
            | [_,l] -> l
            | _ -> Boxed)
       | Some (_,_,_,ctors) ->
           if List.for_all (fun ctor -> let _,_,_,n = constructor c ctor in n = 0) ctors
           then Scalar else Boxed
       | None -> unsupported "type %s" name)
  | _ -> unsupported "type %s" (show ty)

let string_of_chars cs =
  let b = Buffer.create 16 in
  List.iter (fun v -> Ir_runtime.push_char b (small "character" v)) cs;
  Str (Buffer.contents b)

let rec encode (h:handles) c ty term =
  let head,targs = spine (whnf c ty) in
  let value = whnf c term in
  match value.node with
  | Local (id,_) when Hashtbl.mem h id -> Hashtbl.find h id
  | _ ->
  match head.node,targs with
  | Const ("Nat",_),[] ->
      (match value.node with Nat n -> Int n | _ -> unsupported "stuck natural number")
  | Const ("Int",_),[] ->
      (match spine value with
       | {node=Const ("Int.ofNat",_);_},[n] -> encode h c (const c "Nat") n
       | {node=Const ("Int.negSucc",_);_},[n] ->
           (match encode h c (const c "Nat") n with
            | Int n -> Int (Z.neg (Z.succ n)) | _ -> assert false)
       | _ -> unsupported "stuck integer")
  | Const ("String",_),[] ->
      (match spine value with
       | {node=Str s;_},[] -> Str s
       | {node=Const (("String.ofList"|"String.mk"),_);_},[cs] ->
           let list = mk c (App (mk c (Const ("List",[Level.Zero])),const c "Char")) in
           string_of_chars (list_of "string" (encode h c list cs))
       | _ -> unsupported "stuck string")
  | Const ("Array",us),[elt] ->
      (match spine value with
       | {node=Const ("Array.mk",_);_},[_;xs] ->
           let list = mk c (App (mk c (Const ("List",us)),elt)) in
           Array (Varray.of_array (Array.of_list (list_of "array" (encode h c list xs))))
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
      (match ctors,relevant with
       | _,[] -> of_int index
       | [_],[x,(dom,_,_)] -> encode h c dom x
       | _ ->
           if List.exists (fun (_,(_,l,generic)) -> l = Scalar && not generic) relevant then
             unsupported "packed scalar field in %s" ctor;
           obj index (Array.of_list (List.map (fun (x,(dom,_,_)) -> encode h c dom x) relevant)))
  | Pi _,[] ->
      (* A function becomes a closure that reduces in the kernel. Its
         arguments and result cross the same conversion. *)
      let rec arity ty n = match (whnf c ty).node with
        | Pi (_,b) -> arity b (n+1) | _ -> n in
      let run values =
        let rec apply f ty = function
          | [] -> encode h c ty f
          | v::rest ->
              let dom,body = pi c ty in
              let x = if erased c dom then proof c else decode h c dom v in
              apply (mk c (App (f,x))) (inst c.a body x) rest in
        apply term ty values in
      Closure {fn=Host run;arity=arity ty 0;args=[]}
  | _ -> unsupported "type %s" (show ty)

and proof c = match Env.Names.find_opt "lcProof" c.env.names with
  | Some _ -> const c "lcProof"
  | None -> unsupported "erased field in a result"

and decode h c ty v =
  try structural h c ty v
  with Unsupported _ ->
    let x = fresh c.a ty in
    (match x.node with
     | Local (id,_) -> Hashtbl.replace h id v
     | _ -> assert false);
    x

and structural h c ty v =
  let head,targs = spine (whnf c ty) in
  match head.node,targs,v with
  | Const ("Nat",_),[],Int n when Z.sign n >= 0 -> nat c n
  | Const ("Int",_),[],Int n ->
      if Z.sign n >= 0 then mk c (App (const c "Int.ofNat",nat c n))
      else mk c (App (const c "Int.negSucc",nat c (Z.pred (Z.neg n))))
  | Const ("String",_),[],Str s -> mk c (Str s)
  | Const ("Array",us),[elt],Array a ->
      let nil = mk c (App (mk c (Const ("List.nil",us)),elt)) in
      let cons x rest = apps c.a (mk c (Const ("List.cons",us))) [elt;x;rest] in
      let xs = Array.fold_right (fun x rest -> cons (structural h c elt x) rest)
          (Varray.to_array a) nil in
      apps c.a (mk c (Const ("Array.mk",us))) [elt;xs]
  | Const (name,us),_,_ when not (List.mem name ["Nat";"Int";"String";"Array"]) ->
      let _,nparams,_,ctors = match inductive c name with
        | Some i -> i | None -> unsupported "type %s" name in
      let params = List.take nparams targs in
      let build ctor values =
        let _,_,_,count = constructor c ctor in
        let rest = ref values in
        let stored = fields c ctor us params count (fun _ dom _ ->
          match layout c dom with
          | Erased ->
              if is_sort c dom then unsupported "type field in %s" ctor else proof c,()
          | _ ->
              (match !rest with
               | x::more -> rest := more; structural h c dom x,()
               | [] -> unsupported "missing field of %s" ctor)) in
        if !rest <> [] then unsupported "extra fields for %s" ctor;
        apps c.a (mk c (Const (ctor,us))) (params @ List.map fst stored) in
      let relevant ctor =
        let _,_,_,count = constructor c ctor in
        let x = fresh c.a ty in
        List.filter (fun (_,l) -> l <> Erased)
          (fields c ctor us params count (fun i dom _ ->
             (* Later field types may mention earlier fields. A projection
                stands for a field that is not known yet. *)
             mk c (Proj (name,i,x)),layout c dom)) in
      (match ctors,v with
       | [ctor],_ when List.length (relevant ctor) = 1 -> build ctor [v]
       | _,Int n when Z.fits_int n && Z.sign n >= 0 && Z.to_int n < List.length ctors ->
           build (List.nth ctors (Z.to_int n)) []
       | _,Obj o when o.tag < List.length ctors && Bytes.length o.scalars = 0 ->
           build (List.nth ctors o.tag) (Array.to_list o.fields)
       | _ -> unsupported "value of %s" name)
  | _ -> unsupported "result of type %s" (show ty)

type t = {
  machine : Ir_eval.machine;
  handles : handles;
  unavailable : (string,unit) Hashtbl.t;
  mutable note : string;
}

let create program = {machine=Ir_eval.machine ~fuel:0 program;
                      unavailable=Hashtbl.create 64;note="";
                      handles=Hashtbl.create 16}

(* Keep the first few distinct reasons for the stuck diagnostic. *)
let remark t text =
  if String.length t.note < 600 && not (String.ends_with ~suffix:text t.note) then
    t.note <- t.note ^ text

(* The hook for Type_checker. None leaves the term to the kernel. *)
let call t c (d:Env.decl) us args =
  if Hashtbl.mem t.unavailable d.name then None else
  match Hashtbl.find_opt t.machine.program.decls d.name with
  | Some ir when Iarray.length ir.params = List.length args ->
      (try
        let rec convert ty args acc = match args with
          | [] -> List.rev acc,ty
          | x::rest ->
              let dom,body = pi c ty in
              let v = if erased c dom then unit else encode t.handles c dom x in
              convert (inst c.a body x) rest (v::acc) in
        let values,result = convert (apply_levels c d us d.ty) args [] in
        t.machine.fuel <- c.fuel;
        let v = Ir_eval.call t.machine d.name values in
        c.fuel <- t.machine.fuel;
        (* The kernel can still unfold a definition whose result has no
           kernel form. Only an opaque constant needs a handle. *)
        Some (match d.kind with
          | Opaque _ -> decode t.handles c result v
          | _ -> structural t.handles c result v)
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
