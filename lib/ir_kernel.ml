(* The kernel bridge. Lean's front end adds each declaration through
   Environment.addDeclCore, whose C++ implementation is Lean's kernel;
   here LeanOx's kernel checks it (Kernel.check_decl).

   Lean's expressions are decoded into kernel terms by the decoder that
   reads .olean files (Decode), here over runtime values, so a constant
   read in place from an .olean region and one the elaborator just built
   decode alike. The constants a declaration refers to are looked up in
   Lean's kernel environment when the checker first asks for one, and
   decoded once per process, by object.

   Not yet: quotient and inductive declarations (the kernel generates
   their recursors), Kernel.check/whnf/isDefEq, and heartbeat limits.
   Unsafe and partial declarations are added unchecked, as leanox check
   skips them; safe declarations may not refer to them. *)
open Ir_value

module Values = struct
  type ctx = unit
  type ptr = value
  type obj = value
  (* Fresh addresses are 4 mod 8 and region addresses 0 mod 8. *)
  let key v = address v lsr 2
  let is_scalar = function Int _ -> true | _ -> false
  let small = function
    | Int n when Z.fits_int n -> Z.to_int n
    | v -> fail "expected a small number, found a %s" (kind v)
  let obj () v = if is_ctor v then v else fail "expected a constructor, found a %s" (kind v)
  let tag = tag_of
  let fields = function
    | Obj o -> Array.length o.fields
    | Packed p -> fst (Region.shape p)
    | _ -> 0
  let field = field_of
  let byte = u8_of
  let u32 v off =
    let b,start,len = scalars_of v in
    if off < 0 || off+4 > len then fail "scalar field out of range";
    Int32.to_int (Bytes.get_int32_le b (start+off)) land 0xffffffff
  let string () v = match view v with
    | Str s -> s
    | v -> fail "expected a string, found a %s" (kind v)
  let nat () o i = match field_of o i with
    | Int z -> z
    | v -> fail "expected a number, found a %s" (kind v)
  let describe = kind
end

module D = Decode.Make (Values)

(* The Name object behind each decoded name, for lookups in Lean's
   environment. *)
let names : (string,value) Hashtbl.t = Hashtbl.create 4096
let names_lock = Mutex.create ()
let remember n p = Mutex.protect names_lock (fun () -> Hashtbl.replace names n p)
let name_value n = Mutex.protect names_lock (fun () -> Hashtbl.find_opt names n)

(* Each domain decodes into its own arena; ids interleave, so terms
   decoded on different domains never share an id. *)
let stride = 1 lsl 16
let slots = Atomic.make 0
let decoder : D.decoder Domain.DLS.key =
  (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () ->
    let i = Atomic.fetch_and_add slots 1 in
    if i >= stride then fail "kernel bridge: more than %d domains" stride;
    let arena = {(Term.arena ~shared:true) with next = i+1; step = stride} in
    D.decoder ~label:"Lean value" {ctx=();table=Term.Ids.create 4096;on_name=remember} arena)
let here () = (Domain.DLS.get [@alert "-unsafe_multidomain"]) decoder

(* Imported and earlier constants, decoded once, by ConstantInfo object. *)
let constants : (int,Env.decl * D.safety) Hashtbl.t = Hashtbl.create 4096
let constants_lock = Mutex.create ()

let decode_constant ci =
  let k = Values.key ci in
  match Mutex.protect constants_lock (fun () -> Hashtbl.find_opt constants k) with
  | Some r -> r
  | None ->
      let h = D.header () ci in
      let r = (D.constant (here ()) h).decl,h.safety in
      Mutex.protect constants_lock (fun () -> Hashtbl.replace constants k r);
      r

(* Primitive dependencies must match Lean's Init: the kernel's built-in
   arithmetic and strings are keyed by these names. *)
let required_value = ref None and required_lock = Mutex.create ()
let required () = Mutex.protect required_lock (fun () ->
  match !required_value with
  | Some r -> r
  | None ->
      let reference = Primitive_source.load () in
      let r = Primitive.required_from ~load:(fun () -> reference) Primitive.roots reference in
      required_value := Some r; r)

exception Kernel_error of value

let other msg = obj 12 [|Str msg|]

(* Lean's kernel environment as a kernel Env: constants come from it
   when the checker asks, and a declaration of the given safety may not
   use less safe ones. *)
let env_of (ctx:context) kenv (safety:D.safety) =
  let found = Hashtbl.create 64 in
  let find name =
    match Hashtbl.find_opt found name with
    | Some r -> r
    | None ->
        let r = match name_value name with
          | None -> None
          | Some n ->
              match ctx.call "Lean.Kernel.Environment.find?" [kenv;n] with
              | Int _ -> None
              | some ->
                  let d,s = decode_constant (field_of some 0) in
                  (match safety,s with
                   | D.Safe,D.Unsafe | D.Partial,D.Unsafe ->
                       raise (Kernel_error (other ("invalid declaration, it uses unsafe declaration '" ^ name ^ "'")))
                   | D.Safe,D.Partial ->
                       raise (Kernel_error (other ("invalid declaration, safe declaration must not contain partial declaration '" ^ name ^ "'")))
                   | _ -> ());
                  Some d in
        Hashtbl.replace found name r; r in
  {(Env.of_list ~last_id:0 []) with fallback = Some find}

(* The ConstantInfo values a declaration adds, with what to check. *)
let constants_of decl =
  match tag_of decl with
  | (0|1|2|3) as t -> [obj t [|field_of decl 0|]]
  | 5 -> List.map (fun v -> obj 1 [|v|]) (list_of "mutual definitions" (field_of decl 0))
  | 4 -> raise (Kernel_error (other "LeanOx kernel bridge: quotient declarations are not supported yet"))
  | 6 -> raise (Kernel_error (other "LeanOx kernel bridge: inductive declarations are not supported yet"))
  | t -> fail "unknown declaration kind %d" t

let constant_name ci = field_of (field_of (field_of ci 0) 0) 0

(* Check the declaration against kenv and add its constants. *)
let add (ctx:context) kenv decl ~check =
  try
    let infos = constants_of decl in
    List.iter (fun ci ->
      match ctx.call "Lean.Kernel.Environment.find?" [kenv;constant_name ci] with
      | Int _ -> ()
      | _ -> raise (Kernel_error (obj 1 [|kenv;constant_name ci|]))) infos;
    if check then begin
      (* The kernel orders declarations by line: constants found in
         Lean's environment (line 0) come before the ones being added. *)
      let decoded = List.map (fun ci -> let h = D.header () ci in
                               {(D.constant (here ()) h).decl with line=1},h.safety) infos in
      match decoded with
      | (_,(D.Safe as safety))::_ ->
          let env = env_of ctx kenv safety in
          List.iter (fun (d,_) ->
            match Kernel.verdict ~required:(required ()) ~fuel:max_int env d with
            | None -> ()
            | Some (_,msg) -> raise (Kernel_error (other ("(kernel) " ^ msg)))) decoded
      | _ -> ()
    end;
    obj 1 [|List.fold_left (fun k ci ->
      ctx.call "_private.Lean.Environment.0.Lean.Kernel.Environment.add" [k;ci]) kenv infos|]
  with
  | Kernel_error e -> obj 0 [|e|]
  | Failure msg -> obj 0 [|other ("(kernel) " ^ msg)|]

let elab_add (ctx:context) env decl ~check =
  let kenv = ctx.call "Lean.Environment.toKernelEnv" [env] in
  match add ctx kenv decl ~check with
  | Obj {tag=1;fields=[|kenv|];_} ->
      obj 1 [|ctx.call "_private.Lean.Environment.0.Lean.Environment.updateBaseAfterKernelAdd" [env;kenv]|]
  | r -> r

let resolve name : (context -> value list -> value option) option =
  match name with
  | "_private.Lean.Environment.0.Lean.Environment.addDeclCheck" -> Some (fun ctx -> function
      | [env;_;_;decl;_] -> Some (elab_add ctx env decl ~check:true) | _ -> None)
  | "_private.Lean.Environment.0.Lean.Environment.addDeclWithoutChecking" -> Some (fun ctx -> function
      | [env;decl] -> Some (elab_add ctx env decl ~check:false) | _ -> None)
  | "Lean.Kernel.Environment.addDeclCore" -> Some (fun ctx -> function
      | [kenv;_;_;decl;_] -> Some (add ctx kenv decl ~check:true) | _ -> None)
  | "Lean.Kernel.Environment.addDeclWithoutChecking" -> Some (fun ctx -> function
      | [kenv;decl] -> Some (add ctx kenv decl ~check:false) | _ -> None)
  | _ -> None
