(* The runtime environment seen by the LeanOx kernel. *)
open Ir_value

module D = Decode.Make (Ir_objects)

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

let decode_with decoder ci =
  let h = D.header () ci in
  (D.constant decoder h).decl,h.safety

let decode_constant ci =
  let k = Ir_objects.key ci in
  match Mutex.protect constants_lock (fun () -> Hashtbl.find_opt constants k) with
  | Some r -> r
  | None ->
      let r = decode_with (here ()) ci in
      Mutex.protect constants_lock (fun () -> Hashtbl.replace constants k r);
      r

exception Kernel_error of value

let other msg = obj 12 [|of_string msg|]

(* A name the kernel introduces itself (String.ofList for a string
   literal, Nat.succ for a numeral) may be in no expression decoded so
   far; it is built from its components. *)
let lean_name (ctx:context) name_value name =
  match name_value name with
  | Some n -> n
  | None ->
      List.fold_left (fun n s -> ctx.call "Lean.Name.mkStr" [n;of_string s])
        unit (String.split_on_char '.' name)

(* Declaration checks and queries see the same kernel environment. Queries
   supply a decoder that also keeps the syntax of imported binders. *)
let env_of ?(decode=decode_constant) ?(names=name_value) ?block (ctx:context) kenv (safety:D.safety) =
  let found = Hashtbl.create 64 in
  let read name =
    let n = lean_name ctx names name in
    match to_option (ctx.call "Lean.Kernel.Environment.find?" [kenv;n]) with
    (* Inductive checking also probes for optional related declarations.
       A query or a simple declaration only looks up required constants. *)
    | None when Option.is_none block -> raise (Kernel_error (obj 0 [|kenv;n|]))
    | None -> None
    | Some ci ->
        let d,s = decode ci in
        (match safety,s with
         | (D.Safe | D.Partial),D.Unsafe ->
             raise (Kernel_error (other ("invalid declaration, it uses unsafe declaration '" ^ name ^ "'")))
         | D.Safe,D.Partial ->
             raise (Kernel_error (other ("invalid declaration, safe declaration must not contain partial declaration '" ^ name ^ "'")))
         | _ -> ());
        Some d in
  let find name =
    match Hashtbl.find_opt found name with
    | Some r -> r
    | None ->
        let r = read name in
        Hashtbl.add found name r; r in
  let block = Option.value ~default:[] block in
  {(Env.of_list ~last_id:0 block) with fallback = Some find}

let except f =
  try obj 1 [|f ()|] with
  | Kernel_error e -> obj 0 [|e|]
  | Failure msg | Invalid_argument msg -> obj 0 [|other msg|]
  | Stack_overflow -> obj 0 [|of_int 15|]
