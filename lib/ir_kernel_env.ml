(* The runtime environment seen by the LeanOx kernel. *)
open Ir_value

module Error = Ir_kernel_error
module D = Decode.Make (Ir_objects)

(* Only Lean values cross domains. A decoded declaration, every term it
   references and the reverse map to Lean names belong to one arena.
   This gives each domain a dense id space and no shared write path. *)
type cache = {
  generation : int;
  decoder : D.decoder;
  names : (string,value) Hashtbl.t;
  constants : (Env.decl * D.safety) Term.Ids.t;
}

(* The decoded constants belong to one module's environment. A runner
   that compiles many modules calls [forget] between them, and each
   domain starts its next module with an empty cache. *)
let generation = Atomic.make 0
let forget () = Atomic.incr generation

let fresh () =
  let names = Hashtbl.create 4096 in
  let source : D.names = {ctx=();table=Term.Ids.create 4096;on_name=Hashtbl.replace names} in
  let decoder = D.decoder ~label:"Lean value" source (Term.arena ~shared:true) in
  {generation=Atomic.get generation;decoder;names;constants=Term.Ids.create 1024}

let caches : cache Domain.DLS.key =
  (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) fresh

let cache () =
  let c = (Domain.DLS.get [@alert "-unsafe_multidomain"]) caches in
  if c.generation = Atomic.get generation then c
  else begin
    let c = fresh () in
    (Domain.DLS.set [@alert "-unsafe_multidomain"]) caches c;
    c
  end
let here () = (cache ()).decoder
let name_value n = Hashtbl.find_opt (cache ()).names n

let decode_with decoder ci =
  let h = D.header () ci in
  D.kernel_decl ~line:0 decoder h,h.safety

let decode_constant ci =
  let {decoder;constants;_} = cache () in
  let k = Ir_objects.key ci in
  match Term.Ids.find_opt constants k with
  | Some r -> r
  | None ->
      let r = decode_with decoder ci in
      Term.Ids.add constants k r;
      r

(* A name the kernel introduces itself (String.ofList for a string
   literal, Nat.succ for a numeral) may be in no expression decoded so
   far; it is built from its components. *)
let lean_name (ctx:context) name_value name =
  match name_value name with
  | Some n -> n
  (* Name.anonymous has no components. A single empty component
     would have been quoted by Env.name_part. *)
  | None when name = "" -> unit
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
    | None when Option.is_none block -> Error.unknown_constant kenv n
    | None -> None
    | Some ci ->
        let d,s = decode ci in
        (match safety,s with
         | (D.Safe | D.Partial),D.Unsafe ->
             Error.fail ("invalid declaration, it uses unsafe declaration '" ^ name ^ "'")
         | D.Safe,D.Partial ->
             Error.fail ("invalid declaration, safe declaration must not contain partial declaration '" ^ name ^ "'")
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
