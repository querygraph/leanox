(* The generated runner makes direct calls between selected bodies.
   Check the entire selection before installing any of them. For calls
   back into the interpreter only the calling convention is baked in,
   including erased arguments, closure arity and extern resolution. *)
(* Reach follows exported symbols as well as IR edges and requires the
   complete graph. A named selection can span independent executables. *)
type scope =
  | Body
  | Selected of string
  | Interface
  | Dynamic of { provider : string; target : string }

let mismatch name = failwith ("compiled IR mismatch for " ^ name)

let linked (program:Ir_eval.program) owner name =
  Hashtbl.mem program.modules owner || Ir_index.mem program.decls name

let binding (program:Ir_eval.program) (d:Ir.decl) =
  Option.bind d.symbol (Hashtbl.find_opt program.exported)

(* Named selections dispatch externs through Ir_eval.call. An export
   from a separate module can be absent in a smaller closure. Never
   accept a different binding or a dropped export in a linked module. *)
let interface program name =
  match Option.bind (Ir_eval.compiled_decl program name) (binding program) with
  | Some target ->
      (match Ir_eval.compiled_in program target with
       | Some provider -> Dynamic {provider;target}
       | None -> Interface)
  | None -> Interface

(* Compare exact bytes, independent of sharing. Both sides use the
   same OxCaml build. No serialized data is ever read as an ML value. *)
let encode (program:Ir_eval.program) scope name =
  match Ir_eval.compiled_decl program name with
  | None -> None
  | Some d ->
      let target,code = match scope with
        | Body | Selected _ -> binding program d,d.code
        | Interface -> binding program d,None
        | Dynamic {provider;target} ->
            (match binding program d with
             | Some actual when actual = target -> ()
             | None when not (linked program provider target) -> ()
             | _ -> mismatch name);
            None,None in
      Some (Marshal.to_string
        (d.params,d.result,d.symbol,target,Option.is_some d.code,code) [Marshal.No_sharing])

let capture ~selected program bodies =
  let required = Hashtbl.create 256 in
  List.iter (fun d ->
    List.iter (fun name -> Hashtbl.replace required name Interface) (Ir.callees d)) bodies;
  List.iter (fun (d:Ir.decl) ->
    let scope = if selected then Selected (Option.get (Ir_eval.compiled_in program d.id)) else Body in
    Hashtbl.replace required d.id scope) bodies;
  Hashtbl.to_seq required |> List.of_seq |> List.sort compare
  |> List.map (fun (name,scope) ->
    let scope = if selected && scope = Interface then interface program name else scope in
    name,scope,encode program scope name)

(* Omit a selection only when both its module and its name are absent.
   A specialization may also be supplied by a different linked module.
   For a partial selection, retain all edges from every present body,
   including calls to missing definitions. A stale caller cannot hide
   an edge because its entire body must match before registration. *)
let installer ~jobs (program:Ir_eval.program) requirements =
  let absent = function
    | name,Selected owner,_ ->
        not (linked program owner name)
    | _ -> false in
  let required =
    if not (Array.exists absent requirements) then fun _ -> true else
    let live = Hashtbl.create 256 in
    let mark name = Hashtbl.replace live name () in
    Array.iter (fun ((name,scope,_) as entry) ->
      match scope with
      | Interface | Dynamic _ -> ()
      | Body | Selected _ ->
          if not (absent entry) then begin
            mark name;
            Option.iter (fun d -> List.iter mark (Ir.callees d))
              (Ir_eval.compiled_decl program name)
          end) requirements;
    Hashtbl.mem live in
  (* Most of a runner's start-up: each entry decodes its declaration.
     Modules decode under their own locks, so the entries are checked
     on all the run's domains. *)
  let n = Array.length requirements in
  let same = Parallel.init ~jobs ~grain:64 n (fun i ->
    let name,scope,expected = requirements.(i) in
    not (required name) || encode program scope name = expected) in
  for i = 0 to n - 1 do
    if not (Iarray.get same i) then (let name,_,_ = requirements.(i) in mismatch name)
  done;
  fun name run -> if required name then Ir_eval.register program name run
