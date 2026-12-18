(* Syntax providers are selected before parsing declarations in parallel.
   Keep the grammar and discharger independent of the providing module. *)
type discharge = Trivial | Use
type form = Witnesses of discharge

let builtin = ["exists",Witnesses Trivial]

let providers = ["Mathlib.Tactic.Use",["use",Witnesses Use]]

let core keyword = List.assoc_opt keyword builtin

let extension_keyword keyword =
  List.exists (fun (_,forms) -> List.mem_assoc keyword forms) providers

let resolve ~imports_of imports =
  let seen = Hashtbl.create 32 in
  let missing = ref (List.length providers) in
  let rec search forms full (edge:Module_header.import) =
    if !missing=0 || edge.id="Init" || Hashtbl.mem seen (edge.id,full) then forms
    else begin
      Hashtbl.add seen (edge.id,full) ();
      match List.assoc_opt edge.id providers with
      | Some entries ->
          if Hashtbl.mem seen (edge.id,not full) then forms
          else (decr missing; List.rev_append entries forms)
      | None ->
          List.fold_left (fun forms child ->
            match Module_header.through ~full child with
            | Some full -> search forms full child
            | None -> forms) forms (imports_of edge.id)
    end in
  List.fold_left (fun forms (edge:Module_header.import) -> search forms edge.all edge)
    [] imports
  |> List.sort_uniq compare

let with_extensions extensions keyword =
  match List.assoc_opt keyword extensions with
  | Some _ as found -> found
  | None -> core keyword
