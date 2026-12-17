open Env
open Type_checker

let resolve c scope exists ~project v ty part =
  (* Direct fields and namespace methods precede parent fields.
     Only traverse projections from the imported StructureInfo.
     A shared ancestor in a diamond need only be tried once. *)
  let seen = ref Names.empty in
  let rec path owner =
    if Names.mem owner !seen then None else begin
      seen := Names.add owner () !seen;
      let name = owner ^ "." ^ part in
      (* Dot notation considers explicitly opened namespaces. The
         lexical namespace alone does not extend a foreign type. *)
      match Scope.resolve ~env:c.env {scope with prefixes=[""]} exists name with
      | Some id -> Some ([],owner,id)
      | None -> match Env.record_info c.env owner with
        | None -> None
        | Some r -> List.find_map (fun p ->
            Option.map (fun (ps,n,f) -> ((owner,p.projection)::ps,n,f))
              (path p.structure_name)) r.parents
    end in
  let parents,owner,name = match Application.expose_head c path ty with
    | Some (p,_) -> p
    | None ->
        let d,_,_ = Inductive.ind_head c ty in
        match path d.name with
        | Some p -> p | None -> [],d.name,d.name ^ "." ^ part in
  let receiver = List.fold_left (fun v (id,proj) -> project (id,v) proj) v parents in
  (owner,receiver),name
