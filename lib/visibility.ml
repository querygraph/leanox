(* Lean.Environment.importModulesCore, mkModuleData.
   Full definitions are always retained in the flattened kernel input.
   Elaboration uses views whose public definitions can be signature-only. *)
open Env

let simp_proof (cmd:Parser.command) (d:decl) =
  cmd.simp_attr<>None && cmd.kind="theorem" && d.name=cmd.name ^ "._simp_1"

let expose ~fuel ~env (cmd:Parser.command) (d:decl) =
  if cmd.scope.owner=None then d else
  match d.kind with
  | Theorem _ when simp_proof cmd d -> d
  | Theorem _ -> {d with kind=Axiom}
  | _ when cmd.inductives<>[] -> d
  | Definition _ when cmd.kind="instance" ->
      (* Lean.Elab.MutualDef exposes data instances by default. *)
      if cmd.expose || not (Type_checker.is_prop (Type_checker.checker ~fuel env d) d.ty)
      then d else {d with kind=Axiom}
  | Definition _ when (cmd.kind="deriveRepr" || cmd.kind="deriveHashable") && d.name<>cmd.name ->
      (* Lean's generated formatter and hash function use no_expose. *)
      {d with kind=Axiom}
  | Definition _ when cmd.scope.expose ||
      (Parser.derived cmd.kind && (cmd.kind<>"deriveBEq" || d.name=cmd.name)) -> d
  | Definition _ | Opaque _ -> {d with kind=Axiom}
  | _ -> d

let exported ~fuel ~env (cmd:Parser.command) ds =
  if not cmd.scope.public then [] else
  let ds = if cmd.auxiliaries<>[] && Parser.helper_parent cmd <> cmd.name then
      List.filter (fun d -> d.name=cmd.name || simp_proof cmd d) ds
    else ds in
  List.map (fun d ->
    let visible = expose ~fuel ~env cmd d in
    if cmd.match_pattern && d.name=cmd.name && visible.kind=Axiom then
      failwith "match_pattern requires an exposed definition";
    visible) ds

(* Resolve upgrades before publishing any declarations. Two paths to
   the same dependency may request different levels of access. *)
let imports ~(base:Imports.t) ~sources ~publish ~exporting (root:Project.source) =
  let initial = ref false and private_imports = ref [] in
  let local i : Project.source = Iarray.get sources i in
  let seen = Hashtbl.create 16 and order = Dynarray.create () in
  let paths = Hashtbl.create 32 in
  let rec visit (dep:Project.dependency) all =
    let prev = Hashtbl.find_opt seen dep in
    match prev with
    | Some true -> ()
    | Some false when not all -> ()
    | _ ->
        Hashtbl.replace seen dep all;
        (match dep with
         | Local i ->
             let src = local i in
             if not src.modular then failwith ("cannot import non-module " ^ src.module_name);
             follow src all
         | Binary path -> binary (Names.find path base.by_path) all);
        if prev=None then Dynarray.add_last order dep
  and follow (src:Project.source) all =
    let deps = ref src.dependencies in
    List.iter (fun (spec:Module_header.import) ->
      let target = if spec.id="Init" then
          match base.initial with
          | Some {interface=Some _;id;_} -> Some (Project.Binary (Hashtbl.find paths id))
          | _ -> None
        else (let dep = List.hd !deps in deps := List.tl !deps; Some dep) in
      edge all spec target) src.header
  and binary b all =
    match b.Imports.interface with
    | None -> failwith "cannot import non-module binary from module"
    | Some (specs,_,_,_) ->
        List.iter2 (fun spec (child:Imports.block) ->
          edge all spec (Some (Binary (Hashtbl.find paths child.id)))) specs b.imports
  and edge full spec target =
    match Module_header.through ~full spec with
    | None -> ()
    | Some all ->
        if all then private_imports := ("_private." ^ spec.id ^ ".0.")::!private_imports;
        match target with Some dep -> visit dep all | None -> initial := true
  in
  Names.iter (fun path (b:Imports.block) -> Hashtbl.replace paths b.id path) base.by_path;
  follow root (not exporting);
  let env,initial_seen =
    if !initial then match base.initial with
      | Some b -> Imports.insert base (Imports.empty,Imports.Seen.empty) b
      | None -> Imports.empty,Imports.Seen.empty
    else Imports.empty,Imports.Seen.empty in
  let env = ref env in
  Dynarray.iter (fun dep ->
    let all = Hashtbl.find seen dep in
    match dep with
    | Local i -> env := publish !env i all
    | Binary path ->
        let b = Names.find path base.by_path in
        if not (Imports.Seen.mem b.id initial_seen) then begin
          let own,metadata,quote_only = match b.interface with
            | Some (_,own,metadata,ns) when not all -> own,Some metadata,ns
            | _ -> b.own,b.metadata,b.quote_only in
          env := Imports.publish (List.fold_left Imports.add !env own) {b with own;metadata;quote_only}
        end) order;
  !env,List.sort_uniq String.compare !private_imports
