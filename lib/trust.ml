(* Check one library and take the others on trust.

   A library is a search directory, and a file belongs to the outermost
   one it is under. The library of the checked module is checked whole,
   and so is a file under no search directory: what cannot be placed is
   never trusted. The rest is only read, and [report] names all of it. *)
module S = Store

type library = {
  dir : string;
  mutable modules : int;
  mutable declarations : int;
  mutable roots : string list;      (* the first components of its modules' names *)
}

type t = {
  trusted : int -> bool;            (* by constant *)
  libraries : library list;         (* those trusted, by directory *)
}

let under dir file = String.starts_with ~prefix:(if dir = "/" then dir else dir ^ "/") file

let plan ~dirs root (store : S.t) =
  (* Files are canonical, so the directories must be. *)
  let dirs = List.filter_map (fun d -> try Some (Unix.realpath d) with Unix.Unix_error _ -> None) dirs
    |> List.sort (fun a b -> compare (String.length a) (String.length b)) in
  let library file = List.find_opt (fun dir -> under dir file) dirs in
  let own = library root in
  let found = Hashtbl.create 16 in
  let place file = match library file with
    | None -> None
    | dir when dir = own -> None
    | Some dir ->
        let l = match Hashtbl.find_opt found dir with
          | Some l -> l
          | None ->
              let l = { dir; modules = 0; declarations = 0; roots = [] } in
              Hashtbl.add found dir l; l in
        let skip = if dir = "/" then 1 else String.length dir + 1 in
        let name = String.sub file skip (String.length file - skip) in
        let first = Filename.remove_extension (List.hd (String.split_on_char '/' name)) in
        l.modules <- l.modules + 1;
        if not (List.mem first l.roots) then l.roots <- first :: l.roots;
        Some l in
  let by_file = Array.map place store.files in
  let home c = by_file.(store.home.(c)) in
  Array.iter (fun c -> Option.iter (fun l -> l.declarations <- l.declarations + 1) (home c)) store.order;
  { trusted = (fun c -> home c <> None);
    libraries = Hashtbl.fold (fun _ l acc -> l :: acc) found []
                |> List.sort (fun a b -> compare a.dir b.dir) }

let trusted t = t.trusted

let declarations t = List.fold_left (fun n l -> n + l.declarations) 0 t.libraries

let report t =
  match t.libraries with
  | [] -> prerr_endline "trusted: nothing, every module is in the library checked"
  | libraries ->
      Printf.eprintf "TRUSTED, NOT CHECKED: %d declarations of %d modules\n" (declarations t)
        (List.fold_left (fun n l -> n + l.modules) 0 libraries);
      List.iter (fun l ->
        Printf.eprintf "  %s: %s (%d modules, %d declarations)\n" l.dir
          (String.concat ", " (List.sort compare l.roots)) l.modules l.declarations) libraries
