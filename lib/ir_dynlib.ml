(* A symbol keeps its defining library live. Neither native address is
   a Lean scalar, even when the caller uses unsafe Lean code. *)
open Ir_value

type library
type address
external load : string -> library = "leanox_dlopen"
external close : library -> unit = "leanox_dlclose"
external lookup : library -> string -> address option = "leanox_dlsym"

type foreign += Library of library | Symbol of library * address

let open_library path =
  match load path with
  | handle ->
      Gc.finalise close handle;
      of_foreign (Library handle)
  | exception Failure message ->
      raise (Ir_os.Lean_error (Ir_os.user_error ("error loading library, " ^ message)))

let symbol v name = match to_foreign v with
  | Library handle ->
      (match lookup handle name with
       | Some address -> Ir_os.some (of_foreign (Symbol (handle,address)))
       | None -> unit)
  | _ -> fail "Dynlib.get?: expected a library"

let resolve name : (context -> value list -> value option) option =
  match name with
  | "Lean.Dynlib.load" -> Some (fun _ -> function
      | [path] -> Some (Ir_os.result (fun () -> open_library (to_string path)))
      | _ -> None)
  | "Lean.Dynlib.get?" -> Some (fun _ -> function
      | [lib;name] -> Some (symbol lib (to_string name))
      | _ -> None)
  | _ -> None
