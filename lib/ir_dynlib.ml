(* A symbol keeps its defining library live. Neither native address is
   a Lean scalar, even when the caller uses unsafe Lean code. *)
open Ir_value

type handle
type address
external load : string -> handle = "leanox_dlopen"
external close : handle -> unit = "leanox_dlclose"
external lookup : handle -> string -> address option = "leanox_dlsym"

type library = { handle : handle; path : string }
type foreign += Library of library | Symbol of library * string * address

(* A trusted build pairs a native initializer with its compiled IR.
   Never infer the module from a suffix of the symbol or library name. *)
module Key = Map.Make (struct
  type t = string * string
  let compare = compare
end)
type plugins = string Key.t
let empty = Key.empty

let plugins ~linked entries =
  List.fold_left (fun bindings (path,symbol,name) ->
    if not (linked name) then fail "missing IR or object file for plugin module %s" name;
    let path = try Unix.realpath path with Unix.Unix_error (e,_,_) ->
      fail "IR plugin %s: %s" path (Unix.error_message e) in
    let key = path,symbol in
    if Key.mem key bindings then fail "duplicate IR plugin binding for %s in %s" symbol path;
    Key.add key name bindings) empty entries

let open_library path =
  match load path with
  | handle ->
      Gc.finalise close handle;
      let path = try Unix.realpath path with Unix.Unix_error _ -> path in
      of_foreign (Library {handle;path})
  | exception Failure message ->
      raise (Ir_os.Lean_error (Ir_os.user_error ("error loading library, " ^ message)))

let symbol v name = match to_foreign v with
  | Library lib ->
      (match lookup lib.handle name with
       | Some address -> Ir_os.some (of_foreign (Symbol (lib,name,address)))
       | None -> unit)
  | _ -> fail "Dynlib.get?: expected a library"

let initialize plugins ctx owner sym =
  match to_foreign owner,to_foreign sym with
  | Library lib,Symbol (source,name,_) when lib == source ->
      (match Key.find_opt (lib.path,name) plugins with
       | Some m when ctx.initialize (`Plugin m) -> unit
       | _ -> fail "no IR plugin binding for %s in %s" name lib.path)
  | _ -> fail "Dynlib.Symbol.runAsInit: symbol does not belong to this library"

let resolve plugins name : (context -> value list -> value option) option =
  match name with
  | "Lean.Dynlib.load" -> Some (fun _ -> function
      | [path] -> Some (Ir_os.result (fun () -> open_library (to_string path)))
      | _ -> None)
  | "Lean.Dynlib.get?" -> Some (fun _ -> function
      | [lib;name] -> Some (symbol lib (to_string name))
      | _ -> None)
  | "Lean.Dynlib.Symbol.runAsInit" when not (Key.is_empty plugins) ->
      Some (fun ctx -> function
        | [owner;sym] -> Some (Ir_os.result (fun () -> initialize plugins ctx owner sym))
        | _ -> None)
  | _ -> None
