(* The bundled C compiler and linker defaults belong to the Lean build.
   Keep the strings intact. Lean.Compiler.FFI splits them and expands ROOT. *)
open Ir_value

let resolve : string -> (context -> value list -> value option) option =
  let flag select = Some (fun _ -> function
    | [arg] -> Some (of_string (select arg))
    | _ -> None) in
  let constant text = flag (fun _ -> text) in
  match Ffi_flags.values with
  | None -> (fun _ -> None)
  | Some (cc,internal_cc,internal_ld,static,shared) ->
      function
      | "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getLeancExtraFlags" -> constant cc
      | "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getLeancInternalFlags" -> constant internal_cc
      | "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getBuiltinInternalLinkerFlags" -> constant internal_ld
      | "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getBuiltinLinkerFlags" ->
          flag (fun b -> if to_bool b then static else shared)
      | _ -> None
