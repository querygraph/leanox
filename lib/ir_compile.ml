(* Bootstrap the shell from Lean's exported option processor and main.
   The compiler comes from the linked IR. Source imports come only from
   LEAN_PATH, which can be empty when building the very first module. *)
open Ir_value

let compile m source output =
  let call = Ir_eval.call m in
  let exported symbol args =
    match Hashtbl.find_opt m.program.exported symbol with
    | Some name -> call name args
    | None -> fail "compiler is missing export %s" symbol in
  Ir_env.io_status call (fun () ->
    let path = Ir_env.io_value "search path" (call "Lean.addSearchPathFromEnv" [unit;unit]) in
    ref_set (call "Lean.searchPathRef" []) path;
    ignore (call "Lean.enableInitializersExecution" [unit]);
    let opts = exported "lean_shell_options_mk" [unit] in
    (* ShellOptions.process returns EIO UInt32. Its error is an exit
       status, unlike shellMain's IO.Error. *)
    let arg = of_option (Some (of_string output)) in
    let result = exported "lean_shell_options_process" [opts;of_int (Char.code 'o');arg;unit] in
    match tag result with
    | 1 -> field result 0
    | 0 ->
        let args = to_list [of_string source] in
        Ir_env.io_value "shellMain" (exported "lean_shell_main" [args;field result 0;unit])
    | _ -> fail "invalid ShellOptions.process result")
