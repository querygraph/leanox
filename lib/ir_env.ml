(* Evaluating declarations of Lean's environment (Lean's evalConst),
   which the front end uses for #eval, macros, elaborators and other
   attributes whose functions are written in the file being elaborated.
   Lean's interpreter runs the IR the compiler stored in the environment;
   here that IR is decoded (Ir.Decls over runtime values) and added to
   the running program, with every declaration it calls that the program
   does not have. Compiled code in the program is used as it is, as
   Lean's interpreter uses native code. *)
open Ir_value

module Decls = Ir.Decls (Ir_objects)
module D = Decode.Make (Ir_objects)

let find_interp = "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.findInterpDecl"

let rec calls acc : Ir.body -> string list = function
  | Let (_,_,(Fap (f,_) | Pap (f,_)),k) -> calls (f :: acc) k
  | Let (_,_,_,k) | Set (_,_,_,k) | SetTag (_,_,k) | USet (_,_,_,k) | SSet (_,_,_,_,_,k)
  | Inc (_,_,k) | Dec (_,_,k) | Del (_,k) -> calls acc k
  | Join (_,_,v,k) -> calls (calls acc v) k
  | Case (_,_,_,alts) ->
      Iarray.fold_left (fun acc -> function Ir.Alt (_,k) | Default k -> calls acc k) acc alts
  | Ret _ | Jump _ | Unreachable -> acc

let callees (d:Ir.decl) = match d.code with Some b -> calls [] b | None -> []

exception Unknown of string

let versions = Atomic.make 0

(* Add [name]'s declaration from [env] to the program, with what it
   calls that the program was not compiled with, and return the name it
   runs under. Lean reuses names across environments (each #eval
   compiles its own _eval), and a name keeps its declaration once
   declared, since closures and evaluated constants refer to it by name:
   so a declaration that differs from the program's under its name, and
   whatever calls it, is declared under a fresh version of the name. *)
let define (ctx:context) env name_value =
  let names = Hashtbl.create 64 in
  let decoder = D.{ctx=();table=Term.Ids.create 64;on_name=Hashtbl.replace names} in
  let name = D.name decoder name_value in
  (* Compiled code stands for a declaration of the environment only if
     it was compiled from the module the environment has it from: the
     program may hold modules the environment does not import. *)
  let modules = lazy (ctx.call "Lean.Environment.allImportedModuleNames" [env]) in
  let compiled name value =
    match ctx.compiled_in name with
    | None -> false
    | Some m ->
        match to_option (ctx.call "Lean.Environment.getModuleIdxFor?" [env;value]) with
        | None -> false
        | Some i ->
            let i = if is_num i then to_int i else -1 in
            let a = to_varray (view (Lazy.force modules)) in
            i >= 0 && i < a.Varray.length && D.name decoder (Varray.get a i) = m in
  let fetched = Hashtbl.create 64 in
  let rec visit name value =
    if not (Hashtbl.mem fetched name) && not (compiled name value) then
      match to_option (ctx.call find_interp [env;value]) with
      | None -> ()
      | Some d ->
          let d = Decls.decl () (D.name decoder) d in
          Hashtbl.add fetched name d;
          List.iter (fun f -> Option.iter (visit f) (Hashtbl.find_opt names f)) (callees d) in
  visit name name_value;
  let renamed = Hashtbl.create 8 in
  let rename n = Option.value (Hashtbl.find_opt renamed n) ~default:n in
  let version n =
    Hashtbl.replace renamed n (Printf.sprintf "%s\000%d" n (Atomic.fetch_and_add versions 1)) in
  Hashtbl.iter (fun n d -> match ctx.decl n with
    | Some old when old <> d -> version n
    | _ -> ()) fetched;
  let rec spread () =
    let callers = Hashtbl.fold (fun n d acc ->
      if not (Hashtbl.mem renamed n) && List.exists (Hashtbl.mem renamed) (callees d)
      then n :: acc else acc) fetched [] in
    if callers <> [] then (List.iter version callers; spread ()) in
  spread ();
  Hashtbl.iter (fun _ d -> ctx.define (Ir.rename rename d)) fetched;
  let name = rename name in
  match ctx.decl name with
  | Some d -> name,d
  | None -> raise (Unknown name)

let eval_const (ctx:context) env name_value =
  match define ctx env name_value with
  | exception Unknown name -> obj 0 [|of_string ("unknown declaration '" ^ name ^ "'")|]
  | name,d ->
      let n = Iarray.length d.params in
      obj 1 [|if n = 0 then ctx.call name [] else closure (Named name) n []|]

(* Lean.runInit: run the initializer of an imported declaration whose
   module the program was not compiled with, and give the declaration
   its value, as the program does for its own modules. *)
let run_init (ctx:context) env decl init =
  match define ctx env init with
  | exception Unknown name -> raise (Ir_os.Lean_error (Ir_os.user_error ("unknown declaration '" ^ name ^ "'")))
  | name,d ->
      let action = if Iarray.length d.params = 0 then ctx.call name [] else closure (Named name) (Iarray.length d.params) [] in
      (* EStateM.Result: ok (tag 0) or error (tag 1). *)
      let r = ctx.apply action [unit] in
      match if is_ctor r then tag r else -1 with
      | 0 ->
          let names = Hashtbl.create 4 in
          let decoder = D.{ctx=();table=Term.Ids.create 8;on_name=Hashtbl.replace names} in
          ctx.set_initialized (D.name decoder decl) (field r 0)
      | 1 -> raise (Ir_os.Lean_error (field r 0))
      | _ -> fail "initializer %s returned a %s" name (kind r)

let resolve name : (context -> value list -> value option) option =
  match name with
  | "Lean.runInit" -> Some (fun ctx -> function
      | [env;_opts;decl;init] -> Some (Ir_os.result (fun () -> run_init ctx env decl init; unit))
      | _ -> None)
  | "_private.Lean.Environment.0.Lean.Environment.evalConstCore" -> Some (fun ctx -> function
      | [env;_opts;name] -> Some (eval_const ctx env name) | _ -> None)
  | _ -> None
