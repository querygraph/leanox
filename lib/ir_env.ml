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
  let rec visit id value =
    if not (Hashtbl.mem fetched id) && not (compiled id value) then
      match to_option (ctx.call find_interp [env;value]) with
      (* A previous environment may have installed an unrelated root. *)
      | None when id = name -> raise (Unknown name)
      | None -> ()
      | Some d ->
          let d = Decls.decl () (D.name decoder) d in
          Hashtbl.add fetched id d;
          List.iter (fun f -> Option.iter (visit f) (Hashtbl.find_opt names f)) (Ir.callees d) in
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
      if not (Hashtbl.mem renamed n) && List.exists (Hashtbl.mem renamed) (Ir.callees d)
      then n :: acc else acc) fetched [] in
    if callers <> [] then (List.iter version callers; spread ()) in
  spread ();
  Hashtbl.iter (fun _ d -> ctx.define (Ir.rename rename d)) fetched;
  let name = rename name in
  match ctx.decl name with
  | Some d -> name,d
  | None -> raise (Unknown name)

let eval_const (ctx:context) env name_value =
  let ok v = obj 1 [|v|] and error msg = obj 0 [|of_string msg|] in
  match define ctx env name_value with
  | exception Unknown name -> error ("unknown declaration '" ^ name ^ "'")
  | name,d ->
      let n = Iarray.length d.params in
      if n > 0 then ok (closure (Named (Ir_symbol.intern name)) n []) else
      (* An initializer runs on import. In its defining module evalConst
         must return Except.error without executing the placeholder or
         re-running the initializer. Imported values take precedence. *)
      match ctx.initialized name with
      | Some v -> ok v
      | None ->
          if Option.is_some (to_option (ctx.call "Lean.getRegularInitFnNameFor?" [env;name_value])) then
            error ("cannot evaluate `[init]` declaration '" ^ name ^ "' in the same module")
          else ok (box d.result (ctx.call name []))

(* Decode EStateM.Result at the boundary of an interpreted IO action. *)
let io_value action r =
  match if is_ctor r then tag r else -1 with
  | 0 -> field r 0
  | 1 -> raise (Ir_os.Lean_error (field r 0))
  | _ -> fail "%s returned a %s" action (kind r)

(* Lean.runInit: run the initializer of an imported declaration whose
   module the program was not compiled with, and give the declaration
   its value, as the program does for its own modules. *)
let run_init (ctx:context) env decl init =
  match define ctx env init with
  | exception Unknown name -> raise (Ir_os.Lean_error (Ir_os.user_error ("unknown declaration '" ^ name ^ "'")))
  | name,d ->
      let action = if Iarray.length d.params = 0 then ctx.call name [] else closure (Named (Ir_symbol.intern name)) (Iarray.length d.params) [] in
      let v = io_value ("initializer " ^ name) (ctx.apply action [unit]) in
      let decoder = D.{ctx=();table=Term.Ids.create 8;on_name=(fun _ _ -> ())} in
      ctx.set_initialized (D.name decoder decl) v

let io_status call run =
  try run () with
  | Ir_os.Lean_error error ->
      let msg = call "IO.Error.toString" [error] in
      Printf.eprintf "uncaught exception: %s\n%!" (to_string msg);
      of_int 1

(* Lean.Compiler.LCNF checks main's type before emitting IR. The world
   token is always last. Unit and PUnit both have the representation
   of exit code zero, so all three result types share the same path. *)
let execute_main call name (d:Ir.decl) args =
  let actual = match Iarray.length d.params with
    | 1 -> [unit]
    | 2 -> [args;unit]
    | _ -> fail "invalid IR arity for main" in
  io_status call (fun () -> io_value "main" (call name actual))

let run_main (ctx:context) env args =
  let main = ctx.call "Lean.Name.mkSimple" [of_string "main"] in
  match define ctx env main with
  | exception Unknown _ -> fail "(interpreter) unknown declaration 'main'"
  | name,d -> execute_main ctx.call name d args

(* Lean 4.37's LookupCache (const_cache.cpp): the answers of
   findEntryCore t n, memoized for one ImportedConsts t, which never
   changes. Lock-free, as Lean's: each shard is an immutable map from a
   name's stored hash to the names with that hash and their answers,
   read with one atomic load and replaced by compare-and-set. A miss
   walks the tree outside any lock; two domains that miss together
   compute the same answer, and the second store keeps the first. *)
module By_hash = Map.Make (Int)
type lookup_cache = (value * value) list By_hash.t Atomic.t array
type foreign += Lookup_cache of lookup_cache

let new_cache () : lookup_cache = Array.init 64 (fun _ -> Atomic.make By_hash.empty)

(* An ImportedConsts without a cache of its own uses one kept for it in
   a process-wide table by identity, for as long as the ImportedConsts
   lives: a runner that compiles many modules must not keep every
   module's imports. *)
module By_tree = Ephemeron.K1.Make (struct
  type t = value
  let equal a b = address a = address b
  let hash t = Hashtbl.hash (address t)
end)
let by_tree : lookup_cache By_tree.t = By_tree.create 16
let by_tree_lock = Mutex.create ()

let cache_of cache t = match classify (if is_ctor cache && tag cache = 1 then field_of cache 0 else unit) with
  | Opaque (Lookup_cache c) -> c
  | _ ->
      Mutex.protect by_tree_lock (fun () -> match By_tree.find_opt by_tree t with
        | Some c -> c
        | None -> let c = new_cache () in By_tree.add by_tree t c; c)

let cached (ctx:context) core cache t n =
  let c = cache_of cache t and h = Ir_expr_compare.name_hash n in
  let shard = c.(h land (Array.length c - 1)) in
  let find map = Option.bind (By_hash.find_opt h map) (fun bucket ->
    List.find_map (fun (k,r) -> if Ir_expr_compare.name_eq k n then Some r else None) bucket) in
  match find (Atomic.get shard) with
  | Some r -> r
  | None ->
      let r = ctx.call core [t;n] in
      let rec store () =
        let map = Atomic.get shard in
        match find map with
        | Some kept -> kept
        | None ->
            let bucket = Option.value ~default:[] (By_hash.find_opt h map) in
            if Atomic.compare_and_set shard map (By_hash.add h ((n,r) :: bucket) map) then r
            else store () in
      store ()

(* findEntryCore t n : Option (α × Nat), the module index second. *)
let entry core = Some (fun (ctx:context) -> function
  | [cache;t;n] -> Some (cached ctx core cache t n)
  | _ -> None)

(* The module index plus one, or zero when absent. *)
let module_index core = Some (fun (ctx:context) -> function
  | [cache;t;n] ->
      let r = cached ctx core cache t n in
      Some (if is_ctor r then of_z (Z.succ (to_z (field (field r 0) 1))) else of_int 0)
  | _ -> None)

let resolve name : (context -> value list -> value option) option =
  match name with
  | "_private.Lean.Shell.0.Lean.runMain" -> Some (fun ctx -> function
      | [env;_opts;args] -> Some (run_main ctx env args) | _ -> None)
  (* Lean 4.37 ImportedConsts: the cached lookups answer misses with
     these exported Lean walks of the merged prefix trees. BaseIO
     results are the values themselves. *)
  | "Lean.LookupCache.new" -> Some (fun _ -> function
      | [] -> Some (of_foreign (Lookup_cache (new_cache ()))) | _ -> None)
  | "_private.Lean.ConstMap.0.Lean.ImportedConsts.findConstEntryCachedImpl" ->
      entry "_private.Lean.ConstMap.0.Lean.ImportedConsts.findEntryCore"
  | "_private.Lean.ConstTrie.0.Lean.ImportedConsts.findExtraEntryCachedImpl" ->
      entry "_private.Lean.ConstTrie.0.Lean.ImportedConsts.findExtraEntryCore"
  | "_private.Lean.ConstMap.0.Lean.ImportedConsts.findConstModIdxCachedImpl" ->
      module_index "_private.Lean.ConstMap.0.Lean.ImportedConsts.findEntryCore"
  | "_private.Lean.ConstTrie.0.Lean.ImportedConsts.findExtraModIdxCachedImpl" ->
      module_index "_private.Lean.ConstTrie.0.Lean.ImportedConsts.findExtraEntryCore"
  (* LeanOx runs no native module code, so there is nothing to mark. *)
  | "_private.Lean.Compiler.InitAttr.0.Lean.markNonNativeModule" -> Some (fun _ -> function
      | [_] -> Some unit | _ -> None)
  | "Lean.runInit" -> Some (fun ctx -> function
      | [env;_opts;decl;init] -> Some (Ir_os.result (fun () -> run_init ctx env decl init; unit))
      | _ -> None)
  | "_private.Lean.Environment.0.Lean.Environment.evalConstCore" -> Some (fun ctx -> function
      | [env;_opts;name] -> Some (eval_const ctx env name) | _ -> None)
  | _ -> None
