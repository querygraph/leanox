open Leanox

let rec ty_name : Ir.ty -> string = function
  | Float -> "float" | Float32 -> "float32" | UInt8 -> "u8" | UInt16 -> "u16"
  | UInt32 -> "u32" | UInt64 -> "u64" | USize -> "usize" | Erased -> "◾"
  | Object -> "obj" | TObject -> "tobj" | Tagged -> "tagged" | Void -> "void"
  | Struct _ -> "struct" | Union _ -> "union"

(* Functions with code reached from root, and the runtime functions they
   call. An extern Lean implements itself under its symbol is followed
   into that definition. *)
let reach (p:Ir_eval.program) root =
  let code = Hashtbl.create 1024 and externs = Hashtbl.create 64 and order = ref [] in
  let rec visit name =
    if not (Hashtbl.mem code name || Hashtbl.mem externs name) then
      match Ir_eval.compiled_decl p name with
      | None -> failwith ("unknown function " ^ name)
      | Some (d:Ir.decl) ->
          match d.code with
          | Some _ ->
              Hashtbl.replace code name d;
              List.iter visit (Ir.callees d);
              order := d :: !order
          | None ->
              match Option.bind d.symbol (Hashtbl.find_opt p.exported) with
              | Some target when target <> name ->
                  Hashtbl.replace externs name (Some target); visit target
              | _ -> Hashtbl.replace externs name None in
  visit root;
  List.rev !order,externs

(* An OxCaml identifier for a Lean name. *)
let ident prefix name =
  let b = Buffer.create (String.length name + 8) in
  String.iter (fun c -> match c with
    | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> Buffer.add_char b c
    | '.' -> Buffer.add_string b "__"
    | c -> Printf.bprintf b "_%x_" (Char.code c)) name;
  prefix ^ Buffer.contents b

(* Strongly connected components of a graph, callees before callers. *)
let components (nodes : string list) (edges : string -> string list) =
  let index = Hashtbl.create 64 and low = Hashtbl.create 64 and on = Hashtbl.create 64 in
  let stack = ref [] and next = ref 0 and out = ref [] in
  let rec visit v =
    Hashtbl.replace index v !next; Hashtbl.replace low v !next; incr next;
    stack := v :: !stack; Hashtbl.replace on v ();
    List.iter (fun w ->
      if not (Hashtbl.mem index w) then begin
        visit w; Hashtbl.replace low v (min (Hashtbl.find low v) (Hashtbl.find low w))
      end else if Hashtbl.mem on w then
        Hashtbl.replace low v (min (Hashtbl.find low v) (Hashtbl.find index w))) (edges v);
    if Hashtbl.find low v = Hashtbl.find index v then begin
      let rec pop acc = match !stack with
        | w :: rest -> stack := rest; Hashtbl.remove on w;
            if w = v then w :: acc else pop (w :: acc)
        | [] -> acc in
      out := pop [] :: !out
    end in
  List.iter (fun v -> if not (Hashtbl.mem index v) then visit v) nodes;
  List.rev !out

(* Lay out the selected declarations in units: Lean modules, merged where
   exported functions make modules call each other (Lean.Environment
   calls Lean.Attributes through an export), so units are the strongly
   connected components of the module calls; within a unit, functions in
   strongly connected groups, so each recursive group is as small as the
   code allows. *)
type layout = {
  fns : Ir.decl list;
  externs : (string,string option) Hashtbl.t;
  decl : string -> Ir.decl;
  (* The function a call runs: an extern Lean implements is its
     implementation. *)
  target : string -> string;
  compiled : string -> bool;
  unit_of : string -> string;
  (* Each unit, callees first, with its groups. *)
  units : (string * Ir.decl list list) list;
}

type selection = Reach of string | Selected of string list

let select p = function
  | Reach root -> reach p root
  | Selected names ->
      (* A list made for another Lean names functions this one lacks:
         report all of them, so the list can be renewed in one pass. *)
      let body name = match Ir_eval.compiled_decl p name with
        | Some ({code=Some _;_} as d) -> Either.Left d
        | _ -> Either.Right name in
      (match List.partition_map body names with
       | fns,[] -> fns,Hashtbl.create 0
       | _,missing ->
           failwith (Printf.sprintf "no IR body for %d selected functions:\n  %s"
             (List.length missing) (String.concat "\n  " missing)))

let layout (p:Ir_eval.program) selection =
  let fns,externs = select p selection in
  let decl name = Option.get (Ir_eval.compiled_decl p name) in
  let target name = match Hashtbl.find_opt externs name with
    | Some (Some t) -> t | _ -> name in
  let compiled = Hashtbl.create 1024 in
  List.iter (fun (d:Ir.decl) -> Hashtbl.replace compiled d.id d) fns;
  let module_of name = Option.value ~default:"Unknown" (Ir_eval.compiled_in p name) in
  let module_calls = Hashtbl.create 256 in
  List.iter (fun (d:Ir.decl) ->
    let m = module_of d.id in
    let out = Option.value ~default:[] (Hashtbl.find_opt module_calls m) in
    let callees = List.filter_map (fun f -> let f = target f in
      if Hashtbl.mem compiled f && module_of f <> m then Some (module_of f) else None)
      (Ir.callees d) in
    Hashtbl.replace module_calls m (List.sort_uniq compare (callees @ out))) fns;
  let unit_name = Hashtbl.create 256 in
  let module_groups = components (List.sort_uniq compare (List.map (fun (d:Ir.decl) -> module_of d.id) fns))
      (fun m -> Option.value ~default:[] (Hashtbl.find_opt module_calls m)) in
  List.iter (fun group ->
    let u = ident "M_" (List.hd (List.sort compare group)) in
    List.iter (fun m -> Hashtbl.replace unit_name m u) group) module_groups;
  let unit_of name = Hashtbl.find unit_name (module_of name) in
  let by_unit = Hashtbl.create 64 in
  List.iter (fun (d:Ir.decl) ->
    let u = unit_of d.id in
    Hashtbl.replace by_unit u (d :: Option.value ~default:[] (Hashtbl.find_opt by_unit u))) fns;
  let units = List.filter_map (fun group ->
    let u = Hashtbl.find unit_name (List.hd group) in
    if List.exists (fun m -> Hashtbl.find unit_name m <> u) group then None else
    match Hashtbl.find_opt by_unit u with
    | None -> None
    | Some ds ->
        Hashtbl.remove by_unit u;
        let ds = List.rev ds in
        let local = Hashtbl.create 64 in
        List.iter (fun (d:Ir.decl) -> Hashtbl.replace local d.id d) ds;
        let edges name =
          List.filter_map (fun f -> let f = target f in if Hashtbl.mem local f then Some f else None)
            (Ir.callees (Hashtbl.find local name)) in
        let groups = components (List.map (fun (d:Ir.decl) -> d.id) ds) edges in
        Some (u,List.map (List.map (Hashtbl.find local)) groups)) module_groups in
  {fns;externs;decl;target;compiled=Hashtbl.mem compiled;unit_of;units}

let write dir file text =
  (try Sys.mkdir dir 0o755 with Sys_error _ -> ());
  Out_channel.with_open_text (Filename.concat dir file) (fun oc -> output_string oc text)
