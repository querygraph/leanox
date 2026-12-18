open Leanox
open Ir_aot_layout

(* Compile over the interpreter's values (Ir_value): every value
   is a [value], and compiled functions are registered with Ir_eval, which
   runs them in place of their IR. What compiled code does not define
   (runtime functions, constants, closures) it reaches through the
   machine, so module initialization, constants computed once and
   evalConst work unchanged. *)
let emit (p:Ir_eval.program) selection dir =
  let l = layout p selection in
  let current = ref "" in
  let direct name =
    let name = l.target name in
    l.compiled name && Iarray.length (l.decl name).params > 0 in
  let fname name =
    let name = l.target name in
    let u = l.unit_of name in
    (if u = !current then "" else u ^ ".") ^ ident "f_" name in
  let constants = Hashtbl.create 64 and order = ref [] in
  let constant text =
    match Hashtbl.find_opt constants text with
    | Some k -> k
    | None ->
        let k = Printf.sprintf "k_%d" (Hashtbl.length constants) in
        Hashtbl.replace constants text k; order := (k,text) :: !order; k in
  let var x = Printf.sprintf "x_%d" x in
  let arg = function Ir.Var x -> var x | Irrelevant -> "unit" in
  let args sep ys = String.concat sep (List.map arg (Iarray.to_list ys)) in
  let list ys = "[" ^ args "; " ys ^ "]" in
  let call f ys =
    if direct f then Printf.sprintf "%s m %s" (fname f) (args " " ys)
    else
      (* Use exactly the interpreter's extern selection and erased arguments.
         Resolve the operation once per generated unit, outside the loop. *)
      let fn : Ir_code.fn = {name=f;decl=Ir_eval.compiled_decl p f;state=Pending} in
      let primitive kind args =
        let op = constant (Printf.sprintf
          "(match Ir_runtime.primitive %S with Some (Ir_primitive.%s op) -> op | _ -> fail %S)"
          f kind ("missing primitive " ^ f)) in
        match Ir_value.Fast.of_primitive f, args with
        | Some (Binary (path,_)), [x;y] ->
            let slow = constant (Printf.sprintf "(fun a b -> %s (leaf a) (leaf b))" op) in
            Printf.sprintf "(Fast.%s %s %s %s)" path slow (arg x) (arg y)
        | Some (Unary (path,_)), [x] ->
            let slow = constant (Printf.sprintf "(fun a -> %s (leaf a))" op) in
            Printf.sprintf "(Fast.%s %s %s)" path slow (arg x)
        | _ -> String.concat " " (op :: List.map (fun a -> "(leaf " ^ arg a ^ ")") args) in
      match Ir_code.direct_call ~compiled:l.compiled fn (Iarray.to_array ys) with
      | Unary (_,x) -> primitive "Unary" [x]
      | Binary (_,x,y) -> primitive "Binary" [x;y]
      | Ternary (_,x,y,z) -> primitive "Ternary" [x;y;z]
      | _ -> Printf.sprintf "Ir_eval.call_site m %s %s"
               (constant (Printf.sprintf "Ir_eval.site %S" f)) (list ys) in
  let scalar_ty : Ir.ty -> string = function
    | UInt8 -> "Ir.UInt8" | UInt16 -> "Ir.UInt16" | UInt32 -> "Ir.UInt32" | UInt64 -> "Ir.UInt64"
    | USize -> "Ir.USize" | Float -> "Ir.Float" | Float32 -> "Ir.Float32"
    | t -> failwith ("ir_aot: scalar of type " ^ ty_name t) in
  (* A fresh constructor is a heartbeat (Ir_heartbeat); a reuse is not. *)
  let ctor ~fresh (c:Ir.ctor) ys =
    if c.size = 0 && c.usize = 0 && c.ssize = 0 then constant (Printf.sprintf "of_int %d" c.cidx)
    else Printf.sprintf "(%smap_ctor %d [|%s|] ~words:%d Fun.id)"
        (if fresh then "Ir_eval.alloc m; " else "") c.cidx (args "; " ys) (Ir.scalar_words c) in
  let expr (t:Ir.ty) = function
    | Ir.Ctor (c,ys) -> ctor ~fresh:true c ys
    | Reuse (_,c,_,ys) -> ctor ~fresh:false c ys
    | Reset _ -> "unit"
    | Proj (i,x) -> Printf.sprintf "(field %s %d)" (var x) i
    | UProj (i,x) -> Printf.sprintf "(scalar %s %d Ir.USize)" (var x) (Ir.scalar_byte_offset i 0)
    | SProj (n,off,x) -> Printf.sprintf "(scalar %s %d %s)" (var x) (Ir.scalar_byte_offset n off) (scalar_ty t)
    | Fap (f,ys) -> call f ys
    | Pap (f,ys) ->
        Printf.sprintf "(Ir_eval.alloc m; closure_of_iarray (Named %S) %d [:%s:])" f
          (Iarray.length (l.decl (l.target f)).params) (args "; " ys)
    | Ap (x,ys) -> Printf.sprintf "(Ir_eval.apply m %s %s)" (var x) (list ys)
    | Box (ty,x) when Ir_value.needs_box ty ->
        Printf.sprintf "(box %s %s)" (scalar_ty ty) (var x)
    | Unbox x when Ir_value.needs_box t -> Printf.sprintf "(unbox %s %s)" (scalar_ty t) (var x)
    | Box (_,x) | Unbox x -> var x
    | Num n -> constant (Printf.sprintf "of_z (Z.of_string %S)" (Z.to_string n))
    | Str s -> constant (Printf.sprintf "of_string %S" s)
    | IsShared _ -> constant "of_bool true" in
  let rec body name ind (b:Ir.body) =
    let nl = "\n" ^ String.make ind ' ' in
    let body = body name in
    let text = match b with
    | Let (x,t,e,k) when Ir.tail_call x e k -> expr t e
    | Let (x,t,e,k) -> Printf.sprintf "let %s = %s in%s%s" (var x) (expr t e) nl (body ind k)
    | Join (j,ps,v,k) ->
        let ps = match Iarray.to_list ps with
          | [] -> "()"
          | ps -> String.concat " " (List.map (fun (q:Ir.param) -> var q.x) ps) in
        Printf.sprintf "let j_%d %s =%s  %s in%s%s" j ps nl (body (ind+2) v) nl (body ind k)
    | Jump (j,ys) -> Printf.sprintf "Ir_eval.step m; j_%d %s" j
        (match Iarray.to_list ys with [] -> "()" | ys -> String.concat " " (List.map arg ys))
    | Set (x,i,y,k) ->
        Printf.sprintf "set_field %s %d %s;%s%s" (var x) i (arg y) nl (body ind k)
    | SetTag (x,c,k) ->
        Printf.sprintf "set_tag %s %d;%s%s" (var x) c nl (body ind k)
    | USet (x,i,y,k) ->
        Printf.sprintf "set_scalar %s %d Ir.USize %s;%s%s" (var x) (Ir.scalar_byte_offset i 0) (var y) nl (body ind k)
    | SSet (x,n,off,y,t,k) ->
        Printf.sprintf "set_scalar %s %d %s %s;%s%s" (var x) (Ir.scalar_byte_offset n off) (scalar_ty t) (var y) nl (body ind k)
    | Inc (_,_,k) | Dec (_,_,k) | Del (_,k) -> body ind k
    | Case (_,x,_,alts) ->
        let arms = Iarray.to_list alts |> List.map (function
          | Ir.Alt (c,k) -> Printf.sprintf "%s| %d ->%s  %s" nl c.cidx nl (body (ind+2) k)
          | Default k -> Printf.sprintf "%s| _ ->%s  %s" nl nl (body (ind+2) k)) in
        let total = Iarray.exists (function Ir.Default _ -> true | _ -> false) alts in
        Printf.sprintf "(match tag %s with%s%s)" (var x) (String.concat "" arms)
          (if total then "" else Printf.sprintf "%s| _ -> fail \"%%s: missing IR branch\" %S" nl name)
    | Ret y -> arg y
    | Unreachable -> Printf.sprintf "fail \"%%s: reached unreachable code\" %S" name in
    text in
  let params (d:Ir.decl) = match Iarray.to_list d.params with
    | [] -> "()"
    | ps -> String.concat " " (List.map (fun (q:Ir.param) -> var q.x) ps) in
  let definition (d:Ir.decl) =
    (* One step per call and per jump, so every loop iteration is
       charged and a budget still ends any unbounded computation. The
       interpreter charges each instruction; compiled code need not
       match its counts, which only bound the work. *)
    Printf.sprintf "(* %s *)\n%s (m : Ir_eval.machine) %s : value =\n  Ir_eval.step m; %s\n"
      d.id (ident "f_" d.id) (params d) (body d.id 2 (Option.get d.code)) in
  let header = "[@@@ocaml.warning \"-26-27-32-33-35-37-39-69\"]\nopen Leanox\nopen Ir_value\n" in
  List.iter (fun (u,groups) ->
    current := u; Hashtbl.reset constants; order := [];
    let text = Buffer.create (1 lsl 16) in
    List.iter (fun group ->
      Buffer.add_string text ("let rec " ^ String.concat "and " (List.map definition group) ^ "\n")) groups;
    let pre = Buffer.create 1024 in
    Buffer.add_string pre header;
    List.iter (fun (k,text) -> Printf.bprintf pre "let %s = %s\n" k text) (List.rev !order);
    write dir (String.uncapitalize_ascii u ^ ".ml") (Buffer.contents pre ^ Buffer.contents text)) l.units;
  current := "";
  (* Registration: every compiled function, under its Lean name. The
     expected IR and the installers go in parts of a bounded size, as one
     unit for thousands of functions outgrows the assembler's offsets. *)
  let selected = match selection with Selected _ -> true | Reach _ -> false in
  let requirements = Ir_selection.capture ~selected p l.fns |> List.map (fun (name,scope,expected) ->
    let kind = match scope with
      | Ir_selection.Body -> "Body"
      | Selected owner -> Printf.sprintf "Selected %S" owner
      | Dynamic {provider;target} ->
          Printf.sprintf "Dynamic {provider=%S;target=%S}" provider target
      | Interface -> "Interface" in
    let bytes = match expected with None -> "None" | Some s -> Printf.sprintf "Some %S" s in
    Printf.sprintf "    (%S, Ir_selection.%s, %s);\n" name kind bytes) in
  let installers = List.map (fun (d:Ir.decl) ->
    let n = Iarray.length d.params in
    let xs = List.init n (Printf.sprintf "a%d") in
    Printf.sprintf "  install %S (fun m -> function [%s] -> %s m %s | _ -> fail \"IR arity mismatch for %%s\" %S);\n"
      d.id (String.concat "; " xs) (fname d.id) (if n = 0 then "()" else String.concat " " xs) d.id) l.fns in
  let rec chunks = function
    | [] -> []
    | xs -> List.take 400 xs :: chunks (List.drop 400 xs) in
  let part kind i lines =
    let name = Printf.sprintf "aot_%s_%d" kind i in
    write dir (name ^ ".ml") (header ^ String.concat "" lines);
    String.capitalize_ascii name in
  let required = List.mapi (fun i lines ->
    part "required" i ("let entries = [|\n" :: lines @ ["  |]\n"])) (chunks requirements) in
  let installs = List.mapi (fun i lines ->
    part "install" i ("let install install =\n" :: lines @ ["  ()\n"])) (chunks installers) in
  write dir "aot_root.ml" (header ^ "let register p =\n" ^
    Printf.sprintf "  let install = Ir_selection.installer p (Array.concat [%s]) in\n"
      (String.concat "; " (List.map (fun m -> m ^ ".entries") required)) ^
    String.concat "" (List.map (fun m -> Printf.sprintf "  %s.install install;\n" m) installs) ^
    "  ()\n");
  write dir "aot_run.ml" "(* ir_run, with the compiled functions. *)\nlet () = Leanox.Ir_main.main ~prepare:Aot_values.Aot_root.register ()\n";
  write dir "dune" (Printf.sprintf
    "; Generated by tools/ir_aot --values.\n(library\n (name aot_values)\n (modules (:standard \\ aot_run))\n (flags (:standard -w -a))\n (ocamlopt_flags (:standard %s))\n (libraries leanox zarith))\n\n(executable\n (name aot_run)\n (modules aot_run)\n (libraries aot_values leanox))\n"
    (Option.value ~default:"-O3" (Sys.getenv_opt "AOT_OPT")));
  Printf.printf "%d functions in %d units\n" (List.length l.fns) (List.length l.units)
