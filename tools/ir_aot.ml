(* Ahead-of-time compilation of Lean IR to OxCaml: a prototype that bounds
   what compiled code over plain OxCaml values gains on the interpreter.

     ir_aot -I DIR ... --select FILE DIR  compile named functions over Ir_value
     ir_aot -I DIR ... --names             list every function with an IR body
     ir_aot -I DIR ... --list ROOT       functions and runtime calls reached
     ir_aot -I DIR ... --emit ROOT DIR  OxCaml for everything ROOT reaches

   Lean values become OxCaml values (see aot/rt/aot_rt.ml): a scalar or small
   natural number is an immediate, a constructor is a block whose tag is
   Lean's constructor index, with its object fields first and its scalar
   area after them as unboxed words. *)
open Leanox
open Ir_aot_layout

let mangle = ident "e_"

let program dirs = Ir_eval.link_dirs ~jobs:Leanox_core.Parallel.capacity dirs

type kind = Obj | Int | Word | Flt
let kind : Ir.ty -> kind = function
  | Object | TObject | Tagged | Erased | Void -> Obj
  | UInt8 | UInt16 | UInt32 -> Int
  | UInt64 | USize -> Word
  | Float -> Flt
  | t -> failwith ("ir_aot: unsupported type " ^ ty_name t)
let oxtype t = match kind t with Obj -> "o" | Int -> "int" | Word -> "int64_u" | Flt -> "float"
(* A point that is never reached, at a type: raise has a value layout. *)
let never t = match kind t with
  | Word -> "(Aot_rt.w64 (raise Aot_rt.Unreachable))"
  | _ -> "(raise Aot_rt.Unreachable)"

(* Constructor shapes: object fields and scalar words, with the largest
   tag allocated at that shape. *)
let shapes : (int * int,int) Hashtbl.t = Hashtbl.create 16
let shape_name (n,k) = Printf.sprintf "s_%d_%d" n k
(* Views read a word at an absolute field index. *)
let views : (int,unit) Hashtbl.t = Hashtbl.create 16

let emit ?(stub=false) (p:Ir_eval.program) root dir =
  let l = layout p (Reach root) in
  let {fns;externs;decl;target;unit_of;_} = l in
  let current = ref "" in
  let fname name =
    let name = target name in
    if l.compiled name then
      let u = unit_of name in
      (if u = !current then "" else u ^ ".") ^ ident "f_" name
    else (if stub then "Aot_stubs." else "Aot_rt.") ^ mangle name in
  let constants = ref [] and nullary = Hashtbl.create 16 in
  let var x = Printf.sprintf "x_%d" x in
  let arg = function Ir.Var x -> var x | Irrelevant -> "Aot_rt.box0" in
  let args ys = match Iarray.to_list ys with
    | [] -> "()"
    | ys -> String.concat " " (List.map arg ys) in
  let call f ys =
    let d = decl (target f) in
    if Iarray.length d.params = 0 then fname f ^ " ()" else fname f ^ " " ^ args ys in
  let view off =
    let i = off / 8 in
    Hashtbl.replace views i ();
    Printf.sprintf "Aot_shapes.v_%d" i in
  let word_at x off = Printf.sprintf "(Obj.obj %s : %s).w" x (view off) in
  let small_read x off t =
    let word = word_at x off and shift = 8 * (off mod 8) in
    let mask = match t with Ir.UInt8 -> "0xff" | UInt16 -> "0xffff" | _ -> "0xffffffff" in
    Printf.sprintf "(Int64.to_int (Int64.shift_right_logical (Aot_rt.u64 %s) %d) land %s)" word shift mask in
  let num t n = match kind t with
    | Obj when Z.fits_int n && Z.sign n >= 0 && Z.lt n (Z.of_int max_int) ->
        Printf.sprintf "(Aot_rt.of_int %s)" (Z.to_string n)
    | Obj ->
        let k = List.length !constants in
        constants := n :: !constants; Printf.sprintf "big_%d" k
    | Int -> Z.to_string n
    | Word -> Printf.sprintf "(Aot_rt.w64 (%LdL))" (Z.to_int64_unsigned (Z.extract n 0 64))
    | Flt -> Printf.sprintf "%h" (Z.to_float n) in
  let ctor (c:Ir.ctor) ys =
    if c.size = 0 && c.usize = 0 && c.ssize = 0 then Printf.sprintf "(Aot_rt.of_int %d)" c.cidx else begin
      let k = Ir.scalar_words c in
      let key = (c.size,k) in
      Hashtbl.replace shapes key (max c.cidx (Option.value ~default:0 (Hashtbl.find_opt shapes key)));
      let fields = List.mapi (fun i y -> Printf.sprintf "o%d = %s" i (arg y)) (Iarray.to_list ys)
                   @ List.init k (fun j -> Printf.sprintf "w%d = Aot_rt.w64 0L" j) in
      Printf.sprintf "(Obj.repr (Aot_shapes.%s_%d { %s }))" (String.uppercase_ascii (shape_name key)) c.cidx
        (String.concat "; " fields)
    end in
  let expr (t:Ir.ty) = function
    | Ir.Ctor (c,ys) | Reuse (_,c,_,ys) -> ctor c ys
    | Reset _ -> "Aot_rt.box0"
    | Proj (i,x) -> Printf.sprintf "(Obj.field %s %d)" (var x) i
    | UProj (i,x) -> word_at (var x) (Ir.scalar_byte_offset i 0)
    | SProj (n,off,x) ->
        let off = Ir.scalar_byte_offset n off in
        (match kind t with
        | Word -> word_at (var x) off
        | Flt -> Printf.sprintf "(Int64.float_of_bits (Aot_rt.u64 %s))" (word_at (var x) off)
        | Int -> small_read (var x) off t
        | Obj -> failwith "sproj of an object")
    | Fap (f,ys) -> call f ys
    | Pap (f,ys) ->
        let d = decl (target f) in
        let n = Iarray.length d.params in
        Printf.sprintf "(Aot_rt.closure %d (fun a -> %s %s) [|%s|])" n (fname f)
          (String.concat " " (List.init n (fun i -> Printf.sprintf "a.(%d)" i)))
          (String.concat "; " (List.map arg (Iarray.to_list ys)))
    | Ap (x,ys) -> Printf.sprintf "(Aot_rt.apply %s [|%s|])" (var x)
                     (String.concat "; " (List.map arg (Iarray.to_list ys)))
    | Box (ty,x) -> (match kind ty with
        | Obj -> var x
        | Int -> Printf.sprintf "(Aot_rt.of_int %s)" (var x)
        | Word -> Printf.sprintf "(Aot_rt.box_word %s)" (var x)
        | Flt -> Printf.sprintf "(Aot_rt.box_word (Aot_rt.w64 (Int64.bits_of_float %s)))" (var x))
    | Unbox x -> (match kind t with
        | Obj -> var x
        | Int -> Printf.sprintf "(Aot_rt.int %s)" (var x)
        | Word -> Printf.sprintf "(Aot_rt.unbox_word %s)" (var x)
        | Flt -> Printf.sprintf "(Int64.float_of_bits (Aot_rt.u64 (Aot_rt.unbox_word %s)))" (var x))
    | Num n -> num t n
    | Str s -> Printf.sprintf "(Obj.repr %S)" s
    | IsShared _ -> "1" in
  let result = ref Ir.Object in
  let rec body ind (b:Ir.body) =
    let nl = "\n" ^ String.make ind ' ' in
    match b with
    | Let (x,t,e,k) ->
        Printf.sprintf "let %s : %s = %s in%s%s" (var x) (oxtype t) (expr t e) nl (body ind k)
    | Join (j,ps,v,k) ->
        let ps = match Iarray.to_list ps with
          | [] -> "()"
          | ps -> String.concat " " (List.map (fun (q:Ir.param) ->
              Printf.sprintf "(%s : %s)" (var q.x) (oxtype q.ty)) ps) in
        Printf.sprintf "let j_%d %s =%s  %s in%s%s" j ps nl (body (ind+2) v) nl (body ind k)
    | Jump (j,ys) -> Printf.sprintf "j_%d %s" j (args ys)
    | Set (x,i,y,k) -> Printf.sprintf "Obj.set_field %s %d %s;%s%s" (var x) i (arg y) nl (body ind k)
    (* Only the path that reuses an unshared object sets a tag, and every
       object counts as shared. *)
    | SetTag _ -> never !result
    | USet (x,i,y,k) ->
        let off = Ir.scalar_byte_offset i 0 in
        Printf.sprintf "(Obj.obj %s : %s).w <- %s;%s%s" (var x) (view off) (var y) nl (body ind k)
    | SSet (x,n,off,y,t,k) ->
        let off = Ir.scalar_byte_offset n off in
        let value = match kind t with
          | Word -> var y
          | Flt -> Printf.sprintf "(Aot_rt.w64 (Int64.bits_of_float %s))" (var y)
          | Int ->
              let shift = 8 * (off mod 8) in
              let mask = match t with Ir.UInt8 -> "0xffL" | UInt16 -> "0xffffL" | _ -> "0xffffffffL" in
              Printf.sprintf "(Aot_rt.w64 (Int64.logor (Int64.logand (Aot_rt.u64 (Obj.obj %s : %s).w) (Int64.lognot (Int64.shift_left %s %d))) (Int64.shift_left (Int64.of_int %s) %d)))"
                (var x) (view off) mask shift (var y) shift
          | Obj -> failwith "sset of an object" in
        Printf.sprintf "(Obj.obj %s : %s).w <- %s;%s%s" (var x) (view off) value nl (body ind k)
    | Inc (_,_,k) | Dec (_,_,k) | Del (_,k) -> body ind k
    | Case (_,x,t,alts) ->
        let scrutinee = match kind t with
          | Obj -> Printf.sprintf "Aot_rt.tag_of %s" (var x)
          | Int -> var x
          | _ -> failwith "case on a word" in
        let arms = Iarray.to_list alts |> List.map (function
          | Ir.Alt (c,k) -> Printf.sprintf "%s| %d ->%s  %s" nl c.cidx nl (body (ind+2) k)
          | Default k -> Printf.sprintf "%s| _ ->%s  %s" nl nl (body (ind+2) k)) in
        let total = Iarray.exists (function Ir.Default _ -> true | _ -> false) alts in
        Printf.sprintf "(match %s with%s%s)" scrutinee (String.concat "" arms)
          (if total then "" else nl ^ "| _ -> " ^ never !result)
    | Ret y -> arg y
    | Unreachable -> never !result in
  let definition (d:Ir.decl) =
    result := d.result;
    let code = body 2 (Option.get d.code) in
    let name = ident "f_" d.id in
    let params = match Iarray.to_list d.params with
      | [] -> "()"
      | ps -> String.concat " " (List.map (fun (q:Ir.param) ->
          Printf.sprintf "(%s : %s)" (var q.x) (oxtype q.ty)) ps) in
    if Iarray.length d.params = 0 && kind d.result = Obj then begin
      let i = Hashtbl.length nullary in
      Hashtbl.replace nullary d.id i;
      Printf.sprintf "(* %s *)\n%s () : o =\n  if Bytes.unsafe_get ready %d <> '\\000' then consts.(%d) else begin\n  let v = begin\n  %s\n  end in consts.(%d) <- v; Bytes.unsafe_set ready %d '\\001'; v end\n"
        d.id name i i code i i
    end else
      Printf.sprintf "(* %s *)\n%s %s : %s =\n  %s\n" d.id name params (oxtype d.result) code in
  let write = write dir in
  let header = "[@@@ocaml.warning \"-26-27-32-33-35-37-39-69\"]\ntype o = Obj.t\n" in
  List.iter (fun (u,groups) ->
    current := u; constants := []; Hashtbl.reset nullary;
    let text = Buffer.create (1 lsl 16) in
    List.iter (fun group ->
      let defs = List.map definition group in
      Buffer.add_string text ("let rec " ^ String.concat "and " defs ^ "\n")) groups;
    let pre = Buffer.create 1024 in
    Buffer.add_string pre header;
    Printf.bprintf pre "let consts : o array = Array.make %d Aot_rt.box0\nlet ready = Bytes.make %d '\\000'\n"
      (max 1 (Hashtbl.length nullary)) (max 1 (Hashtbl.length nullary));
    List.iteri (fun k n -> Printf.bprintf pre "let big_%d : o = Obj.repr (Z.of_string %S)\n" k (Z.to_string n))
      (List.rev !constants);
    write (String.uncapitalize_ascii u ^ ".ml") (Buffer.contents pre ^ Buffer.contents text)) l.units;
  (* Shapes and views, shared by the units. *)
  let shared = Buffer.create 4096 in
  Buffer.add_string shared header;
  Hashtbl.iter (fun (n,k) top ->
    let fields = List.init n (fun i -> Printf.sprintf "o%d : o" i)
                 @ List.init k (fun j -> Printf.sprintf "mutable w%d : int64_u" j) in
    let record = "{ " ^ String.concat "; " fields ^ " }" in
    Printf.bprintf shared "type %s = %s\n" (shape_name (n,k))
      (String.concat " | " (List.init (top+1) (fun t ->
         Printf.sprintf "%s_%d of %s" (String.uppercase_ascii (shape_name (n,k))) t record)))) shapes;
  Hashtbl.iter (fun i () ->
    Printf.bprintf shared "type v_%d = { %smutable w : int64_u }\n" i
      (String.concat "" (List.init i (fun j -> Printf.sprintf "a%d : o; " j)))) views;
  write "aot_shapes.ml" (Buffer.contents shared);
  if stub then begin
    (* Typed stubs for every runtime function: to measure compiling. *)
    let b = Buffer.create 4096 in
    Buffer.add_string b header;
    Hashtbl.iter (fun name target -> if target = None then begin
      let d = decl name in
      let ps = match Iarray.to_list d.params with
        | [] -> "()"
        | ps -> String.concat " " (List.map (fun (q:Ir.param) -> Printf.sprintf "(_ : %s)" (oxtype q.ty)) ps) in
      Printf.bprintf b "let %s %s : %s = %s\n" (mangle name) ps (oxtype d.result) (never d.result)
    end) externs;
    write "aot_stubs.ml" (Buffer.contents b)
  end;
  current := "";
  write "aot_root.ml" (Printf.sprintf "let root = %s\n" (fname root));
  write "dune" (Printf.sprintf
    "; Generated by tools/ir_aot.\n(library\n (name aot_gen)\n (flags (:standard -w -a))\n (ocamlopt_flags (:standard %s))\n (libraries aot_rt zarith))\n"
    (Option.value ~default:"-O3" (Sys.getenv_opt "AOT_OPT")));
  Printf.printf "%d functions in %d units\n" (List.length fns) (List.length l.units)

let () =
  let usage = "ir_aot -I DIR (--names | --list ROOT | --emit [--values | --stub] ROOT DIR | --select FILE DIR)" in
  let dirs = ref [] and rest = ref [] in
  let mode = ref None and backend = ref None in
  let choose slot setting = Arg.Unit (fun () ->
    if Option.is_some !slot then raise (Arg.Bad "conflicting output options");
    slot := Some setting) in
  Arg.parse ["-I",Arg.String (fun d -> dirs := d :: !dirs),"DIR compiled modules";
             "--select",choose mode `Select,"compile only the functions named in FILE to DIR";
             "--names",choose mode `Names,"list every function with an IR body, to renew a selection";
             "--list",choose mode `List,"list what ROOT reaches";
             "--emit",choose mode `Emit,"write OxCaml units for ROOT to DIR";
             "--values",choose backend `Values,"compile over the interpreter's values";
             "--stub",choose backend `Stub,"use typed stubs for runtime functions"]
    (fun a -> rest := a :: !rest) usage;
  let p = lazy (program (List.rev !dirs)) in
  match !mode,!backend,List.rev !rest with
  | Some `Names,None,[] ->
      let p = Lazy.force p in
      Hashtbl.iter (fun _ (m:Ir.t) -> Iarray.iter (fun e ->
        match Ir_eval.compiled_decl p (Ir.id e) with
        | Some {code=Some _;_} -> print_endline (Ir.id e)
        | _ -> ()) m.decls) p.modules
  | Some `List,None,[root] ->
      let p = Lazy.force p in
      let fns,externs = reach p root in
      Printf.printf "%d functions\n" (List.length fns);
      Hashtbl.iter (fun name target -> match target with
        | None ->
            let d = Option.get (Ir_eval.compiled_decl p name) in
            Printf.printf "extern %s : %s -> %s\n" name
              (String.concat " " (List.map (fun (q:Ir.param) -> ty_name q.ty) (Iarray.to_list d.params)))
              (ty_name d.result)
        | Some t -> Printf.printf "exported %s -> %s\n" name t) externs
  | Some `Select,None,[file;path] ->
      let names = In_channel.with_open_text file In_channel.input_lines
        |> List.filter (fun s -> s <> "") |> List.sort_uniq String.compare in
      if names = [] then failwith "empty selection";
      Ir_aot_values.emit (Lazy.force p) (Selected names) path
  | Some `Emit,Some `Values,[root;path] -> Ir_aot_values.emit (Lazy.force p) (Reach root) path
  | Some `Emit,backend,[root;path] -> emit ~stub:(backend = Some `Stub) (Lazy.force p) root path
  | _ -> prerr_endline usage; exit 2
