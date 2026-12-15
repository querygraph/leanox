(* Ahead-of-time compilation of Lean IR to OxCaml: a prototype that bounds
   what compiled code over plain OxCaml values gains on the interpreter.

     ir_aot -I DIR ... --list ROOT       functions and runtime calls reached
     ir_aot -I DIR ... --emit ROOT FILE  OxCaml for everything ROOT reaches

   Lean values become OxCaml values (see aot/aot_rt.ml): a scalar or small
   natural number is an immediate, a constructor is a block whose tag is
   Lean's constructor index, with its object fields first and its scalar
   area after them as unboxed words. *)
open Leanox

let rec ty_name : Ir.ty -> string = function
  | Float -> "float" | Float32 -> "float32" | UInt8 -> "u8" | UInt16 -> "u16"
  | UInt32 -> "u32" | UInt64 -> "u64" | USize -> "usize" | Erased -> "◾"
  | Object -> "obj" | TObject -> "tobj" | Tagged -> "tagged" | Void -> "void"
  | Struct _ -> "struct" | Union _ -> "union"

let program dirs = Ir_eval.link_dirs ~jobs:Leanox_core.Parallel.capacity dirs

(* What a function's code calls, and the functions passed as closures. *)
let rec calls acc (b:Ir.body) = match b with
  | Let (_,_,e,k) ->
      let acc = match e with Fap (f,_) | Pap (f,_) -> f :: acc | _ -> acc in
      calls acc k
  | Join (_,_,v,k) -> calls (calls acc v) k
  | Set (_,_,_,k) | SetTag (_,_,k) | USet (_,_,_,k) | SSet (_,_,_,_,_,k)
  | Inc (_,_,k) | Dec (_,_,k) | Del (_,k) -> calls acc k
  | Case (_,_,_,alts) ->
      Iarray.fold_left (fun acc -> function Ir.Alt (_,k) | Default k -> calls acc k) acc alts
  | Ret _ | Jump _ | Unreachable -> acc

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
          | Some body ->
              Hashtbl.replace code name d;
              List.iter visit (calls [] body);
              order := d :: !order
          | None ->
              match Option.bind d.symbol (Hashtbl.find_opt p.exported) with
              | Some target when target <> name ->
                  Hashtbl.replace externs name (Some target); visit target
              | _ -> Hashtbl.replace externs name None in
  visit root;
  List.rev !order,externs

(* OxCaml names: e_ and the Lean name for a runtime function, f_N for a
   compiled one. *)
let mangle name =
  let b = Buffer.create (String.length name + 8) in
  String.iter (fun c -> match c with
    | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> Buffer.add_char b c
    | '.' -> Buffer.add_string b "__"
    | c -> Printf.bprintf b "_%x_" (Char.code c)) name;
  "e_" ^ Buffer.contents b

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
let words (c:Ir.ctor) = c.usize + (c.ssize + 7) / 8
let shape_name (n,k) = Printf.sprintf "s_%d_%d" n k
(* Views read a word at an absolute field index. *)
let views : (int,unit) Hashtbl.t = Hashtbl.create 16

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

(* Everything root reaches, as one OxCaml unit per Lean module (Lean's
   imports keep units acyclic) in DIR, with the constructor shapes in
   Aot_shapes and Aot_root.root the root function. Within a unit,
   functions are emitted by strongly connected components, so each
   recursive group is as small as the code allows. *)
(* What root reaches, laid out in units: Lean modules, merged where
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

let layout (p:Ir_eval.program) root =
  let fns,externs = reach p root in
  let decl name = Option.get (Ir_eval.compiled_decl p name) in
  let target name = match Hashtbl.find_opt externs name with
    | Some (Some t) -> t | _ -> name in
  let compiled = Hashtbl.create 1024 in
  List.iter (fun (d:Ir.decl) -> Hashtbl.replace compiled d.id d) fns;
  let module_of name = Option.value ~default:"Unknown" (Hashtbl.find_opt p.owner name) in
  let module_calls = Hashtbl.create 256 in
  List.iter (fun (d:Ir.decl) ->
    let m = module_of d.id in
    let out = Option.value ~default:[] (Hashtbl.find_opt module_calls m) in
    let callees = List.filter_map (fun f -> let f = target f in
      if Hashtbl.mem compiled f && module_of f <> m then Some (module_of f) else None)
      (calls [] (Option.get d.code)) in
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
            (calls [] (Option.get (Hashtbl.find local name).code)) in
        let groups = components (List.map (fun (d:Ir.decl) -> d.id) ds) edges in
        Some (u,List.map (List.map (Hashtbl.find local)) groups)) module_groups in
  {fns;externs;decl;target;compiled=Hashtbl.mem compiled;unit_of;units}

let write dir file text =
  (try Sys.mkdir dir 0o755 with Sys_error _ -> ());
  Out_channel.with_open_text (Filename.concat dir file) (fun oc -> output_string oc text)

let emit ?(stub=false) (p:Ir_eval.program) root dir =
  let l = layout p root in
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
  let view i = Hashtbl.replace views i (); Printf.sprintf "Aot_shapes.v_%d" i in
  let word_at x i = Printf.sprintf "(Obj.obj %s : %s).w" x (view i) in
  let small_read x n off t =
    let word = word_at x (n + off / 8) and shift = 8 * (off mod 8) in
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
      let k = words c in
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
    | UProj (i,x) -> word_at (var x) i
    | SProj (n,off,x) -> (match kind t with
        | Word -> word_at (var x) (n + off / 8)
        | Flt -> Printf.sprintf "(Int64.float_of_bits (Aot_rt.u64 %s))" (word_at (var x) (n + off / 8))
        | Int -> small_read (var x) n off t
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
        Printf.sprintf "(Obj.obj %s : %s).w <- %s;%s%s" (var x) (view i) (var y) nl (body ind k)
    | SSet (x,n,off,y,t,k) ->
        let i = n + off / 8 in
        let value = match kind t with
          | Word -> var y
          | Flt -> Printf.sprintf "(Aot_rt.w64 (Int64.bits_of_float %s))" (var y)
          | Int ->
              let shift = 8 * (off mod 8) in
              let mask = match t with Ir.UInt8 -> "0xffL" | UInt16 -> "0xffffL" | _ -> "0xffffffffL" in
              Printf.sprintf "(Aot_rt.w64 (Int64.logor (Int64.logand (Aot_rt.u64 (Obj.obj %s : %s).w) (Int64.lognot (Int64.shift_left %s %d))) (Int64.shift_left (Int64.of_int %s) %d)))"
                (var x) (view i) mask shift (var y) shift
          | Obj -> failwith "sset of an object" in
        Printf.sprintf "(Obj.obj %s : %s).w <- %s;%s%s" (var x) (view i) value nl (body ind k)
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

(* The same code over the interpreter's values (Ir_value): every value
   is a [value], and compiled functions are registered with Ir_eval, which
   runs them in place of their IR. What compiled code does not define
   (runtime functions, constants, closures) it reaches through the
   machine, so module initialization, constants computed once and
   evalConst work unchanged. *)
let emit_values (p:Ir_eval.program) root dir =
  let l = layout p root in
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
  let list ys = "[" ^ String.concat "; " (List.map arg (Iarray.to_list ys)) ^ "]" in
  let call f ys =
    if direct f then Printf.sprintf "%s m %s" (fname f) (String.concat " " (List.map arg (Iarray.to_list ys)))
    else Printf.sprintf "Ir_eval.call m %S %s" f (list ys) in
  let scalar_ty : Ir.ty -> string = function
    | UInt8 -> "Ir.UInt8" | UInt16 -> "Ir.UInt16" | UInt32 -> "Ir.UInt32" | UInt64 -> "Ir.UInt64"
    | USize -> "Ir.USize" | Float -> "Ir.Float" | Float32 -> "Ir.Float32"
    | t -> failwith ("ir_aot: scalar of type " ^ ty_name t) in
  let ctor (c:Ir.ctor) ys =
    if c.size = 0 && c.usize = 0 && c.ssize = 0 then constant (Printf.sprintf "of_int %d" c.cidx)
    else Printf.sprintf "(with_scalars %d [|%s|] %s)" c.cidx
        (String.concat "; " (List.map arg (Iarray.to_list ys)))
        (let n = 8*c.usize + c.ssize in if n = 0 then "Bytes.empty" else Printf.sprintf "(Bytes.make %d '\\000')" n) in
  let expr (t:Ir.ty) = function
    | Ir.Ctor (c,ys) | Reuse (_,c,_,ys) -> ctor c ys
    | Reset _ -> "unit"
    | Proj (i,x) -> Printf.sprintf "(Ir_eval.field %d %s)" i (var x)
    | UProj (i,x) -> Printf.sprintf "(Ir_eval.scalar %d Ir.USize %s)" (8*i) (var x)
    | SProj (n,off,x) -> Printf.sprintf "(Ir_eval.scalar %d %s %s)" (8*n+off) (scalar_ty t) (var x)
    | Fap (f,ys) -> call f ys
    | Pap (f,ys) ->
        Printf.sprintf "(closure (Named %S) %d %s)" f (Iarray.length (l.decl (l.target f)).params) (list ys)
    | Ap (x,ys) -> Printf.sprintf "(Ir_eval.apply m %s %s)" (var x) (list ys)
    | Box (_,x) | Unbox x -> var x
    | Num n -> constant (Printf.sprintf "Int (Z.of_string %S)" (Z.to_string n))
    | Str s -> constant (Printf.sprintf "Str %S" s)
    | IsShared _ -> constant "of_bool true" in
  let rec body name ind (b:Ir.body) =
    let nl = "\n" ^ String.make ind ' ' in
    let body = body name in
    match b with
    | Let (x,t,e,k) -> Printf.sprintf "let %s = %s in%s%s" (var x) (expr t e) nl (body ind k)
    | Join (j,ps,v,k) ->
        let ps = match Iarray.to_list ps with
          | [] -> "()"
          | ps -> String.concat " " (List.map (fun (q:Ir.param) -> var q.x) ps) in
        Printf.sprintf "let j_%d %s =%s  %s in%s%s" j ps nl (body (ind+2) v) nl (body ind k)
    | Jump (j,ys) -> Printf.sprintf "j_%d %s" j
        (match Iarray.to_list ys with [] -> "()" | ys -> String.concat " " (List.map arg ys))
    | Set (x,i,y,k) ->
        Printf.sprintf "(Ir_eval.the_obj %S %s).fields.(%d) <- %s;%s%s" name (var x) i (arg y) nl (body ind k)
    | SetTag (x,c,k) ->
        Printf.sprintf "(Ir_eval.the_obj %S %s).tag <- %d;%s%s" name (var x) c nl (body ind k)
    | USet (x,i,y,k) ->
        Printf.sprintf "Ir_eval.set_scalar %s %d Ir.USize %s;%s%s" (var x) (8*i) (var y) nl (body ind k)
    | SSet (x,n,off,y,t,k) ->
        Printf.sprintf "Ir_eval.set_scalar %s %d %s %s;%s%s" (var x) (8*n+off) (scalar_ty t) (var y) nl (body ind k)
    | Inc (_,_,k) | Dec (_,_,k) | Del (_,k) -> body ind k
    | Case (_,x,_,alts) ->
        let arms = Iarray.to_list alts |> List.map (function
          | Ir.Alt (c,k) -> Printf.sprintf "%s| %d ->%s  %s" nl c.cidx nl (body (ind+2) k)
          | Default k -> Printf.sprintf "%s| _ ->%s  %s" nl nl (body (ind+2) k)) in
        let total = Iarray.exists (function Ir.Default _ -> true | _ -> false) alts in
        Printf.sprintf "(match Ir_eval.tag %S %s with%s%s)" name (var x) (String.concat "" arms)
          (if total then "" else Printf.sprintf "%s| _ -> fail \"%%s: missing IR branch\" %S" nl name)
    | Ret y -> arg y
    | Unreachable -> Printf.sprintf "fail \"%%s: reached unreachable code\" %S" name in
  let params (d:Ir.decl) = match Iarray.to_list d.params with
    | [] -> "()"
    | ps -> String.concat " " (List.map (fun (q:Ir.param) -> var q.x) ps) in
  let definition (d:Ir.decl) =
    Printf.sprintf "(* %s *)\n%s (m : Ir_eval.machine) %s : value =\n  %s\n"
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
  (* Registration: every compiled function, under its Lean name. *)
  let reg = Buffer.create (1 lsl 16) in
  Buffer.add_string reg (header ^ "let register () =\n");
  List.iter (fun (d:Ir.decl) ->
    let n = Iarray.length d.params in
    let xs = List.init n (Printf.sprintf "a%d") in
    Printf.bprintf reg "  Ir_eval.register %S (fun m -> function [%s] -> %s m %s | _ -> fail \"IR arity mismatch for %%s\" %S);\n"
      d.id (String.concat "; " xs) (fname d.id) (if n = 0 then "()" else String.concat " " xs) d.id) l.fns;
  Buffer.add_string reg "  ()\n";
  write dir "aot_root.ml" (Buffer.contents reg);
  write dir "aot_run.ml" "(* ir_run, with the compiled functions. *)\nlet () = Aot_values.Aot_root.register (); Leanox.Ir_main.main ()\n";
  write dir "dune" (Printf.sprintf
    "; Generated by tools/ir_aot --values.\n(library\n (name aot_values)\n (modules (:standard \\ aot_run))\n (flags (:standard -w -a))\n (ocamlopt_flags (:standard %s))\n (libraries leanox zarith))\n\n(executable\n (name aot_run)\n (modules aot_run)\n (libraries aot_values leanox))\n"
    (Option.value ~default:"-O3" (Sys.getenv_opt "AOT_OPT")));
  Printf.printf "%d functions in %d units\n" (List.length l.fns) (List.length l.units)

let () =
  let dirs = ref [] and rest = ref [] and list = ref false and emitting = ref false and stubbing = ref false and values = ref false in
  Arg.parse ["-I",Arg.String (fun d -> dirs := d :: !dirs),"DIR compiled modules";
             "--list",Arg.Set list,"list what ROOT reaches";
             "--emit",Arg.Set emitting,"write OxCaml units for ROOT to DIR";
             "--values",Arg.Set values,"compile over the interpreter's values (Ir_value), registering with Ir_eval";
             "--stub",Arg.Set stubbing,"call typed stubs for runtime functions (to measure compiling)"]
    (fun a -> rest := a :: !rest) "ir_aot -I DIR (--list ROOT | --emit ROOT DIR)";
  let p = program (List.rev !dirs) in
  match List.rev !rest with
  | [root] when !list ->
      let fns,externs = reach p root in
      Printf.printf "%d functions\n" (List.length fns);
      Hashtbl.iter (fun name target -> match target with
        | None ->
            let d = Option.get (Ir_eval.compiled_decl p name) in
            Printf.printf "extern %s : %s -> %s\n" name
              (String.concat " " (List.map (fun (q:Ir.param) -> ty_name q.ty) (Iarray.to_list d.params)))
              (ty_name d.result)
        | Some t -> Printf.printf "exported %s -> %s\n" name t) externs
  | [root;path] when !emitting && !values -> emit_values p root path
  | [root;path] when !emitting -> emit ~stub:!stubbing p root path
  | _ -> prerr_endline "usage: ir_aot -I DIR (--list ROOT | --emit ROOT DIR)"; exit 2
