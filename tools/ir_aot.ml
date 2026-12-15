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

(* Constructor shapes: object fields and scalar words, with the largest
   tag allocated at that shape. *)
let shapes : (int * int,int) Hashtbl.t = Hashtbl.create 16
let words (c:Ir.ctor) = c.usize + (c.ssize + 7) / 8
let shape_name (n,k) = Printf.sprintf "s_%d_%d" n k
(* Views read a word at an absolute field index. *)
let views : (int,unit) Hashtbl.t = Hashtbl.create 16

let emit (p:Ir_eval.program) root path =
  let fns,externs = reach p root in
  let index = Hashtbl.create 256 in
  List.iteri (fun i (d:Ir.decl) -> Hashtbl.replace index d.id i) fns;
  let decl name = Option.get (Ir_eval.compiled_decl p name) in
  let target name = match Hashtbl.find_opt externs name with
    | Some (Some t) -> t | _ -> name in
  let fname name =
    let name = target name in
    match Hashtbl.find_opt index name with
    | Some i -> Printf.sprintf "f_%d" i
    | None -> "Aot_rt." ^ mangle name in
  let constants = ref [] in
  let out = Buffer.create (1 lsl 20) in
  let pr fmt = Printf.bprintf out fmt in
  let var x = Printf.sprintf "x_%d" x in
  let arg = function Ir.Var x -> var x | Irrelevant -> "Aot_rt.box0" in
  let args ys = match Iarray.to_list ys with
    | [] -> "()"
    | ys -> String.concat " " (List.map arg ys) in
  let call f ys =
    let d = decl (target f) in
    if Iarray.length d.params = 0 then fname f ^ " ()" else fname f ^ " " ^ args ys in
  let word_at x i = Hashtbl.replace views i (); Printf.sprintf "(Obj.obj %s : v_%d).w" x i in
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
      Printf.sprintf "(Obj.repr (%s_%d { %s }))" (String.uppercase_ascii (shape_name key)) c.cidx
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
  let types = Hashtbl.create 64 in
  let rec body ind (b:Ir.body) =
    let nl = "\n" ^ String.make ind ' ' in
    match b with
    | Let (x,t,e,k) ->
        Hashtbl.replace types x t;
        Printf.sprintf "let %s : %s = %s in%s%s" (var x) (oxtype t) (expr t e) nl (body ind k)
    | Join (j,ps,v,k) ->
        Iarray.iter (fun (q:Ir.param) -> Hashtbl.replace types q.x q.ty) ps;
        let ps = match Iarray.to_list ps with
          | [] -> "()"
          | ps -> String.concat " " (List.map (fun (q:Ir.param) ->
              Printf.sprintf "(%s : %s)" (var q.x) (oxtype q.ty)) ps) in
        Printf.sprintf "let j_%d %s =%s  %s in%s%s" j ps nl (body (ind+2) v) nl (body ind k)
    | Jump (j,ys) -> Printf.sprintf "j_%d %s" j (args ys)
    | Set (x,i,y,k) -> Printf.sprintf "Obj.set_field %s %d %s;%s%s" (var x) i (arg y) nl (body ind k)
    | SetTag _ -> failwith "ir_aot: setTag"
    | USet (x,i,y,k) ->
        Hashtbl.replace views i ();
        Printf.sprintf "(Obj.obj %s : v_%d).w <- %s;%s%s" (var x) i (var y) nl (body ind k)
    | SSet (x,n,off,y,t,k) ->
        let i = n + off / 8 in
        Hashtbl.replace views i ();
        let value = match kind t with
          | Word -> var y
          | Flt -> Printf.sprintf "(Aot_rt.w64 (Int64.bits_of_float %s))" (var y)
          | Int ->
              let shift = 8 * (off mod 8) in
              let mask = match t with Ir.UInt8 -> "0xffL" | UInt16 -> "0xffffL" | _ -> "0xffffffffL" in
              Printf.sprintf "(Aot_rt.w64 (Int64.logor (Int64.logand (Aot_rt.u64 (Obj.obj %s : v_%d).w) (Int64.lognot (Int64.shift_left %s %d))) (Int64.shift_left (Int64.of_int %s) %d)))"
                (var x) i mask shift (var y) shift
          | Obj -> failwith "sset of an object" in
        Printf.sprintf "(Obj.obj %s : v_%d).w <- %s;%s%s" (var x) i value nl (body ind k)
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
          (if total then "" else nl ^ "| _ -> raise Aot_rt.Unreachable")
    | Ret y -> arg y
    | Unreachable -> "raise Aot_rt.Unreachable" in
  let defs = List.mapi (fun i (d:Ir.decl) ->
    Hashtbl.reset types;
    let code = body 2 (Option.get d.code) in
    let params = match Iarray.to_list d.params with
      | [] -> "()"
      | ps -> String.concat " " (List.map (fun (q:Ir.param) ->
          Printf.sprintf "(%s : %s)" (var q.x) (oxtype q.ty)) ps) in
    if Iarray.length d.params = 0 && kind d.result = Obj then
      Printf.sprintf "(* %s *)\nand f_%d () : o =\n  if Bytes.unsafe_get ready %d <> '\\000' then consts.(%d) else begin\n  let v = begin\n  %s\n  end in consts.(%d) <- v; Bytes.unsafe_set ready %d '\\001'; v end\n"
        d.id i i i code i i
    else
      Printf.sprintf "(* %s *)\nand f_%d %s : %s =\n  %s\n" d.id i params (oxtype d.result) code) fns in
  pr "(* Generated by tools/ir_aot from Lean IR: everything %s reaches. *)\n" root;
  pr "[@@@ocaml.warning \"-26-27-32-33-35-37-39-69\"]\ntype o = Obj.t\n";
  Hashtbl.iter (fun (n,k) top ->
    let fields = List.init n (fun i -> Printf.sprintf "o%d : o" i)
                 @ List.init k (fun j -> Printf.sprintf "mutable w%d : int64_u" j) in
    let record = "{ " ^ String.concat "; " fields ^ " }" in
    pr "type %s = %s\n" (shape_name (n,k))
      (String.concat " | " (List.init (top+1) (fun t ->
         Printf.sprintf "%s_%d of %s" (String.uppercase_ascii (shape_name (n,k))) t record)))) shapes;
  Hashtbl.iter (fun i () ->
    pr "type v_%d = { %smutable w : int64_u }\n" i
      (String.concat "" (List.init i (fun j -> Printf.sprintf "a%d : o; " j)))) views;
  pr "let consts : o array = Array.make %d Aot_rt.box0\nlet ready = Bytes.make %d '\\000'\n"
    (List.length fns) (List.length fns);
  List.iteri (fun k n -> pr "let big_%d : o = Obj.repr (Z.of_string %S)\n" k (Z.to_string n))
    (List.rev !constants);
  pr "let rec f_dummy () = ()\n";
  List.iter (pr "%s") defs;
  pr "let root = f_%d\n" (Hashtbl.find index root);
  Out_channel.with_open_text path (fun oc -> Buffer.output_buffer oc out)

let () =
  let dirs = ref [] and rest = ref [] and list = ref false and emitting = ref false in
  Arg.parse ["-I",Arg.String (fun d -> dirs := d :: !dirs),"DIR compiled modules";
             "--list",Arg.Set list,"list what ROOT reaches";
             "--emit",Arg.Set emitting,"write OxCaml for ROOT to FILE"]
    (fun a -> rest := a :: !rest) "ir_aot -I DIR (--list ROOT | --emit ROOT FILE)";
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
  | [root;path] when !emitting -> emit p root path
  | _ -> prerr_endline "usage: ir_aot -I DIR (--list ROOT | --emit ROOT FILE)"; exit 2
