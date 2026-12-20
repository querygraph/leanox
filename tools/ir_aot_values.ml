open Leanox
open Ir_aot_layout

(* Compile over the interpreter's values (Ir_value): every value
   is a [value], and compiled functions are registered with Ir_eval, which
   runs them in place of their IR. What compiled code does not define
   (runtime functions, constants, closures) it reaches through the
   machine, so module initialization, constants computed once and
   evalConst work unchanged. *)
(* ptrEq as Lean compiles it, ptrAddrUnsafe of both sides compared with
   USize.decEq, becomes one test that gives neither object an identity
   (Ir_value.same_address); this name stands for it in rewritten IR. *)
let same_address_op = "ptrAddrUnsafe.sameAddress"
let ptr_addr_of : Ir.expr -> int option = function
  | Fap ("ptrAddrUnsafe",ys) when Iarray.length ys = 2 ->
      (match Iarray.get ys 1 with Var a -> Some a | Irrelevant -> None)
  | _ -> None

let emit (p:Ir_eval.program) selection dir =
  (* LEANOX_AOT_PROFILE=1: a runner that profiles itself (Ir_prof). *)
  let profile = Sys.getenv_opt "LEANOX_AOT_PROFILE" = Some "1" in
  (* LEANOX_AOT_NATIVE_CHECK=1: native ports checked against the
     generated code on every call (Native_ports.check). *)
  let native_check = Sys.getenv_opt "LEANOX_AOT_NATIVE_CHECK" = Some "1" in
  let l = layout p selection in
  let current = ref "" in
  let direct name =
    let name = l.target name in
    l.compiled name && Iarray.length (l.decl name).params > 0 in
  let is_word : Ir.ty -> bool = function UInt64 | USize -> true | _ -> false in
  (* A function called directly takes its UInt64 and USize parameters
     and returns such a result as an unboxed word, so values like hashes
     cross calls without becoming numbers on the heap. *)
  let word_param f i = direct f && is_word (Iarray.get (l.decl (l.target f)).params i : Ir.param).ty in
  let word_result f = direct f && is_word (l.decl (l.target f)).result in
  (* So do the runtime functions of Ir_word_extern, called by name. *)
  let word_extern f = match List.assoc_opt f Ir_word_extern.names with
    | Some id -> Option.map (fun (d:Ir.decl) -> id,d) (Ir_eval.compiled_decl p f)
    | None -> None in
  let word_param f i = word_param f i || match word_extern f with
    | Some (_,d) -> i < Iarray.length d.params && is_word (Iarray.get d.params i).ty
    | None -> false in
  let word_result f = word_result f || match word_extern f with
    | Some (_,d) -> is_word d.result
    | None -> false in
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
  (* UInt64 and USize locals that some instruction uses as a word are
     unboxed (int64_u, module U in the header); other positions box them. *)
  let unboxed = Hashtbl.create 64 and join_params = Hashtbl.create 16 in
  let is_unboxed x = Hashtbl.mem unboxed x in
  let arg = function
    | Ir.Var x when is_unboxed x -> Printf.sprintf "(of_word %s)" (var x)
    | Ir.Var x -> var x
    | Irrelevant -> "unit" in
  let word_var x = if is_unboxed x then var x else Printf.sprintf "(to_word %s)" (var x) in
  let warg = function Ir.Var x -> word_var x | Irrelevant -> "#0L" in
  let args sep ys = String.concat sep (List.map arg (Iarray.to_list ys)) in
  let list ys = "[" ^ args "; " ys ^ "]" in
  let call f ys =
    let typed_args leaf = String.concat " " (List.mapi (fun i y ->
      if word_param f i then warg y else if leaf then "(leaf " ^ arg y ^ ")" else arg y) (Iarray.to_list ys)) in
    if direct f then Printf.sprintf "%s m %s" (fname f) (typed_args false)
    else match word_extern f with
    | Some (id,d) when Iarray.length d.params = Iarray.length ys && Iarray.length ys > 0 ->
        Printf.sprintf "Ir_word_extern.%s %s" id (typed_args true)
    | _ ->
      (* Use exactly the interpreter's extern selection and erased arguments.
         Resolve the operation once per generated unit, outside the loop. *)
      let fn : Ir_code.fn = {name=f;symbol=Ir_symbol.intern f;decl=Ir_eval.compiled_decl p f;state=Pending} in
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
        | Some (Ternary (path,_)), [x;y;z] ->
            let slow = constant (Printf.sprintf "(fun a b c -> %s (leaf a) (leaf b) (leaf c))" op) in
            Printf.sprintf "(Fast.%s %s %s %s %s)" path slow (arg x) (arg y) (arg z)
        | _ -> String.concat " " (op :: List.map (fun a -> "(leaf " ^ arg a ^ ")") args) in
      match Ir_code.direct_call ~compiled:l.compiled fn (Iarray.to_array ys) with
      | Unary (_,x) -> primitive "Unary" [x]
      | Binary (_,x,y) -> primitive "Binary" [x;y]
      | Ternary (_,x,y,z) -> primitive "Ternary" [x;y;z]
      | _ -> Printf.sprintf "Ir_eval.call_site m %s %s"
               (constant (Printf.sprintf "Ir_eval.site %S" f)) (list ys) in
  (* Word primitives compiled inline on unboxed operands: exact, as
     64-bit arithmetic wraps and shifts reduce their count modulo 64. *)
  let word_op f ys =
    if f = same_address_op then
      Some (`Bool (Printf.sprintf "(same_address %s %s)" (arg (Iarray.get ys 0)) (arg (Iarray.get ys 1))))
    else
    let all_vars = Iarray.for_all (function Ir.Var _ -> true | Irrelevant -> false) ys in
    match String.index_opt f '.' with
    | Some i when all_vars && (let t = String.sub f 0 i in t = "UInt64" || t = "USize") ->
        let w k = warg (Iarray.get ys k) and n = Iarray.length ys in
        let bin op = if n = 2 then Some (`Word (Printf.sprintf "(%s %s %s)" op (w 0) (w 1))) else None in
        let shift op = if n = 2 then Some (`Word (Printf.sprintf "(%s %s (U.to_int %s land 63))" op (w 0) (w 1))) else None in
        let un op = if n = 1 then Some (`Word (Printf.sprintf "(%s %s)" op (w 0))) else None in
        let narrow mask = if n = 1 then Some (`Value (Printf.sprintf "(of_int (U.to_int %s land %d))" (w 0) mask)) else None in
        let cmp test = if n = 2 then Some (`Bool (Printf.sprintf "(U.unsigned_compare %s %s %s 0)" (w 0) (w 1) test)) else None in
        (match String.sub f (i+1) (String.length f - i - 1) with
         | "add" -> bin "U.add" | "sub" -> bin "U.sub" | "mul" -> bin "U.mul"
         | "land" -> bin "U.logand" | "lor" -> bin "U.logor" | "xor" -> bin "U.logxor"
         | "shiftLeft" -> shift "U.shift_left" | "shiftRight" -> shift "U.shift_right_logical"
         | "complement" -> un "U.lognot" | "neg" -> un "U.neg"
         | "toUSize" | "toUInt64" -> if n = 1 then Some (`Word (w 0)) else None
         | "decEq" -> cmp "=" | "decLt" -> cmp "<" | "decLe" -> cmp "<="
         | "toUInt8" -> narrow 0xff | "toUInt16" -> narrow 0xffff | "toUInt32" -> narrow 0xffff_ffff
         | _ -> None)
    (* Widening a Bool or a small word, always an immediate, to a word. *)
    | Some i when all_vars && Iarray.length ys = 1
                  && List.mem (String.sub f 0 i) ["Bool";"UInt8";"UInt16";"UInt32"] ->
        (match String.sub f (i+1) (String.length f - i - 1) with
         | "toUInt64" | "toUSize" ->
             (match Iarray.get ys 0 with
              | Ir.Var x -> Some (`Word (Printf.sprintf "(U.of_int (to_int %s))" (var x)))
              | Irrelevant -> None)
         | _ -> None)
    | _ -> None in
  (* Which word locals to unbox: word parameters and results of the
     function and of the functions it calls directly, and those used as
     a word by a word primitive, a box, a scalar store or a jump to an
     unboxed join parameter. *)
  let choose_unboxed (d:Ir.decl) =
    Hashtbl.reset unboxed; Hashtbl.reset join_params;
    let typed = Hashtbl.create 64 and joins = Hashtbl.create 16 and used = Hashtbl.create 64 in
    let use = function Ir.Var x -> Hashtbl.replace used x () | Irrelevant -> () in
    let returns_word = word_result d.id in
    Iarray.iteri (fun i (q:Ir.param) ->
      if word_param d.id i then (Hashtbl.replace typed q.x (); use (Ir.Var q.x))) d.params;
    let rec scan (b:Ir.body) = match b with
      | Let (x,t,e,k) ->
          if is_word t then Hashtbl.replace typed x ();
          (match e with
           | Fap (f,ys) when direct f || word_extern f <> None ->
               Iarray.iteri (fun i y -> if word_param f i then use y) ys;
               if word_result f then use (Ir.Var x)
           | Fap (f,ys) when word_op f ys <> None -> Iarray.iter use ys
           | Box (ty,x) when is_word ty -> use (Ir.Var x)
           | _ -> ());
          scan k
      | Join (j,ps,v,k) ->
          Hashtbl.replace joins j ps;
          Iarray.iter (fun (q:Ir.param) -> if is_word q.ty then Hashtbl.replace typed q.x ()) ps;
          scan v; scan k
      | Jump (j,ys) ->
          (match Hashtbl.find_opt joins j with
           | Some ps -> Iarray.iteri (fun i (q:Ir.param) -> if is_word q.ty then use (Iarray.get ys i)) ps
           | None -> ())
      | USet (_,_,y,k) -> use (Ir.Var y); scan k
      | SSet (_,_,_,y,t,k) -> if is_word t then use (Ir.Var y); scan k
      | Set (_,_,_,k) | SetTag (_,_,k) | Inc (_,_,k) | Dec (_,_,k) | Del (_,k) -> scan k
      | Case (_,_,_,alts) -> Iarray.iter (function Ir.Alt (_,k) | Default k -> scan k) alts
      | Ret y -> if returns_word then use y
      | Unreachable -> () in
    scan (Option.get d.code);
    Hashtbl.iter (fun x () -> if Hashtbl.mem used x then Hashtbl.replace unboxed x ()) typed in
  let scalar_ty : Ir.ty -> string = function
    | UInt8 -> "Ir.UInt8" | UInt16 -> "Ir.UInt16" | UInt32 -> "Ir.UInt32" | UInt64 -> "Ir.UInt64"
    | USize -> "Ir.USize" | Float -> "Ir.Float" | Float32 -> "Ir.Float32"
    | t -> failwith ("ir_aot: scalar of type " ^ ty_name t) in
  (* A fresh constructor is a heartbeat (Ir_heartbeat); a reuse is not. *)
  let ctor ~fresh (c:Ir.ctor) ys =
    let n = Iarray.length ys and words = Ir.scalar_words c in
    let alloc = if fresh then "Ir_eval.alloc m; " else "" in
    if c.size = 0 && c.usize = 0 && c.ssize = 0 then constant (Printf.sprintf "of_int %d" c.cidx)
    else if Lean_obj.fits c.cidx n words then
      (* Its variant constructor: allocated inline, fields written as
         the block is made (Ctor_shapes). *)
      let fields = List.mapi (fun i y -> Printf.sprintf "f%d = to_obj %s" i (arg y)) (Iarray.to_list ys)
        @ List.init (words + 1) (Printf.sprintf "r%d = Ctor_shapes.unbox 0L") in
      Printf.sprintf "(%sof_obj (Obj.repr (Ctor_shapes.S%d_%d.T%d { %s })))"
        alloc n (words + 1) c.cidx (String.concat "; " fields)
    else Printf.sprintf "(%smap_ctor %d [|%s|] ~words:%d Fun.id)" alloc c.cidx (args "; " ys) words in
  let expr (t:Ir.ty) = function
    | Ir.Ctor (c,ys) -> ctor ~fresh:true c ys
    | Reuse (_,c,_,ys) -> ctor ~fresh:false c ys
    | Reset _ -> "unit"
    | Proj (i,x) -> Printf.sprintf "(field %s %d)" (var x) i
    | UProj (i,x) -> Printf.sprintf "(scalar %s %d Ir.USize)" (var x) (Ir.scalar_byte_offset i 0)
    | SProj (n,off,x) when t = UInt8 -> Printf.sprintf "(scalar_u8 %s %d)" (var x) (Ir.scalar_byte_offset n off)
    | SProj (n,off,x) -> Printf.sprintf "(scalar %s %d %s)" (var x) (Ir.scalar_byte_offset n off) (scalar_ty t)
    | Fap (f,ys) when word_result f -> Printf.sprintf "(of_word (%s))" (call f ys)
    | Fap (f,ys) ->
        let unboxed_operand = Iarray.exists (function Ir.Var x -> is_unboxed x | _ -> false) ys in
        (match word_op f ys with
         | Some (`Bool b) when unboxed_operand || f = same_address_op -> Printf.sprintf "(of_bool %s)" b
         | Some (`Word w) when unboxed_operand -> Printf.sprintf "(of_word %s)" w
         | Some (`Value v) when unboxed_operand -> v
         | _ -> call f ys)
    | Pap (f,ys) ->
        Printf.sprintf "(Ir_eval.alloc m; closure_of_iarray %s %d [:%s:])"
          (constant (Printf.sprintf "(Named (Ir_symbol.intern %S))" f))
          (Iarray.length (l.decl (l.target f)).params) (args "; " ys)
    | Ap (x,ys) -> Printf.sprintf "(Ir_eval.apply m %s %s)" (var x) (list ys)
    | Box (ty,x) when is_word ty && is_unboxed x -> Printf.sprintf "(box_uint64 (U.to_int64 %s))" (var x)
    | Box (ty,x) when Ir_value.needs_box ty ->
        Printf.sprintf "(box %s %s)" (scalar_ty ty) (var x)
    | Unbox x when Ir_value.needs_box t -> Printf.sprintf "(unbox %s %s)" (scalar_ty t) (var x)
    | Box (_,x) | Unbox x -> var x
    | Num n -> constant (Printf.sprintf "of_z (Z.of_string %S)" (Z.to_string n))
    | Str s -> constant (Printf.sprintf "of_string %S" s)
    | IsShared _ -> constant "of_bool true" in
  let word_expr (t:Ir.ty) (e:Ir.expr) = match e with
    | SProj (n,off,x) -> Printf.sprintf "(word %s %d)" (var x) (Ir.scalar_byte_offset n off)
    | UProj (i,x) -> Printf.sprintf "(word %s %d)" (var x) (Ir.scalar_byte_offset i 0)
    | Unbox x -> Printf.sprintf "(word %s 0)" (var x)
    | Num n when Z.numbits n <= 64 && Z.sign n >= 0 ->
        Printf.sprintf "(U.of_int64 (%LdL))" (Z.to_int64_unsigned n)
    | Fap (f,ys) when word_result f -> Printf.sprintf "(%s)" (call f ys)
    | Fap (f,ys) -> (match word_op f ys with
        | Some (`Word w) -> w
        | _ -> Printf.sprintf "(to_word (%s))" (expr t e))
    | e -> Printf.sprintf "(to_word (%s))" (expr t e) in
  (* A Bool-valued comparison as an OxCaml bool expression, if it is one:
     an unboxed word comparison or a Nat or small-word fast test. *)
  let bool_test t e = match e with
    | Ir.Fap (f,ys) ->
        let unboxed_operand = Iarray.exists (function Ir.Var x -> is_unboxed x | _ -> false) ys in
        (match word_op f ys with
         | Some (`Bool b) when unboxed_operand || f = same_address_op -> Some b
         | _ ->
             let text = expr t e in
             List.find_map (fun p ->
               let prefix = Printf.sprintf "(Fast.%s " p in
               if String.starts_with ~prefix text then
                 Some (Printf.sprintf "(Fast.%s_b %s" p
                         (String.sub text (String.length prefix) (String.length text - String.length prefix)))
               else None) ["eq";"lt";"le"])
    | _ -> None in
  (* The arms of a case on a Bool: true's body, false's body. *)
  let bool_arms alts =
    let arm c = Iarray.find_map (function Ir.Alt (k,b) when k.cidx = c -> Some b | _ -> None) alts
    and default = Iarray.find_map (function Ir.Default b -> Some b | _ -> None) alts in
    let ok = Iarray.for_all (function Ir.Alt (k,_) -> k.cidx = 0 || k.cidx = 1 | Default _ -> true) alts in
    match arm 1, arm 0, default with
    | _ when not ok -> None
    | Some y, Some n, _ -> Some (y,n)
    | Some y, None, Some d -> Some (y,d)
    | None, Some n, Some d -> Some (d,n)
    | _ -> None in
  let rec body ~word name ind (b:Ir.body) =
    let nl = "\n" ^ String.make ind ' ' in
    let body = body ~word name in
    (* fail returns a value; a word result needs its own layout. *)
    let failing call = if word then Printf.sprintf "(let () = %s in #0L)" call else call in
    (* A profiling build (Ir_prof) pops the function's frame before it
       returns or tail-calls. *)
    let leaving text = if profile then Printf.sprintf "(Ir_prof.leave prof_d; %s)" text else text in
    let text = match b with
    | Let (x,t,e,k) when Ir.tail_call x e k -> leaving (if word then word_expr t e else expr t e)
    (* ptrEq: two addresses compared and used for nothing else. *)
    | Let (x1,_,e1,Let (x2,_,e2,Let (x3,t,Fap ("USize.decEq",ys),k)))
      when Iarray.length ys = 2 && Option.is_some (ptr_addr_of e1) && Option.is_some (ptr_addr_of e2)
           && (let y = Iarray.get ys 0 and z = Iarray.get ys 1 in
               (y = Var x1 && z = Var x2) || (y = Var x2 && z = Var x1))
           && not (Ir.occurs x1 k) && not (Ir.occurs x2 k) ->
        let a = Option.get (ptr_addr_of e1) and b = Option.get (ptr_addr_of e2) in
        body ind (Let (x3,t,Fap (same_address_op,[:Ir.Var a; Ir.Var b:]),k))
    (* A comparison cased on at once, the usual shape: branch on the test
       itself, not on the tag of a boxed Bool (x stays bound for any
       later use and is dropped when there is none). *)
    | Let (x,t,e,Case (_,y,_,alts)) when y = x && not (is_unboxed x)
                                        && Option.is_some (bool_test t e) && bool_arms alts <> None ->
        let c = Option.get (bool_test t e) and yes,no = Option.get (bool_arms alts) in
        Printf.sprintf "let c_%d = %s in%slet %s = of_bool c_%d in%s(if c_%d then (%s  %s)%selse (%s  %s))"
          x c nl (var x) x nl x nl (body (ind+2) yes) nl nl (body (ind+2) no)
    | Let (x,t,e,k) when is_unboxed x ->
        Printf.sprintf "let %s = %s in%s%s" (var x) (word_expr t e) nl (body ind k)
    | Let (x,t,e,k) -> Printf.sprintf "let %s = %s in%s%s" (var x) (expr t e) nl (body ind k)
    | Join (j,ps,v,k) ->
        Hashtbl.replace join_params j ps;
        let ps = match Iarray.to_list ps with
          | [] -> "()"
          | ps -> String.concat " " (List.map (fun (q:Ir.param) ->
              if is_unboxed q.x then Printf.sprintf "(%s : int64_u)" (var q.x) else var q.x) ps) in
        Printf.sprintf "let j_%d %s =%s  %s in%s%s" j ps nl (body (ind+2) v) nl (body ind k)
    | Jump (j,ys) -> Printf.sprintf "j_%d %s" j
        (match Hashtbl.find_opt join_params j, Iarray.to_list ys with
         | _,[] -> "()"
         | Some ps,ys -> String.concat " " (List.mapi (fun i y ->
             if is_unboxed (Iarray.get ps i : Ir.param).x then warg y else arg y) ys)
         | None,ys -> String.concat " " (List.map arg ys))
    | Set (x,i,y,k) ->
        Printf.sprintf "set_field %s %d %s;%s%s" (var x) i (arg y) nl (body ind k)
    | SetTag (x,c,k) ->
        Printf.sprintf "set_tag %s %d;%s%s" (var x) c nl (body ind k)
    | USet (x,i,y,k) ->
        Printf.sprintf "set_word %s %d (U.to_int64 %s);%s%s" (var x) (Ir.scalar_byte_offset i 0) (word_var y) nl (body ind k)
    | SSet (x,n,off,y,t,k) when is_word t ->
        Printf.sprintf "set_word %s %d (U.to_int64 %s);%s%s" (var x) (Ir.scalar_byte_offset n off) (word_var y) nl (body ind k)
    | SSet (x,n,off,y,t,k) when t = UInt8 ->
        Printf.sprintf "set_u8 %s %d %s;%s%s" (var x) (Ir.scalar_byte_offset n off) (var y) nl (body ind k)
    | SSet (x,n,off,y,t,k) ->
        Printf.sprintf "set_scalar %s %d %s %s;%s%s" (var x) (Ir.scalar_byte_offset n off) (scalar_ty t) (var y) nl (body ind k)
    | Inc (_,_,k) | Dec (_,_,k) | Del (_,k) -> body ind k
    | Case (_,x,_,alts) ->
        let arms = Iarray.to_list alts |> List.map (function
          | Ir.Alt (c,k) -> Printf.sprintf "%s| %d ->%s  %s" nl c.cidx nl (body (ind+2) k)
          | Default k -> Printf.sprintf "%s| _ ->%s  %s" nl nl (body (ind+2) k)) in
        let total = Iarray.exists (function Ir.Default _ -> true | _ -> false) alts in
        Printf.sprintf "(match tag %s with%s%s)" (arg (Ir.Var x)) (String.concat "" arms)
          (if total then "" else Printf.sprintf "%s| _ -> %s" nl
             (failing (Printf.sprintf "fail \"%%s: missing IR branch\" %S" name)))
    | Ret y -> leaving (if word then warg y else arg y)
    | Unreachable -> failing (Printf.sprintf "fail \"%%s: reached unreachable code\" %S" name) in
    text in
  let params (d:Ir.decl) = match Iarray.to_list d.params with
    | [] -> "()"
    | ps -> String.concat " " (List.map (fun (q:Ir.param) ->
        if is_unboxed q.x then Printf.sprintf "(%s : int64_u)" (var q.x) else var q.x) ps) in
  let definition (d:Ir.decl) =
    choose_unboxed d;
    (* One step per call. Lean IR loops only through calls: a join
       point's body cannot jump to itself (Lean's IR checker, and here
       each join point is a plain `let`), so jumps only go forward and
       charging entries alone still ends any unbounded computation. The
       interpreter charges each instruction; compiled code need not
       match its counts, which only bound the work. *)
    let word = word_result d.id in
    let enter = if not profile then "" else Printf.sprintf "let prof_d = Ir_prof.enter %s in "
      (constant (Printf.sprintf "(Ir_symbol.intern %S).id" d.id)) in
    let generated () = body ~word d.id 2 (Option.get d.code) in
    (* A native port (Native_ports) replaces the body; a checking build
       runs both and compares their results. *)
    let code = match List.find_opt (fun (n,_,_) -> n = d.id) Native_ports.names with
      | Some (_,port,same) when not word && not profile
                                && not (Iarray.exists (fun (q:Ir.param) -> is_unboxed q.x) d.params) ->
          let xs = String.concat " " (List.map (fun (q:Ir.param) -> var q.x) (Iarray.to_list d.params)) in
          let native = Printf.sprintf "Native_ports.%s m %s" port xs in
          if not native_check then native
          else Printf.sprintf "let native = %s in\n  let generated = (%s) in\n  Native_ports.check %S Native_ports.%s m native generated"
                 native (generated ()) d.id same
      | _ -> generated () in
    Printf.sprintf "(* %s *)\n%s (m : Ir_eval.machine) %s : %s =\n  Ir_eval.step m; %s%s\n"
      d.id (ident "f_" d.id) (params d) (if word then "int64_u" else "value")
      enter code in
  let header = "[@@@ocaml.warning \"-26-27-32-33-35-37-39-69\"]\nopen Leanox\nopen Ir_value\n\
    module U = Stdlib_upstream_compatible.Int64_u\n\
    let[@inline] to_word v = U.of_int64 (to_uint64 v)\n\
    let[@inline] of_word w = of_uint64 (U.to_int64 w)\n" in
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
    let passed = List.mapi (fun i x -> if word_param d.id i then Printf.sprintf "(to_word %s)" x else x) xs in
    let run = Printf.sprintf "%s m %s" (fname d.id) (if n = 0 then "()" else String.concat " " passed) in
    Printf.sprintf "  install %S (fun m -> function [%s] -> %s | _ -> fail \"IR arity mismatch for %%s\" %S);\n"
      d.id (String.concat "; " xs) (if word_result d.id then Printf.sprintf "of_word (%s)" run else run) d.id) l.fns in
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
    (if profile then "  Ir_prof.start ();\n" else "") ^
    "  ()\n");
  write dir "aot_run.ml" "(* ir_run, with the compiled functions. *)\nlet () = Leanox.Ir_main.main ~prepare:Aot_values.Aot_root.register ()\n";
  write dir "dune" (Printf.sprintf
    "; Generated by tools/ir_aot --values.\n(library\n (name aot_values)\n (modules (:standard \\ aot_run))\n (flags (:standard -w -a))\n (ocamlopt_flags (:standard %s))\n (libraries leanox zarith stdlib_upstream_compatible))\n\n(executable\n (name aot_run)\n (modules aot_run)\n (libraries aot_values leanox))\n"
    (Option.value ~default:"-O3" (Sys.getenv_opt "AOT_OPT")));
  Printf.printf "%d functions in %d units\n" (List.length l.fns) (List.length l.units)
