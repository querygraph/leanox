(* The kernel bridge. Lean's front end adds each declaration through
   Environment.addDeclCore, whose C++ implementation is Lean's kernel;
   here LeanOx's kernel checks it (Kernel.check_decl).

   Lean's expressions are decoded into kernel terms by the decoder that
   reads .olean files (Decode), here over runtime values, so a constant
   read in place from an .olean region and one the elaborator just built
   decode alike. The constants a declaration refers to are looked up in
   Lean's kernel environment when the checker first asks for one, and
   decoded once per process, by object.

   Inductive types (Ir_inductive) and init_quot build the constants
   Lean's kernel generates. Not yet: Kernel.check/whnf/isDefEq, and
   heartbeat limits.
   Unsafe and partial declarations are added unchecked, as leanox check
   skips them; safe declarations may not refer to them. *)
open Ir_value

module D = Decode.Make (Ir_objects)

(* The Name object behind each decoded name, for lookups in Lean's
   environment. *)
let names : (string,value) Hashtbl.t = Hashtbl.create 4096
let names_lock = Mutex.create ()
let remember n p = Mutex.protect names_lock (fun () -> Hashtbl.replace names n p)
let name_value n = Mutex.protect names_lock (fun () -> Hashtbl.find_opt names n)

(* Each domain decodes into its own arena; ids interleave, so terms
   decoded on different domains never share an id. *)
let stride = 1 lsl 16
let slots = Atomic.make 0
let decoder : D.decoder Domain.DLS.key =
  (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () ->
    let i = Atomic.fetch_and_add slots 1 in
    if i >= stride then fail "kernel bridge: more than %d domains" stride;
    let arena = {(Term.arena ~shared:true) with next = i+1; step = stride} in
    D.decoder ~label:"Lean value" {ctx=();table=Term.Ids.create 4096;on_name=remember} arena)
let here () = (Domain.DLS.get [@alert "-unsafe_multidomain"]) decoder

(* Imported and earlier constants, decoded once, by ConstantInfo object. *)
let constants : (int,Env.decl * D.safety) Hashtbl.t = Hashtbl.create 4096
let constants_lock = Mutex.create ()

let decode_constant ci =
  let k = Ir_objects.key ci in
  match Mutex.protect constants_lock (fun () -> Hashtbl.find_opt constants k) with
  | Some r -> r
  | None ->
      let h = D.header () ci in
      let r = (D.constant (here ()) h).decl,h.safety in
      Mutex.protect constants_lock (fun () -> Hashtbl.replace constants k r);
      r

(* Primitive dependencies must match Lean's Init: the kernel's built-in
   arithmetic and strings are keyed by these names. *)
let required_value = ref None and required_lock = Mutex.create ()
let required () = Mutex.protect required_lock (fun () ->
  match !required_value with
  | Some r -> r
  | None ->
      let reference = Primitive_source.load () in
      let r = Primitive.required_from ~load:(fun () -> reference) Primitive.roots reference in
      required_value := Some r; r)

exception Kernel_error of value

let other msg = obj 12 [|Str msg|]

(* Lean's kernel environment as a kernel Env: constants come from it
   when the checker asks, and a declaration of the given safety may not
   use less safe ones. *)
(* A name the kernel introduces itself (String.ofList for a string
   literal, Nat.succ for a numeral) may be in no expression decoded so
   far; it is built from its components. *)
let lean_name (ctx:context) name =
  match name_value name with
  | Some n -> n
  | None ->
      List.fold_left (fun n s -> ctx.call "Lean.Name.mkStr" [n;Str s])
        unit (String.split_on_char '.' name)

let env_of (ctx:context) kenv (safety:D.safety) block =
  let found = Hashtbl.create 64 in
  let find name =
    match Hashtbl.find_opt found name with
    | Some r -> r
    | None ->
        let r = match Some (lean_name ctx name) with
          | None -> None
          | Some n ->
              match ctx.call "Lean.Kernel.Environment.find?" [kenv;n] with
              | Int _ -> None
              | some ->
                  let d,s = decode_constant (field_of some 0) in
                  (match safety,s with
                   | D.Safe,D.Unsafe | D.Partial,D.Unsafe ->
                       raise (Kernel_error (other ("invalid declaration, it uses unsafe declaration '" ^ name ^ "'")))
                   | D.Safe,D.Partial ->
                       raise (Kernel_error (other ("invalid declaration, safe declaration must not contain partial declaration '" ^ name ^ "'")))
                   | _ -> ());
                  Some d in
        Hashtbl.replace found name r; r in
  {(Env.of_list ~last_id:0 block) with fallback = Some find}

(* Constants being added, as the kernel sees them: after everything in
   Lean's environment (line 0). A mutual block shares one line; the
   quotient constants come one after another, each seeing the last. *)
let decode_new ?(sequential=false) infos =
  List.mapi (fun i ci -> let h = D.header () ci in
             {(D.constant (here ()) h).decl with line = if sequential then i+1 else 1},h.safety) infos

(* What LeanOx's kernel decides about an inductive block, from its types
   and constructors: Recursor.generate, the construction its check
   compares Lean's recursors with. *)
let analyze ctx kenv infos : Ir_inductive.analysis =
  let decoded = decode_new infos in
  let block = List.map fst decoded in
  let main = List.hd block in
  let all = match main.kind with
    | Inductive k -> k.all | _ -> fail "expected an inductive type" in
  let env = env_of ctx kenv (snd (List.hd decoded)) block in
  let c = Type_checker.checker ~fuel:max_int env {main with line=2} in
  let (recursive,reflexive,nested),recs = Recursor.generate c all in
  let r = recs.(0) in
  let elim = if List.length r.params > List.length main.params then Some (List.hd r.params) else None in
  let k = match r.kind with Recursor x -> x.k | _ -> false in
  {elim;k;recursive;reflexive;nested}

(* init_quot: the four constants Lean's kernel builds (quot.cpp), with
   its binder names and kinds, once Eq is in the environment. *)
let quotient (ctx:context) kenv =
  let c = ctx.call in
  let name s = List.fold_left (fun n s -> c "Lean.Name.mkStr" [n;Str s])
      (c "Lean.Name.mkSimple" [Str (List.hd s)]) (List.tl s) in
  (match c "Lean.Kernel.Environment.find?" [kenv;name ["Eq"]] with
   | Int _ -> raise (Kernel_error (other "failed to initialize quot module, environment does not have 'Eq' type"))
   | _ -> ());
  let bv i = c "Lean.mkBVar" [Ir_inductive.nat i] in
  let pi ?(implicit=false) n ty body =
    c "Lean.mkForallEx" [name [n];ty;body;of_int (if implicit then 1 else 0)] in
  let app f args = List.fold_left (fun f a -> c "Lean.mkAppEx" [f;a]) f args in
  let level u = c "Lean.mkLevelParam" [name [u]] in
  let const n us = c "Lean.mkConst" [name n;Ir_inductive.lean_list (List.map level us)] in
  let sort u = c "Lean.mkSort" [level u] and prop = c "Lean.mkSort" [c "Lean.levelZero" []] in
  let quot a r = app (const ["Quot"] ["u"]) [a;r] in
  (* {α : Sort u} → (r : α → α → Prop) → rest *)
  let over_relation ?(r_implicit=false) rest =
    pi ~implicit:true "α" (sort "u")
      (pi ~implicit:r_implicit "r" (pi "a" (bv 0) (pi "a" (bv 1) prop)) rest) in
  let quot_type = over_relation (sort "u") in
  let mk_type = over_relation (pi "a" (bv 1) (quot (bv 2) (bv 1))) in
  let respects =
    pi "a" (bv 3) (pi "b" (bv 4) (pi "a" (app (bv 4) [bv 1;bv 0])
      (app (const ["Eq"] ["v"]) [bv 4;app (bv 3) [bv 2];app (bv 3) [bv 1]]))) in
  let lift_type = over_relation ~r_implicit:true
      (pi ~implicit:true "β" (sort "v")
         (pi "f" (pi "a" (bv 2) (bv 1))
            (pi "a" respects (pi "a" (quot (bv 4) (bv 3)) (bv 3))))) in
  let ind_type = over_relation ~r_implicit:true
      (pi ~implicit:true "β" (pi "a" (quot (bv 1) (bv 0)) prop)
         (pi "mk" (pi "a" (bv 2) (app (bv 1) [app (const ["Quot";"mk"] ["u"]) [bv 3;bv 2;bv 0]]))
            (pi "q" (quot (bv 3) (bv 2)) (app (bv 2) [bv 0])))) in
  List.mapi (fun kind (n,us,ty) ->
    obj 4 [|c "Lean.mkQuotValEx" [name n;Ir_inductive.lean_list (List.map (fun u -> name [u]) us);ty;Ir_inductive.nat kind]|])
    [["Quot"],["u"],quot_type; ["Quot";"mk"],["u"],mk_type;
     ["Quot";"lift"],["u";"v"],lift_type; ["Quot";"ind"],["u"],ind_type]

(* The ConstantInfo values a declaration adds, with what to check. *)
let constants_of ctx kenv decl =
  match tag_of decl with
  | (0|1|2|3) as t -> [obj t [|field_of decl 0|]]
  | 5 -> List.map (fun v -> obj 1 [|v|]) (list_of "mutual definitions" (field_of decl 0))
  | 4 -> quotient ctx kenv
  | 6 ->
      let find n = match ctx.call "Lean.Kernel.Environment.find?" [kenv;n] with
        | Int _ -> None | some -> Some (field_of some 0) in
      Ir_inductive.build ctx ~find decl (analyze ctx kenv)
  | t -> fail "unknown declaration kind %d" t

let constant_name ci = field_of (field_of (field_of ci 0) 0) 0

(* Check the declaration against kenv and add its constants. *)
let add (ctx:context) kenv decl ~check =
  try
    let infos = constants_of ctx kenv decl in
    List.iter (fun ci ->
      match ctx.call "Lean.Kernel.Environment.find?" [kenv;constant_name ci] with
      | Int _ -> ()
      | _ -> raise (Kernel_error (obj 1 [|kenv;constant_name ci|]))) infos;
    if check then begin
      let decoded = decode_new ~sequential:(tag_of decl = 4) infos in
      match decoded with
      | (_,(D.Safe as safety))::_ ->
          let env = env_of ctx kenv safety (List.map fst decoded) in
          List.iter (fun (d,_) ->
            match Kernel.verdict ~required:(required ()) ~fuel:max_int env d with
            | None -> ()
            | Some (_,msg) -> raise (Kernel_error (other msg))) decoded
      | _ -> ()
    end;
    let kenv = List.fold_left (fun k ci ->
      ctx.call "_private.Lean.Environment.0.Lean.Kernel.Environment.add" [k;ci]) kenv infos in
    let kenv = if tag_of decl = 4
      then ctx.call "_private.Lean.Environment.0.Lean.Kernel.Environment.markQuotInit" [kenv] else kenv in
    obj 1 [|kenv|]
  with
  | Kernel_error e -> obj 0 [|e|]
  (* Lean prefixes "(kernel)" to the message. *)
  | Failure msg -> obj 0 [|other msg|]

let elab_add (ctx:context) env decl ~check =
  let kenv = ctx.call "Lean.Environment.toKernelEnv" [env] in
  match add ctx kenv decl ~check with
  | Obj {tag=1;fields=[|kenv|];_} ->
      obj 1 [|ctx.call "_private.Lean.Environment.0.Lean.Environment.updateBaseAfterKernelAdd" [env;kenv]|]
  | r -> r

let resolve name : (context -> value list -> value option) option =
  match name with
  | "_private.Lean.Environment.0.Lean.Environment.addDeclCheck" -> Some (fun ctx -> function
      | [env;_;_;decl;_] -> Some (elab_add ctx env decl ~check:true) | _ -> None)
  | "_private.Lean.Environment.0.Lean.Environment.addDeclWithoutChecking" -> Some (fun ctx -> function
      | [env;decl] -> Some (elab_add ctx env decl ~check:false) | _ -> None)
  | "Lean.Kernel.Environment.addDeclCore" -> Some (fun ctx -> function
      | [kenv;_;_;decl;_] -> Some (add ctx kenv decl ~check:true) | _ -> None)
  | "Lean.Kernel.Environment.addDeclWithoutChecking" -> Some (fun ctx -> function
      | [kenv;decl] -> Some (add ctx kenv decl ~check:false) | _ -> None)
  | _ -> None
