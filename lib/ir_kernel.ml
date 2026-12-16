(* The kernel bridge. Lean's front end adds each declaration through
   Environment.addDeclCore, whose C++ implementation is Lean's kernel;
   here LeanOx's kernel checks it (Kernel.check_decl).

   Lean's expressions are decoded into kernel terms by the decoder that
   reads .olean files (Decode), here over runtime values, so a constant
   read in place from an .olean region and one the elaborator just built
   decode alike. The constants a declaration refers to are looked up in
   Lean's kernel environment when the checker first asks for one, and
   decoded once per domain, by object.

   Inductive types (Ir_inductive) and init_quot build the constants
   Lean's kernel generates. Ir_kernel_query handles the three
   read-only queries. Ir_kernel_scope owns declaration budgets.
   Ir_kernel_decl handles signatures, bodies and mutual definitions. *)
open Ir_value

open Ir_kernel_env

(* Primitive dependencies must match Lean's Init: the kernel's built-in
   arithmetic and strings are keyed by these names. *)
let required_value = Atomic.make None
let required_lock = Mutex.create ()

let required () =
  match Atomic.get required_value with
  | Some r -> r
  | None -> Mutex.protect required_lock (fun () ->
      match Atomic.get required_value with
      | Some r -> r
      | None ->
          let reference = Primitive_source.load () in
          let r = Primitive.required_from ~load:(fun () -> reference) Primitive.roots reference in
          Atomic.set required_value (Some r);
          r)

(* Constants being added, as the kernel sees them: after everything in
   Lean's environment (line 0). A mutual block shares one line; the
   quotient constants come one after another, each seeing the last. *)
let decode_new ?(sequential=false) infos =
  List.mapi (fun i ci ->
    let h = D.header () ci in
    let line = if sequential then i+1 else 1 in
    D.kernel_decl ~line (here ()) h,h.safety) infos

(* What LeanOx's kernel decides about an inductive block, from its types
   and constructors: Recursor.generate, the construction its check
   compares Lean's recursors with. *)
let analyze ctx kenv check infos : Ir_inductive.analysis =
  let decoded = decode_new infos in
  let block = List.map fst decoded in
  let main = List.hd block in
  let all = match main.kind with
    | Inductive k -> k.all | _ -> fail "expected an inductive type" in
  let safety = snd (List.hd decoded) in
  let env = env_of ~block ctx kenv safety in
  let (recursive,reflexive,nested),recs =
    try Ir_kernel_scope.with_checker check env {main with line=2} (fun c ->
      Recursor.generate ~positive:(safety <> D.Unsafe) c all)
    with Failure _ as error -> Ir_inductive_error.reject ctx kenv infos error in
  let r = recs.(0) in
  let elim = if List.length r.params > List.length main.params then Some (List.hd r.params) else None in
  let k = match r.kind with Recursor x -> x.k | _ -> false in
  {elim;k;recursive;reflexive;nested}

(* init_quot: the four constants Lean's kernel builds (quot.cpp), with
   its binder names and kinds, once Eq is in the environment. *)
let quotient (ctx:context) kenv =
  let c = ctx.call in
  let name s = List.fold_left (fun n s -> c "Lean.Name.mkStr" [n;of_string s])
      (c "Lean.Name.mkSimple" [of_string (List.hd s)]) (List.tl s) in
  let eq = name ["Eq"] in
  if is_num (c "Lean.Kernel.Environment.find?" [kenv;eq]) then
    Error.unknown_constant kenv eq;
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
let constants_of ctx kenv check decl =
  match tag decl with
  | (0|1|2|3) as t -> [obj t [|field_of decl 0|]]
  | 5 -> List.map (fun v -> obj 1 [|v|]) (list_of "mutual definitions" (field_of decl 0))
  | 4 -> quotient ctx kenv
  | 6 ->
      let find n = to_option (ctx.call "Lean.Kernel.Environment.find?" [kenv;n]) in
      Ir_inductive.build ctx ~find decl (analyze ctx kenv check)
  | t -> fail "unknown declaration kind %d" t

let check_block ctx kenv check decl infos =
  let decoded = decode_new ~sequential:(tag decl = 4) infos in
  match decoded with
  | (_,safety)::_ ->
      let env = env_of ~block:(List.map fst decoded) ctx kenv safety in
      (* Unsafe families allow negative occurrences. Field types,
         constructor results and generated recursors still check. *)
      let positive = safety <> D.Unsafe in
      let required = required () in
      List.iter (fun (d,_) ->
        match Ir_kernel_scope.with_checker check env d (Kernel.verdict_with ~positive ~required) with
        | None -> ()
        | Some ({kind=(Inductive _ | Constructor _);_},msg) ->
            Ir_inductive_error.reject ctx kenv infos (Failure msg)
        | Some (_,msg) -> Error.fail msg) decoded
  | [] -> fail "empty inductive block"

let add (ctx:context) kenv decl ~check =
  Error.except (fun () ->
    (* Replay encounters one quotDecl per quotient constant. Only the
       kernel's completed package flag authorizes the no-op. A user
       declaration named Quot must still fail the ordinary checks. *)
    if tag decl = 4 &&
       to_bool (ctx.call "_private.Lean.Environment.0.Lean.Kernel.Environment.isQuotInit" [kenv])
    then kenv else
    let infos = constants_of ctx kenv check decl in
    match tag decl with
    | (4|6) as kind ->
        (* Lean always constructs and validates the inductive and
           quotient packages, even for addDeclWithoutChecking. *)
        Ir_kernel_decl.check_names ctx kenv infos;
        Ir_kernel_scope.check_interrupt check;
        check_block ctx kenv check decl infos;
        let kenv = List.fold_left (Ir_kernel_decl.insert ctx) kenv infos in
        if kind = 4 then ctx.call "_private.Lean.Environment.0.Lean.Kernel.Environment.markQuotInit" [kenv]
        else kenv
    | _ -> Ir_kernel_decl.add ctx kenv ~check ~required decl infos)

let elab_add (ctx:context) env decl ~check =
  let kenv = ctx.call "Lean.Environment.toKernelEnv" [env] in
  (* Except: error (tag 0) or ok (tag 1). *)
  let r = add ctx kenv decl ~check in
  if tag r = 1 then
    obj 1 [|ctx.call "_private.Lean.Environment.0.Lean.Environment.updateBaseAfterKernelAdd" [env;field r 0]|]
  else r

let resolve name : (context -> value list -> value option) option =
  let checked add = Some (fun ctx -> function
    | [env;limit;depth;decl;token] ->
        Some (add ctx env decl ~check:(Ir_kernel_scope.checked limit depth token))
    | _ -> None) in
  let unchecked add = Some (fun ctx -> function
    | [env;decl] -> Some (add ctx env decl ~check:Ir_kernel_scope.Unchecked)
    | _ -> None) in
  match name with
  | "_private.Lean.Environment.0.Lean.Environment.addDeclCheck" -> checked elab_add
  | "_private.Lean.Environment.0.Lean.Environment.addDeclWithoutChecking" -> unchecked elab_add
  | "Lean.Kernel.Environment.addDeclCore" -> checked add
  | "Lean.Kernel.Environment.addDeclWithoutChecking" -> unchecked add
  | _ -> Ir_kernel_query.resolve name
