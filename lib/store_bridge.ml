(* Declarations of a Store as terms, produced when asked for. The
   substitution checker still verifies inductive blocks and quotients,
   and reads the environment only through Env.find. This gives it an
   environment that converts a declaration the first time it is named,
   so checking a block materializes what the block mentions and no more.
   A bridge belongs to one domain. *)
module S = Store

type t = {
  store : S.t;
  proofs : S.arena;              (* the proofs asked for, for the bridge's life *)
  arena : Term.arena;
  terms : Term.t Term.Ids.t;
  levels : (int,Level.t) Hashtbl.t;
  decls : (int,Env.decl option) Hashtbl.t;
  mutable env : Env.t;
}

let rec level b l : Level.t =
  if l = 0 then Zero else
  match Hashtbl.find_opt b.levels l with
  | Some u -> u
  | None ->
      let word = S.level_at b.store b.proofs l in
      let k = word 0 and x = word 1 and y = word 2 in
      let u : Level.t =
        if k = S.succ then Succ (level b x)
        else if k = S.max then Max (level b x,level b y)
        else if k = S.imax then Imax (level b x,level b y)
        else if k = S.param then Param (S.param_at b.store b.proofs x)
        else Zero in
      Hashtbl.add b.levels l u; u

let name b c = if c < 0 then failwith "unknown constant" else b.store.decls.(c).name

let rec term b t =
  match Term.Ids.find_opt b.terms t with
  | Some e -> e
  | None ->
      let node i = Ints.get b.store.nodes (S.width*t+i) in
      let k = node 0 land 15 in
      let n : Term.node =
        if k = S.bound then Bound (node 1)
        else if k = S.sort then Sort (level b (node 1))
        else if k = S.const then
          Const (name b (node 1),List.map (level b) (Array.to_list (S.list_at b.store b.proofs (node 2))))
        else if k = S.app then let f = term b (node 1) in App (f,term b (node 2))
        else if k = S.lam then let d = term b (node 1) in Lam (d,term b (node 2))
        else if k = S.pi then let d = term b (node 1) in Pi (d,term b (node 2))
        else if k = S.let_ then
          let ty = term b (node 1) in let v = term b (node 2) in Let (ty,v,term b (node 3),false)
        else if k = S.nat then Nat (S.nat_at b.store b.proofs (node 1))
        else if k = S.str then Str (S.str_at b.store b.proofs (node 1))
        else if k = S.bytes then Bytes (S.str_at b.store b.proofs (node 1))
        else Proj (name b (node 1),node 2,term b (node 3)) in
      let e = Term.make b.arena n in
      Term.Ids.add b.terms t e; e

let decl b c =
  match Hashtbl.find_opt b.decls c with
  | Some d -> d
  | None ->
      let d = b.store.decls.(c) in
      let names xs = List.map (name b) (Array.to_list xs) in
      let kind : Env.kind option = match d.kind with
        | S.Unusable _ -> None
        | Axiom -> Some Axiom
        | Defn { value; rank } -> Some (Definition (rank,term b value))
        | Thm p -> Some (Theorem (term b (S.proof b.store b.proofs p)))
        | Opaque v -> Some (Opaque (term b v))
        | Induct k ->
            Some (Inductive { params = k.params; indices = k.indices; ctors = names k.ctors;
                              recursive = k.recursive; all = names k.all; nested = k.nested;
                              features = k.features })
        | Ctor k ->
            Some (Constructor { parent = name b k.parent; index = k.index; params = k.params;
                                fields = k.fields })
        | Rec r ->
            Some (Recursor { params = r.params; indices = r.indices; prefix = r.prefix; k = r.k;
                             all = names r.all; motives = r.motives; minors = r.minors;
                             rules = List.map (fun (x : S.rule) ->
                               { Env.ctor = name b x.ctor; fields = x.fields; rhs = term b x.rhs })
                               (Array.to_list r.rules) })
        | Quot _ -> Some Quotient in
      let result = Option.map (fun kind ->
        { Env.name = d.name; params = List.map (fun p -> b.store.params.(p)) (Array.to_list d.params);
          binders = []; labels = []; domains = []; body_binders = []; synth_order = [];
          ty = term b d.ty; kind; line = d.line }) kind in
      Hashtbl.add b.decls c result; result

let create store =
  let b = { store; proofs = S.arena (); arena = Term.arena ~shared:true; terms = Term.Ids.create 1024;
            levels = Hashtbl.create 64; decls = Hashtbl.create 256;
            env = Env.of_list ~edition:store.S.edition ~last_id:0 [] } in
  b.env <- { b.env with fallback = Some (fun s ->
    match Hashtbl.find_opt store.S.ids s with
    | Some c -> decl b c
    | None -> None) };
  b
