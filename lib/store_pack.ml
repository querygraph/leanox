(* Freeze an environment for the parallel checker. Traverse only roots
   that survived elaboration. Children get their final ids before
   their parents, so the layout is independent of the input numbering. *)
open Store

(* Shared term arenas number from one. Map each source id to its
   destination plus one, leaving zero for unseen terms. Reserve address
   space only up to the source high-water mark. Sparse inputs touch
   only the pages they use. Scratch ids and ids outside this range
   remain valid keys and use the ordinary term table. *)
module Relocation = struct
  type t = { dense : Ints.t; other : int Term.Ids.t }

  let create last =
    let size = Stdlib.max 1 (Stdlib.min last max_terms) in
    {dense=Ints.reserve size; other=Term.Ids.create 8}

  let direct t id = id > 0 && id <= Ints.length t.dense

  let find t id =
    if direct t id then Ints.get t.dense (id-1) - 1
    else match Term.Ids.find_opt t.other id with Some i -> i | None -> -1

  let add t id i =
    if direct t id then Ints.set t.dense (id-1) (i+1)
    else Term.Ids.add t.other id i
end

let of_env (env : Env.t) =
  let open Term in
  let count = Iarray.length env.decls in
  let ids = Hashtbl.create (2 * count) in
  Iarray.iteri (fun i (d : Env.decl) -> Hashtbl.replace ids d.name i) env.decls;
  let constant name = Option.value ~default:(-1) (Hashtbl.find_opt ids name) in
  let params = Hashtbl.create 64 and param_names = Dynarray.create () in
  let param_id s = match Hashtbl.find_opt params s with
    | Some i -> i
    | None ->
        let i = Dynarray.length param_names in
        Hashtbl.add params s i; Dynarray.add_last param_names s; i in
  let levels = buffer () and level_ids = Hashtbl.create 256 in
  let level_node k a b = match Hashtbl.find_opt level_ids (k,a,b) with
    | Some i -> i
    | None ->
        let i = levels.len / 3 in
        push3 levels k a b;
        Hashtbl.add level_ids (k,a,b) i; i in
  ignore (level_node zero 0 0);
  let rec level = function
    | Level.Zero -> 0
    | Succ a -> level_node succ (level a) 0
    | Max (a,b) -> let a = level a in level_node max a (level b)
    | Imax (a,b) -> let a = level a in level_node imax a (level b)
    | Param p -> level_node param (param_id p) 0 in
  let lists = Dynarray.create () and list_ids = Hashtbl.create 256 in
  let level_list us =
    let key = List.map level us in
    match Hashtbl.find_opt list_ids key with
    | Some i -> i
    | None ->
        let i = Dynarray.length lists in
        Dynarray.add_last lists (Array.of_list key); Hashtbl.add list_ids key i; i in
  ignore (level_list []);
  let nats = Dynarray.create () and strs = Dynarray.create () in
  let nodes = Ints.reserve (width * max_terms) and latest = Ints.reserve max_terms in
  let terms = ref 0 in
  let line i =
    if i < 0 then 0x3FFFFFFF else Stdlib.min (Iarray.get env.decls i).line 0x3FFFFFFF in
  let nat_line = line (constant "Nat") and str_line = line (constant "String") in
  let late k a b c = latest_line latest ~line ~nat_line ~str_line k a b c in
  let seen = Relocation.create env.last_id in
  let support i = op_at nodes i 4 in
  let rec term (e : Term.t) =
    let old = Relocation.find seen e.id in
    if old >= 0 then old else begin
      let k,a,b,c,m = match e.node with
        | Bound i -> bound,i,0,0,(if i >= 30 then beyond else 1 lsl i)
        | Sort u -> sort,level u,0,0,0
        | Const (s,us) -> const,constant s,level_list us,0,0
        | App (f,x) ->
            let f = term f in let x = term x in
            (* The third word of an application is its spine length. *)
            let len = if kind_at nodes f = app then op_at nodes f 3 + 1 else 1 in
            app,f,x,len,support f lor support x
        | Lam (d,body) ->
            let d = term d in let body = term body in
            lam,d,body,0,support d lor under (support body)
        | Pi (d,body) ->
            let d = term d in let body = term body in
            pi,d,body,0,support d lor under (support body)
        | Let (ty,v,body) ->
            let ty = term ty in let v = term v in let body = term body in
            let_,ty,v,body,support ty lor support v lor under (support body)
        | Nat n -> Dynarray.add_last nats n; nat,Dynarray.length nats - 1,0,0,0
        | Str s -> Dynarray.add_last strs s; str,Dynarray.length strs - 1,0,0,0
        | Proj (s,i,x) -> let x = term x in proj,constant s,i,x,support x
        | Local _ -> failwith "local constant in a declaration" in
      let i = !terms in
      if i >= max_terms then failwith "Store: too many terms";
      incr terms;
      let h = k lor (if e.poly then 16 else 0) lor (e.loose lsl range_shift) in
      write_term nodes latest i h a b c m (late k a b c);
      Relocation.add seen e.id i; i
    end in
  let scopes = Hashtbl.create 64 and proofs = Dynarray.create () in
  let decls = Array.init count (fun i ->
    let d : Env.decl = Iarray.get env.decls i in
    let params = Array.of_list (List.map param_id d.params) in
    let scope = match Hashtbl.find_opt scopes params with
      | Some s -> s
      | None -> let s = Hashtbl.length scopes + 1 in Hashtbl.add scopes params s; s in
    let ty = term d.ty in
    let kind = match d.kind with
      | Env.Axiom -> Axiom
      | Definition (rank,v) -> Defn { value = term v; rank }
      | Theorem v ->
          let root = term v in
          Dynarray.add_last proofs { source = -1; root; size = abs (root - ty) };
          Thm (Dynarray.length proofs - 1)
      | Opaque v -> Opaque (term v)
      | Inductive k ->
          Induct { params = k.params; indices = k.indices; recursive = k.recursive;
                   ctors = Array.of_list (List.map constant k.ctors);
                   all = Array.of_list (List.map constant k.all); nested = k.nested;
                   reflexive = k.reflexive }
      | Constructor k ->
          Ctor { parent = constant k.parent; index = k.index; params = k.params; fields = k.fields }
      | Recursor r ->
          let rules = Array.of_list (List.map (fun (x : Env.rule) ->
            { ctor = constant x.ctor; fields = x.fields; rhs = term x.rhs }) r.rules) in
          let major = match r.rules with
            | [] -> -1
            | x::_ ->
                (match Env.Names.find_opt x.ctor env.names with
                 | Some { kind = Constructor k; _ } -> constant k.parent
                 | _ -> -1) in
          Rec { params = r.params; indices = r.indices; prefix = r.prefix; k = r.k; rules; major;
                all = Array.of_list (List.map constant r.all); motives = r.motives; minors = r.minors }
      | Quotient ->
          Quot (match d.name with
            | "Quot" -> 0 | "Quot.mk" -> 1 | "Quot.lift" -> 2 | _ -> 3) in
    { name = d.name; params; scope; ty; kind; line = d.line; safety = safe }) in
  let terms = !terms in
  let cases = cases_of nodes decls in
  { nodes; terms; latest; levels = Array.init levels.len (fun i -> levels.data.%(i));
    lists = Dynarray.to_array lists; nats = Dynarray.to_array nats; strs = Dynarray.to_array strs;
    params = Dynarray.to_array param_names; decls; order = Array.init count Fun.id; ids;
    ops = operations decls; cases; matchers = matchers_of nodes decls cases; known = known constant;
    proofs = Dynarray.to_array proofs; chunks = chunks terms;
    decode = (fun _ _ _ -> invalid_arg "Store.decode: every proof is a term");
    checked = ignore }
