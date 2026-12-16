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

module Node = Store_node

(* [failwith] returns a boxed value. Eliminate its impossible result
   where the surrounding match produces an unboxed node. *)
type empty = |
let reject msg : Node.t = match (failwith msg : empty) with _ -> .

(* Specialize the recursive walk to each input so an integer link
   needs no indirect calls and a Term.t reuses its cached header. *)
let[@inline always] pack ~last_id ~id ~node ~flags (ds : 'e Env.declaration iarray) =
  let open Term in
  let count = Iarray.length ds in
  let ids = Hashtbl.create (2 * count) in
  Iarray.iteri (fun i (d : 'e Env.declaration) ->
    if Hashtbl.mem ids d.name then failwith ("duplicate declaration " ^ d.name);
    Hashtbl.add ids d.name i) ds;
  let constant name = Option.value ~default:(-1) (Hashtbl.find_opt ids name) in
  let parent name =
    let i = constant name in
    if i < 0 then -1 else
    match (Iarray.get ds i).kind with
    | Env.Constructor k -> constant k.parent
    | _ -> -1 in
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
  let line i =
    if i < 0 then 0x3FFFFFFF else Stdlib.min (Iarray.get ds i).line 0x3FFFFFFF in
  let nat_line = line (constant "Nat") and str_line = line (constant "String") in
  let late k a b c = latest_line latest ~line ~nat_line ~str_line k a b c in
  let word = op_at nodes and terms = ref 0 in
  let seen = Relocation.create last_id in
  let rec term e =
    let key = id e in
    let old = Relocation.find seen key in
    if old >= 0 then old else begin
      let n = match node e with
        | Bound i -> Node.bound i
        | Sort u -> Node.sort (level u)
        | Const (s,us) -> Node.const (constant s) (level_list us)
        | App (f,x) -> let f = term f in Node.app word f (term x)
        | Lam (d,b) -> let d = term d in Node.binder word lam d (term b)
        | Pi (d,b) -> let d = term d in Node.binder word pi d (term b)
        | Let (ty,v,b,_) ->
            let ty = term ty in let v = term v in Node.let_ word ty v (term b)
        | Nat n -> Dynarray.add_last nats n; Node.nat (Dynarray.length nats - 1)
        | Str s -> Dynarray.add_last strs s; Node.str (Dynarray.length strs - 1)
        | Proj (s,i,x) -> Node.proj word (constant s) i (term x)
        | Local _ -> reject "local constant in a declaration" in
      let i = !terms in
      if i >= max_terms then failwith "Store: too many terms";
      incr terms;
      let h = n.#kind lor flags e n.#flags in
      let last = late n.#kind n.#x n.#y n.#z in
      write_term nodes latest i h n.#x n.#y n.#z n.#support last;
      Relocation.add seen key i; i
    end in
  let scopes = Hashtbl.create 64 and proofs = Dynarray.create () in
  let decls = Array.init count (fun i ->
    let d : 'e Env.declaration = Iarray.get ds i in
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
          let rules = Array.of_list (List.map (fun (x : 'e Env.reduction_rule) ->
            { ctor = constant x.ctor; fields = x.fields; rhs = term x.rhs }) r.rules) in
          let major = match r.rules with [] -> -1 | x::_ -> parent x.ctor in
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

let of_env (env : Env.t) =
  let flags e _ = (if e.Term.poly then 16 else 0) lor (e.loose lsl range_shift) in
  pack ~flags ~last_id:env.last_id ~id:(fun e -> e.Term.id) ~node:(fun e -> e.Term.node) env.decls

let[@inline always] of_graph ~last_id ~node ds =
  pack ~last_id ~node ~id:Fun.id ~flags:(fun _ inferred -> inferred) ds
