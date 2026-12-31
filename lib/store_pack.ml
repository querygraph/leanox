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

(* Interning tables keyed by plain integers, hashed and compared as
   such rather than by the polymorphic primitives. *)
let[@inline] mix h x = (h * 0x2545F491 + x) land max_int

module Triples = Hashtbl.Make (struct
  type t = int * int * int
  let equal (a,b,c) (x,y,z) = a = x && b = y && c = z
  let hash (a,b,c) = mix (mix (mix 7 a) b) c
end)

module Int_lists = Hashtbl.Make (struct
  type t = int list
  let equal = List.equal Int.equal
  let hash = List.fold_left mix 7
end)

module Int_arrays = Hashtbl.Make (struct
  type t = int array
  let equal a b = Array.length a = Array.length b && Array.for_all2 Int.equal a b
  let hash = Array.fold_left mix 7
end)

module Strings = Hashtbl.Make (String)

(* The tables a store is written into, whichever reader fills them:
   universe parameters, levels and level lists interned, literals in
   order, and terms written at the next id. *)
type builder = {
  params : int Strings.t; param_names : string Dynarray.t;
  levels : buffer; level_ids : int Triples.t;
  lists : int array Dynarray.t; list_ids : int Int_lists.t;
  nats : Z.t Dynarray.t; strs : string Dynarray.t;
  nodes : Ints.t; latest : Ints.t; mutable terms : int;
}

let param_id b s = match Strings.find_opt b.params s with
  | Some i -> i
  | None ->
      let i = Dynarray.length b.param_names in
      Strings.add b.params s i; Dynarray.add_last b.param_names s; i

let level_node b k x y = match Triples.find_opt b.level_ids (k,x,y) with
  | Some i -> i
  | None ->
      let i = b.levels.len / 3 in
      push3 b.levels k x y;
      Triples.add b.level_ids (k,x,y) i; i

let rec level b = function
  | Level.Zero -> 0
  | Succ x -> level_node b succ (level b x) 0
  | Max (x,y) -> let x = level b x in level_node b max x (level b y)
  | Imax (x,y) -> let x = level b x in level_node b imax x (level b y)
  | Param p -> level_node b param (param_id b p) 0

let level_list_of_ids b key =
  match Int_lists.find_opt b.list_ids key with
  | Some i -> i
  | None ->
      let i = Dynarray.length b.lists in
      Dynarray.add_last b.lists (Array.of_list key); Int_lists.add b.list_ids key i; i

let level_list b us = level_list_of_ids b (List.map (level b) us)

let builder () =
  let b = { params = Strings.create 64; param_names = Dynarray.create ();
            levels = buffer (); level_ids = Triples.create 256;
            lists = Dynarray.create (); list_ids = Int_lists.create 256;
            nats = Dynarray.create (); strs = Dynarray.create ();
            nodes = Ints.reserve (width * max_terms); latest = Ints.reserve max_terms; terms = 0 } in
  ignore (level_node b zero 0 0);
  ignore (level_list b []);
  b

let nat b n = Dynarray.add_last b.nats n; Dynarray.length b.nats - 1
let str b s = Dynarray.add_last b.strs s; Dynarray.length b.strs - 1

(* Write a term at the next id and return the id. *)
let[@inline] write b h x y z support line =
  let i = b.terms in
  if i >= max_terms then failwith "Store: too many terms";
  b.terms <- i + 1;
  write_term b.nodes b.latest i h x y z support line;
  i

(* Constants by name, rejecting a repeated one. *)
let constants (ds : 'e Env.declaration iarray) =
  let ids = Hashtbl.create (2 * Iarray.length ds) in
  Iarray.iteri (fun i (d : 'e Env.declaration) ->
    Hashtbl.replace ids d.name i;
    if Hashtbl.length ids = i then failwith ("duplicate declaration " ^ d.name)) ds;
  ids

(* The declarations, their terms already written: [term] gives the id
   of a declaration's term. *)
let[@inline always] finish ?(jobs=1) ~edition b ids ~term (ds : 'e Env.declaration iarray) =
  let count = Iarray.length ds in
  let constant name = Option.value ~default:(-1) (Hashtbl.find_opt ids name) in
  let parent name =
    let i = constant name in
    if i < 0 then -1 else
    match (Iarray.get ds i).kind with
    | Env.Constructor k -> constant k.parent
    | _ -> -1 in
  let scopes = Int_arrays.create 64 and proofs = Dynarray.create () in
  let decls = Array.init count (fun i ->
    let d : 'e Env.declaration = Iarray.get ds i in
    let params = Array.of_list (List.map (param_id b) d.params) in
    let scope = match Int_arrays.find_opt scopes params with
      | Some s -> s
      | None -> let s = Int_arrays.length scopes + 1 in Int_arrays.add scopes params s; s in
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
                   features = k.features }
      | Constructor k ->
          Ctor { parent = constant k.parent; index = k.index; params = k.params; fields = k.fields;
                 annotated = k.annotated }
      | Recursor r ->
          let rules = Array.of_list (List.map (fun (x : 'e Env.reduction_rule) ->
            { ctor = constant x.ctor; fields = x.fields; rhs = term x.rhs }) r.rules) in
          let major = match r.rules with [] -> -1 | x::_ -> parent x.ctor in
          Rec { params = r.params; indices = r.indices; prefix = r.prefix; k = r.k; rules; major;
                all = Array.of_list (List.map constant r.all); motives = r.motives; minors = r.minors }
      | Quotient ->
          Quot (match d.name with
            | "Quot" -> 0 | "Quot.mk" -> 1 | "Quot.lift" -> 2 | _ -> 3) in
    { name = d.name; params; scope; ty; kind = bounded kind; line = d.line; safety = safe }) in
  let terms = b.terms and nodes = b.nodes in
  let cases = cases_of ~jobs nodes decls in
  { edition; nodes; terms; latest = b.latest; levels = Array.init b.levels.len (fun i -> b.levels.data.%(i));
    lists = Dynarray.to_array b.lists; nats = Dynarray.to_array b.nats; strs = Dynarray.to_array b.strs;
    params = Dynarray.to_array b.param_names; decls; order = Array.init count Fun.id; ids;
    files = [||]; home = [||]; spans = [||];
    ops = operations ~jobs edition decls; cases; matchers = matchers_of ~jobs nodes decls cases;
    shapes = shapes_of ~jobs nodes decls; known = known constant;
    proofs = Dynarray.to_array proofs; chunks = chunks terms;
    decode = (fun _ _ _ -> invalid_arg "Store.decode: every proof is a term");
    checked = ignore }

(* The constant whose declaration a literal of kind [k] waits for. An
   export need not declare what only the kernel's own reductions of a
   literal mention. *)
let literal_names k =
  if k = Store.nat then ["Nat"] else if k = Store.str then ["String"]
  else if k = Store.bytes then ["ByteArray"] else []

(* The lines a term's latest line is taken from. *)
let lines ids (ds : 'e Env.declaration iarray) =
  let constant name = Option.value ~default:(-1) (Hashtbl.find_opt ids name) in
  let line i =
    Store.line_word (if i < 0 then max_int else (Iarray.get ds i).line) in
  line,literal_lines literal_names (fun name -> line (constant name))

(* Specialize the recursive walk to each input so an integer link
   needs no indirect calls and a Term.t reuses its cached header. *)
let[@inline always] pack ~edition ~last_id ~id ~node ~flags (ds : 'e Env.declaration iarray) =
  let open Term in
  let ids = constants ds in
  let constant name = Option.value ~default:(-1) (Hashtbl.find_opt ids name) in
  let b = builder () in
  let line,literal = lines ids ds in
  let late k x y z = latest_line b.latest ~line ~literal k x y z in
  let word = op_at b.nodes in
  let seen = Relocation.create last_id in
  let rec term e =
    let key = id e in
    let old = Relocation.find seen key in
    if old >= 0 then old else begin
      let n = match node e with
        | Bound i -> Node.bound i
        | Sort u -> Node.sort (level b u)
        | Const (s,us) -> Node.const (constant s) (level_list b us)
        | App (f,x) -> let f = term f in Node.app word f (term x)
        | Lam (d,x) -> let d = term d in Node.binder word lam d (term x)
        | Pi (d,x) -> let d = term d in Node.binder word pi d (term x)
        | Let (ty,v,x,_) ->
            let ty = term ty in let v = term v in Node.let_ word ty v (term x)
        | Nat n -> Node.nat (nat b n)
        | Str s -> Node.str (str b s)
        | Bytes s -> Node.bytes (str b s)
        | Proj (s,i,x) -> Node.proj word (constant s) i (term x)
        | Local _ -> reject "local constant in a declaration" in
      let h = n.#kind lor flags e n.#flags in
      let i = write b h n.#x n.#y n.#z n.#support (late n.#kind n.#x n.#y n.#z) in
      Relocation.add seen key i; i
    end in
  finish ~edition b ids ~term ds

let of_env (env : Env.t) =
  let flags e _ = (if e.Term.poly then 16 else 0) lor (e.loose lsl range_shift) in
  pack ~edition:env.edition ~flags ~last_id:env.last_id ~id:(fun e -> e.Term.id) ~node:(fun e -> e.Term.node) env.decls

let[@inline always] of_graph ~edition ~last_id ~node ds =
  pack ~edition ~last_id ~node ~id:Fun.id ~flags:(fun _ inferred -> inferred) ds
