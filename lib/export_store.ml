(* Export ids can be sparse, out of order and aliased by metadata.
   Reader validates them and resolves each edge to a dense, one-based
   index here. Only declaration roots and their descendants reach the
   checker, in exactly the same order as when freezing an Env.t. *)
module Graph = struct
  (* Applications and binders have just two links. Keep these records
     inline in pages. Less common nodes retain their full payload,
     including integer operands that have not yet been range checked. *)
  type form = Apply | Lambda | Forall | Other of int Term.shape
  type entry = #(form * int * int)
  type page = entry array
  external alloc : int -> entry -> page = "%makearray_dynamic"
  external get : page -> int -> entry = "%array_safe_get"
  external set : page -> int -> entry -> unit = "%array_safe_set"

  let size = 4096
  type t = { pages : page Dynarray.t; mutable length : int }
  let create () = { pages=Dynarray.create (); length=0 }
  let page t i = Dynarray.get t.pages (i / size)
  let add t entry =
    let i = t.length in
    if i = max_int then failwith "term id space exhausted";
    if i mod size = 0 then Dynarray.add_last t.pages (alloc size entry)
    else set (page t i) (i mod size) entry;
    t.length <- i+1;
    t.length

  let make t = function
    | Term.App (f,x) -> add t #(Apply,f,x)
    | n -> add t #(Other n,0,0)

  let abstraction t kind ty body =
    let form = match kind with Record.Lambda -> Lambda | Forall _ -> Forall in
    add t #(form,ty,body)

  let[@inline always] node t id =
    let i = id-1 in
    let #(form,a,b) = get (page t i) (i mod size) in
    match form with
    | Apply -> Term.App (a,b)
    | Lambda -> Lam (a,b)
    | Forall -> Pi (a,b)
    | Other n -> n
end

(* A syntax check may follow references into other declarations.
   Materialize just those terms in the requesting domain. Retain the
   original names for diagnostics even if a reference does not resolve. *)
type t = { store : Store.t; graph : Graph.t; decls : int Env.declaration iarray }

let store t = t.store

(* Only a graph read keeps the syntax; a one-pass read has none. *)
let syntax t =
  if t.graph.length = 0 && Iarray.length t.decls > 0 then
    invalid_arg "Export_store.syntax: read with ~direct:false";
  let a = Term.arena ~shared:true in
  let terms = Term.Ids.create 256 and decls = Term.Ids.create 64 in
  let rec term id = match Term.Ids.find_opt terms id with
    | Some e -> e
    | None ->
        let e = Term.make a (Term.map_children term (Graph.node t.graph id)) in
        Term.Ids.add terms id e; e in
  let decl i = match Term.Ids.find_opt decls i with
    | Some d -> d
    | None ->
        let d = Env.map_terms term (Iarray.get t.decls i) in
        Term.Ids.add decls i d; d in
  let find name = Option.map decl (Hashtbl.find_opt t.store.ids name) in
  { (Env.of_list ~last_id:0 []) with fallback=Some find },decl

let load ~jobs fill =
  let graph = Graph.create () in
  let declare ~name ~params ~line ty kind =
    { (Env.signature ~name ~params ~line ty) with kind } in
  let ds = Reader.decode ~jobs ~layout:One_based ~make:(Graph.make graph)
    ~abstraction:(Graph.abstraction graph) ~declare fill in
  let decls = Iarray.of_list ds in
  let store = Store_pack.of_graph ~last_id:graph.length ~node:(Graph.node graph) decls in
  {store; graph; decls}

(* One pass: the reader writes each term into the store as it resolves
   it, in file order, where every child precedes its parent, so no
   graph is kept and no second walk orders the terms. Constant and
   projection names are fixed up once every declaration is known, and
   each term's latest line after that. A term that cannot be written
   (an out-of-range operand, which the graph keeps unless a declaration
   reaches it) gives the file back to [load], which keeps the graph and
   freezes only what declarations reach (FASTER, 2026-12-21). *)
exception Unwritable

let one_pass ~jobs fill =
  let b = Store_pack.builder () in
  let word = Store.op_at b.nodes in
  let fixups = Dynarray.create () in
  let put (n : Store_node.t) =
    Store_pack.write b (n.#kind lor n.#flags) n.#x n.#y n.#z n.#support 0 + 1 in
  let named name i = Dynarray.add_last fixups (i - 1,name); i in
  let make shape = try match (shape : int Term.shape) with
    | App (f,x) -> put (Store_node.app word (f-1) (x-1))
    | Bound i -> put (Store_node.bound i)
    | Sort u -> put (Store_node.sort (Store_pack.level b u))
    | Const (name,us) -> named name (put (Store_node.const (-1) (Store_pack.level_list b us)))
    | Let (ty,v,body,_) -> put (Store_node.let_ word (ty-1) (v-1) (body-1))
    | Nat n -> put (Store_node.nat (Store_pack.nat b n))
    | Str s -> put (Store_node.str (Store_pack.str b s))
    | Proj (name,i,x) -> named name (put (Store_node.proj word (-1) i (x-1)))
    | Lam _ | Pi _ | Local _ -> raise Unwritable
    with Failure _ -> raise Unwritable in
  let abstraction kind ty body =
    let k = match kind with Record.Lambda -> Store.lam | Forall _ -> Store.pi in
    put (Store_node.binder word k (ty-1) (body-1)) in
  let declare ~name ~params ~line ty kind =
    { (Env.signature ~name ~params ~line ty) with kind } in
  let ds = Reader.decode ~jobs ~layout:One_based ~make ~abstraction ~declare fill in
  let decls = Iarray.of_list ds in
  let ids = Store_pack.constants decls in
  Dynarray.iter (fun (i,name) ->
    Ints.set b.nodes (Store.width * i + 1)
      (Option.value ~default:(-1) (Hashtbl.find_opt ids name))) fixups;
  let line,nat_line,str_line = Store_pack.lines ids decls in
  for i = 0 to b.terms - 1 do
    let p = Store.width * i in
    let at k = Ints.get b.nodes (p + k) in
    Ints.set b.latest i
      (Store.latest_line b.latest ~line ~nat_line ~str_line (at 0 land 15) (at 1) (at 2) (at 3))
  done;
  let store = Store_pack.finish b ids ~term:(fun e -> e - 1) decls in
  {store; graph = Graph.create (); decls}

let read ~jobs ic = load ~jobs (Record_stream.channel ic)
(* A file can be read twice, so it goes through [one_pass] unless that
   gives it back; LEANOX_DIRECT=0 forces the graph, to compare. *)
let file ?(direct=Sys.getenv_opt "LEANOX_DIRECT" <> Some "0") ~jobs path =
  let read_with f = In_channel.with_open_bin path (fun ic -> f ~jobs (Record_stream.channel ic)) in
  if direct then (try read_with one_pass with Unwritable -> read_with load)
  else read_with load
