(* Presentation data for a single Lean.Kernel query. Lean's kernel
   sees through mdata, but the caller can observe it on a returned
   expression. Give the occurrence its own id and keep the same node,
   so an annotation on one use never decorates a shared sibling. *)
open Ir_value
open Term
module D = Ir_kernel_env.D

type t = {
  binders : value Ids.t;
  fvars : value Ids.t;
  defs : Term.t Ids.t;
  metadata : value list Ids.t;
}

let create () = {binders=Ids.create 32;fvars=Ids.create 16;
                 defs=Ids.create 16;metadata=Ids.create 16}

let copy table origin t =
  Option.iter (Ids.add table t.id) (Ids.find_opt table origin.id)

let marks s t = Option.value ~default:[] (Ids.find_opt s.metadata t.id)

let wrap s arena data t =
  let marked = allocate arena t.node in
  copy s.binders t marked;
  copy s.fvars t marked;
  copy s.defs t marked;
  Ids.add s.metadata marked.id (data @ marks s t);
  marked

let hooks s : Term.syntax =
  let annotate arena old result =
    match marks s old with
    | [] -> result
    | data -> wrap s arena data result in
  {inherit_binder=copy s.binders;annotate}

let decoder s names arena ?local ~label () =
  let on_binder t source = Ids.add s.binders t.id source in
  let on_metadata data = wrap s arena [data] in
  D.decoder ?local ~on_binder ~on_metadata ~label names arena

let source table t =
  match Ids.find_opt table t.id with
  | Some p -> p
  | None -> fail "missing query syntax for %s" (show t)

(* Rebuild Lean's cached hashes and flags with the standard constructors.
   A shared result subterm is built only once. *)
let encode s (ctx:context) name ~whnf root =
  let call = ctx.call in
  let rec level = function
    | Level.Zero -> call "Lean.levelZero" []
    | Param n -> call "Lean.mkLevelParam" [name n]
    | Succ u -> call "Lean.mkLevelSucc" [level u]
    | Max (u,v) -> call "Lean.mkLevelMax" [level u;level v]
    | Imax (u,v) -> call "Lean.mkLevelIMax" [level u;level v] in
  let memo = Ids.create 32 in
  let rec expr e =
    match Ids.find_opt memo e.id with
    | Some v -> v
    | None ->
        let v = List.fold_right (fun data body ->
          call "Lean.mkMDataEx" [data;body]) (marks s e) (build e) in
        Ids.add memo e.id v; v
  and build e =
    match e.node with
    | Bound i -> call "Lean.mkBVar" [of_int i]
    | Local _ -> call "Lean.mkFVar" [source s.fvars e]
    | Sort u -> call "Lean.mkSort" [level u]
    | Const (s,us) -> call "Lean.mkConst" [name s;to_list (List.map level us)]
    | App (f,x) -> call "Lean.mkAppEx" [expr f;expr x]
    | Pi (d,b) -> Ir_expr.binding ctx ~lambda:false (source s.binders e) (expr d) (expr b)
    | Lam (d,b) -> Ir_expr.binding ctx ~lambda:true (source s.binders e) (expr d) (expr b)
    | Let (d,v,b,_) -> Ir_expr.rebuild_let ctx (source s.binders e) (expr d) (expr v) (expr b)
    | Nat n -> call "Lean.mkLitEx" [obj 0 [|of_z n|]]
    | Str s -> call "Lean.mkLitEx" [obj 1 [|of_string s|]]
    | Bytes _ -> failwith "a byte array literal needs Lean 4.38"
    | Proj (s,i,x) -> call "Lean.mkProjEx" [name s;of_int i;expr x] in
  (* Weak-head reduction consumes annotations at the head. A type
     returned by inference may itself be annotated. *)
  if whnf then build root else expr root
