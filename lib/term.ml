(* Lean src/Lean/Expr.lean and src/kernel/{instantiate,abstract}.cpp.
   The shared input DAG has positive ids. Each checker owns a disjoint
   scratch arena with negative ids. No scratch node escapes a check. *)
type t = { id : int; loose : int; top : int; poly : bool; node : node }
and node = t shape
and 'a shape =
  | Bound of int | Local of int * 'a or_null | Sort of Level.t
  | Const of string * Level.t list | Nat of Z.t | Str of string | Bytes of string
  | App of 'a * 'a | Pi of 'a * 'a | Lam of 'a * 'a | Let of 'a * 'a * 'a * bool
  | Proj of string * int * 'a

(* On integers: the polymorphic one is a call to the runtime. *)
let max = Int.max

(* Scratch terms are interned by immediate children. Comparing subtrees
   recursively would revisit shared nodes once per path. *)
module Node_key = struct
  type t = node
  let equal a b = match a,b with
    | Bound i,Bound j | Local (i,_),Local (j,_) -> i = j
    | Sort l,Sort r -> Level.same l r
    | Const (s,u),Const (t,v) -> (s == t || String.equal s t) && (u == v || List.equal Level.same u v)
    | Nat m,Nat n -> Z.equal m n
    | Str s,Str t | Bytes s,Bytes t -> String.equal s t
    | App (f,x),App (g,y) | Pi (f,x),Pi (g,y) | Lam (f,x),Lam (g,y) ->
        f == g && x == y
    | Proj (s,i,x),Proj (t,j,y) -> x == y && i = j && s = t
    | Let (d,v,b,m),Let (e,w,c,n) -> m=n && d == e && v == w && b == c
    | _ -> false
  let hash = function
    | App (f,x) -> f.id * 65599 + x.id
    | Pi (f,x) -> f.id * 101 + x.id
    | Lam (f,x) -> f.id * 31 + x.id
    | Let (t,v,b,_) -> t.id * 19 + v.id * 53 + b.id
    | Proj (_,i,x) -> i * 37 + x.id
    | Local (i,_) -> i
    | n -> Hashtbl.hash n
end

module Pairs = Pair_memo

module Ids = Hashtbl.Make(struct
  type t = int
  let equal (a:int) b = a = b
  let hash i = i
end)

(* The scratch interning set is an open-addressing table of the terms
   themselves. A lookup allocates nothing, and a worker empties and
   reuses one table for every declaration it checks. *)
type arena = {
  mutable next : int; step : int; mutable locals : int;
  mutable slots : t array; mutable used : int;
  syntax : syntax option;
}
(* A query returning syntax keeps presentation data outside kernel terms.
   Inference inherits binders. Substitution also retains annotations. *)
and syntax = {
  inherit_binder : t -> t -> unit;
  annotate : arena -> t -> t -> t;
  result_type : arena -> t -> t;
}
let vacant = { id = 0; loose = 0; top = 0; poly = false; node = Bound (-1) }
let small_table = 256
let arena ~shared =
  { next = 0; step = if shared then 1 else -1; locals = 0;
    slots = Array.make (if shared then 1 else small_table) vacant; used = 0;
    syntax = None }

(* Workers publish positive ids in disjoint strides. The interning table
   stays local to a command and requires unique local binder numbers. *)
let command_arena ~intern ~next ~step =
  { (arena ~shared:(not intern)) with next; step }

(* Forget every scratch term. Ids restart, so nothing built before the
   call may be used after it. A table that grew large is dropped. *)
let recycle a =
  if a.step > 0 then invalid_arg "recycle: shared arena";
  a.next <- 0; a.locals <- 0;
  if a.used > 0 then begin
    if Array.length a.slots > 1 lsl 14 then a.slots <- Array.make small_table vacant
    else Array.fill a.slots 0 (Array.length a.slots) vacant;
    a.used <- 0
  end

let spread h =
  let h = h * 0x9E3779B97F4A7C1 in
  h lxor (h lsr 29)

let allocate a node =
  if a.step > 0 && a.next > max_int - a.step then failwith "term id space exhausted";
  a.next <- a.next + a.step;
  let #(loose, top, poly) = match node with
    | Bound i -> #(i+1, 0, false)
    | Local (i,_) -> #(0, i, false)
    | Sort _ | Const (_, _::_) -> #(0, 0, true)
    | Const _ | Nat _ | Str _ | Bytes _ -> #(0, 0, false)
    | Proj (_,_,x) -> #(x.loose, x.top, x.poly)
    | App (x,y) -> #(max x.loose y.loose, max x.top y.top, x.poly || y.poly)
    | Pi (x,y) | Lam (x,y) ->
        #(max x.loose (y.loose-1), max x.top y.top, x.poly || y.poly)
    | Let (x,v,y,_) ->
        #(max v.loose (max x.loose (y.loose-1)), max v.top (max x.top y.top),
          x.poly || y.poly || v.poly)
  in
  { id = a.next; node; loose; top; poly }

let grow a =
  let old = a.slots in
  let slots = Array.make (2 * Array.length old) vacant in
  let mask = Array.length slots - 1 in
  Array.iter (fun t ->
    if t != vacant then begin
      let i = ref (spread (Node_key.hash t.node) land mask) in
      while Array.unsafe_get slots !i != vacant do i := (!i + 1) land mask done;
      Array.unsafe_set slots !i t
    end) old;
  a.slots <- slots

let[@inline] intern allocate a node =
  if Array.length a.slots=1 then allocate a node else begin
    let slots = a.slots in
    let mask = Array.length slots - 1 in
    let i = ref (spread (Node_key.hash node) land mask) and found = ref vacant in
    while
      let t = Array.unsafe_get slots !i in
      if t == vacant then false
      else if Node_key.equal t.node node then (found := t; false)
      else (i := (!i + 1) land mask; true)
    do () done;
    if !found != vacant then !found else begin
      let t = allocate a node in
      Array.unsafe_set slots !i t;
      a.used <- a.used + 1;
      if 2 * a.used > mask then grow a;
      t
    end
  end

let make a node = intern allocate a node

(* Two binders with identical kernel children may have different names or
   implicit arguments. Keep those identities distinct when exporting syntax. *)
let rebind a source node =
  match a.syntax with
  | None -> make a node
  | Some syntax ->
      let t = allocate a node in
      syntax.inherit_binder source t;
      t

let[@inline] preserve a old result =
  match a.syntax with
  | None -> result
  | Some s -> if old == result then result else s.annotate a old result

(* A query may reduce an expression with a free variable absent from
   its local context. Such a variable is neutral, but asking for its
   type must fail. Typed locals still store the type pointer directly. *)
let local a ty =
  a.locals <- a.locals + 1;
  make a (Local (a.locals, ty))

let fresh a ty = local a (This ty)
let unbound a = local a Null

let apps a = List.fold_left (fun fn arg -> make a (App (fn,arg)))
let spine e =
  let rec go e args = match e.node with
    | App (f,x) -> go f (x::args)
    | _ -> e,args
  in go e []

(* Rewrite each shared subterm once per binder depth. Only closed terms
   are substituted, so inserted variables never need shifting. *)
let rewrite a ~skip ~leaf e =
  let cache = Pairs.create () in
  let rec go n e =
    if skip n e then e else
    match e.node with
    | Bound _ | Local _ -> preserve a e (leaf n e)
    | _ ->
    match Pairs.find cache #(e.id,n) with
    | This v -> v
    | Null ->
        let binder ctor x y =
          let x' = go n x and y' = go (n+1) y in
          if x == x' && y == y' then e else rebind a e (ctor x' y')
        in
        let v = match e.node with
          | App (x,y) ->
              let x' = go n x and y' = go n y in
              if x == x' && y == y' then e else make a (App (x',y'))
          | Pi (x,y) -> binder (fun x y -> Pi (x,y)) x y
          | Lam (x,y) -> binder (fun x y -> Lam (x,y)) x y
          | Let (x,v,y,nondep) -> rebind a e (Let (go n x, go n v, go (n+1) y,nondep))
          | Proj (s,i,x) -> make a (Proj (s,i,go n x))
          | _ -> leaf n e
        in
        let v = preserve a e v in
        Pairs.add cache #(e.id,n) v; v
  in go 0 e

let inst a body arg =
  if body.loose = 0 then body else
  match body.node with
  | Bound 0 -> preserve a body arg
  | _ -> rewrite a body ~skip:(fun n e -> e.loose <= n)
    ~leaf:(fun n e -> match e.node with
      | Bound i when i = n -> arg
      | Bound i when i > n -> make a (Bound (i-1))
      | _ -> e)

(* Substitute a prefix of a telescope in one traversal. Arguments
   are already closed. Index zero denotes the most recent argument. *)
let instantiate_prefix a args base stop e =
  let count = stop-base in
  if count=0 || e.loose=0 then e else
  if count=1 then inst a e args.(base) else
  let at n i =
    if i < n+count then args.(stop-1-(i-n))
    else make a (Bound (i-count)) in
  match e.node with
  | Bound i -> preserve a e (at 0 i)
  | _ -> rewrite a e ~skip:(fun n e -> e.loose <= n)
      ~leaf:(fun n e -> match e.node with
        | Bound i when i>=n -> at n i
        | _ -> e)

(* An annotated occurrence has its own id but shares the local node. *)
let abstract a x body =
  if body.top < x.top then body else
  rewrite a body ~skip:(fun _ e -> e.top < x.top)
    ~leaf:(fun n e -> if e.node == x.node then make a (Bound n) else e)

let specialize a params us body =
  if params = [] || not body.poly then body else
  let sub = Level.subst (List.combine params us) in
  rewrite a body ~skip:(fun _ e -> not e.poly)
    ~leaf:(fun _ e -> match e.node with
      | Sort u -> make a (Sort (sub u))
      | Const (s,vs) -> make a (Const (s,List.map sub vs))
      | _ -> e)

let rec show ?(depth=5) e =
  if depth <= 0 then "…" else
  let pp = show ~depth:(depth-1) in
  match e.node with
  | Bound i -> "#" ^ string_of_int i | Local (i,_) -> "$" ^ string_of_int i
  | Sort u -> "Sort " ^ Level.show u
  | Const (s,[]) -> s
  | Const (s,us) -> s ^ ".{" ^ String.concat "," (List.map Level.show us) ^ "}"
  | Nat n -> Z.to_string n | Str s -> Printf.sprintf "%S" s | Bytes s -> Printf.sprintf "b%S" s
  | App (f,x) -> "(" ^ pp f ^ " " ^ pp x ^ ")"
  | Pi (d,b) -> "(" ^ pp d ^ " → " ^ pp b ^ ")"
  | Lam (d,b) -> "(fun : " ^ pp d ^ " => " ^ pp b ^ ")"
  | Let (_,v,b,_) -> "(let := " ^ pp v ^ " in " ^ pp b ^ ")"
  | Proj (s,i,x) -> Printf.sprintf "%s.%d(%s)" s i (pp x)

(* Fuse a whole beta spine into one traversal. The last argument is #0. *)
let beta a head args =
  let rec peel e args subst =
    match e.node,args with
    | Lam (_,body),arg::rest -> peel body rest (arg::subst)
    | _ ->
        let result = match subst with
          | [] -> e
          | [x] -> inst a e x
          | _ when e.loose = 0 -> e
          | _ ->
              let xs = Iarray.of_list subst in
              rewrite a e ~skip:(fun n e -> e.loose <= n)
                ~leaf:(fun n e -> match e.node with
                  | Bound i -> Iarray.get xs (i-n)
                  | _ -> e)
        in apps a result args
  in peel head args []

(* Compare the exact term DAGs, ignoring binder names, annotations and the
   nondep bit, as in kernel conversion. No delta or proof irrelevance. *)
let same x y =
  let seen = Hashtbl.create 32 in
  let rec eq x y =
    x == y || Hashtbl.mem seen (x.id,y.id) ||
    (Hashtbl.add seen (x.id,y.id) ();
     match x.node,y.node with
     | App (f,a),App (g,b) | Pi (f,a),Pi (g,b) | Lam (f,a),Lam (g,b) ->
         eq f g && eq a b
     | Let (d,v,b,_),Let (e,w,c,_) -> eq d e && eq v w && eq b c
     | Proj (s,i,x),Proj (t,j,y) -> s=t && i=j && eq x y
     | _ -> Node_key.equal x.node y.node)
  in eq x y

let local_type x = match x.node with
  | Local (_,This ty) -> ty
  | Local (_,Null) -> failwith "unknown free variable"
  | _ -> invalid_arg "expected local binder"

(* Close a whole telescope, including dependencies between its domains,
   in one traversal. At depth n a variable introduced at position i
   has index n-i-1. Existing bound variables are internal to their terms. *)
let close a ~lambda xs body =
  match xs with
  | [] -> body
  | _ ->
      let positions = Hashtbl.create 16 in
      List.iteri (fun i x -> Hashtbl.add positions x.id i) xs;
      let t = List.fold_right (fun x b ->
        let dom = local_type x in
        make a (if lambda then Lam (dom,b) else Pi (dom,b))) xs body in
      rewrite a t ~skip:(fun _ e -> e.top = 0)
        ~leaf:(fun n e ->
          match Hashtbl.find_opt positions e.id with
          | Some i when n > i -> make a (Bound (n-1-i))
          | Some _ -> invalid_arg "out-of-scope telescope variable"
          | None -> e)

let map_children f = function
  | Bound i -> Bound i
  | Local (i,Null) -> Local (i,Null)
  | Local (i,This t) -> Local (i,This (f t))
  | Sort u -> Sort u
  | Const (s,us) -> Const (s,us)
  | Nat n -> Nat n
  | Str s -> Str s
  | Bytes s -> Bytes s
  | App (g,x) -> App (f g,f x)
  | Pi (d,b) -> Pi (f d,f b)
  | Lam (d,b) -> Lam (f d,f b)
  | Let (d,v,b,nondep) -> Let (f d,f v,f b,nondep)
  | Proj (s,i,t) -> Proj (s,i,f t)

(* Preserve sharing between a theorem statement and its edited proof.
   Imported terms never belonged to this command's interning table. *)
let seed a owns root =
  let seen = Ids.create 16 in
  let rec visit t =
    if owns t.id && not (Ids.mem seen t.id) then begin
      Ids.add seen t.id ();
      ignore (intern (fun _ _ -> t) a t.node);
      ignore (map_children visit t.node)
    end;
    t in
  ignore (visit root)
