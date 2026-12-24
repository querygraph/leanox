(* Computed fields are part of Lean's in-memory representation. Ported
   from slean-olean/encode.rs and Lean 4.37 Expr.data and Level.data. *)
open Term
open Env
open Compact_write
open Lean_hash

type encoded = int64 * int64
type t = {
  heap : Compact_write.t;
  names : (string,encoded) Hashtbl.t;
  parts : ([`Str of string | `Num of int] list,encoded) Hashtbl.t;
  levels : (Level.t,encoded) Hashtbl.t;
  terms : encoded Ids.t;
}

let create heap =
  {heap;names=Hashtbl.create 64;parts=Hashtbl.create 64;levels=Hashtbl.create 32;terms=Ids.create 256}

let intern table k f =
  match Hashtbl.find_opt table k with
  | Some result -> result
  | None -> let result = f () in Hashtbl.add table k result; result

(* A name from its components, last first, with its hash. Every prefix
   is interned, so names share their parents as in Lean, and a prefix
   tree's keys are those same parents. *)
let rec name_parts e rev = intern e.parts rev (fun () ->
  match rev with
  | [] -> 1L,anonymous
  | part::rest ->
      let parent,h = name_parts e rest in
      let tag,payload,k = match part with
        | `Str s -> 1,Compact_write.string e.heap s,Lean_hash.string s
        | `Num i -> 2,box i,word i in
      let hash = mix h k in
      ctor e.heap tag [parent;payload] ~extra:(scalar hash),hash)

let name_data e s = intern e.names s (fun () -> name_parts e (List.rev (Emit.components s)))

let name e s = fst (name_data e s)
let names e ns = list e.heap (List.map (name e) ns)
let bits d n = Int64.shift_right_logical d n
let flag d i = Int64.logand (bits d i) 1L <> 0L
let shift i n = Int64.shift_left (word i) n
let ( +| ) = Int64.logor

let rec level e u = intern e.levels u (fun () ->
  let depth d = Int64.to_int (bits d 40) in
  let build tag args hash depth param =
    if depth > 0xffffff then fail "universe exceeds compacted depth limit";
    let data = low hash +| shift (Bool.to_int param) 33 +| shift depth 40 in
    ctor e.heap tag args ~extra:(scalar data),data in
  match u with
  | Level.Zero -> 1L,2221L
  | Param s ->
      let n,h = name_data e s in build 4 [n] (mix 2239L h) 0 true
  | Succ x ->
      let p,d = level e x in build 1 [p] (mix 2243L (low d)) (depth d+1) (flag d 33)
  | Max (x,y) | Imax (x,y) ->
      let p,d = level e x in
      let q,f = level e y in
      let tag,seed = match u with Max _ -> 2,2251L | _ -> 3,2267L in
      build tag [p;q] (mix seed (mix (low d) (low f)))
        (max (depth d) (depth f)+1) (flag (d +| f) 33))

let depth d = Int64.to_int (Int64.logand (bits d 32) 255L)
let info = function Explicit -> 0 | Implicit -> 1 | Strict -> 2 | Instance -> 3

(* Lean 4.37 Expr.data: the 32-bit mix of the low hashes of two data
   words (or a constant seed). *)
let mix32 a b =
  let low32 x = Int64.to_int (Int64.logand x 0xffffffffL) in
  Int64.of_int (Hash64.mix32 (low32 a) (low32 b))

(* Binder annotations are contextual. Use the id cache only for the
   unannotated part of the DAG. *)
let rec expr e ?(domains=[]) ?(binders=[]) ?(labels=[]) t =
  let cache = domains = [] && binders = [] && labels = [] in
  match if cache then Ids.find_opt e.terms t.id else None with
  | Some r -> r
  | None ->
      if t.loose > 0xfffff then fail "bound variable exceeds compacted range";
      let child x = expr e x in
      let build ?(suffix="") tag fields hash depth param =
        let data = low hash +| shift (min 255 depth) 32 +|
          shift (Bool.to_int param) 43 +| shift t.loose 44 in
        ctor e.heap tag fields ~extra:(scalar data ^ suffix),data in
      let result = match t.node with
        | Local _ -> fail "unclosed local in compiled module"
        | Bound i -> build 0 [box i] (mix 7L (word i)) 0 false
        | Sort u ->
            let p,d = level e u in build 3 [p] (mix 11L (low d)) 0 (flag d 33)
        | Const (s,us) ->
            let n,h = name_data e s in
            let levels = List.map (level e) us in
            let hash = List.fold_left (fun acc (_,d) -> mix acc (low d)) 7L levels in
            build 4 [n;list e.heap (List.map fst levels)] (mix 5L (mix h hash)) 0
              (List.exists (fun (_,d) -> flag d 33) levels)
        | App (f,a) ->
            let p,d = child f in
            let q,g = child a in
            build 5 [p;q] (mix32 d g) (1+max (depth d) (depth g)) (flag (d +| g) 43)
        | Lam (ty,b) | Pi (ty,b) ->
            let tag = match t.node with Lam _ -> 6 | _ -> 7 in
            let k,rest = next_binder binders in
            let label,labels = match labels with [] -> "_",[] | s::ss -> s,ss in
            let arg,domains = next_domain domains in
            let p,d = expr e ~binders:arg.kinds ~domains:arg.arguments ty in
            let q,g = expr e ~domains ~binders:rest ~labels b in
            let dep = 1+max (depth d) (depth g) in
            let seed = if tag = 6 then 29 else 31 in
            build ~suffix:(flags [info k]) tag [name e label;p;q]
              (mix32 (mix32 (word seed) d) g) dep (flag (d +| g) 43)
        | Let (ty,v,b,nondep) ->
            let p,d = child ty in
            let q,g = child v in
            let r,h = child b in
            let dep = 1+max (depth d) (max (depth g) (depth h)) in
            let hash = mix32 (mix32 (mix32 (word (if nondep then 41 else 37)) d) g) h in
            build ~suffix:(if nondep then "\001" else "\000") 8 [name e "_";p;q;r] hash dep (flag (d +| g +| h) 43)
        | Proj (s,i,x) ->
            let n,h = name_data e s in
            let p,d = child x in
            let dep = 1+depth d in
            build 11 [n;box i;p] (mix32 (low (mix 23L (mix h (word i)))) d) dep (flag d 43)
        | Nat z ->
            build 9 [ctor e.heap 0 [nat e.heap z]] (mix 3L (Hash64.nat_hash z)) 0 false
        | Str s ->
            build 9 [ctor e.heap 1 [Compact_write.string e.heap s]]
              (mix 3L (Lean_hash.string s)) 0 false
        | Bytes _ -> fail "a byte array literal needs Lean 4.38" in
      if cache then Ids.add e.terms t.id result;
      result

let declaration ~safety e (d:Env.decl) =
  let obj = ctor e.heap in
  let n = name e d.name in
  let term t = fst (expr e t) in
  let annotated t = fst (expr e ~domains:d.domains ~binders:d.binders ~labels:d.labels t) in
  let cv = obj 0 [n;names e d.params;annotated d.ty] in
  let all () = list e.heap [n] in
  let value ?(bytes=[]) tag fields =
    let v = obj ~extra:(flags bytes) 0 (cv::fields) in
    obj tag [v] in
  let ci = match d.kind with
    | Axiom -> value ~bytes:[Bool.to_int (safety=Olean_decode.Unsafe)] 0 []
    | Definition (rank,v) ->
        let hint = if rank = 0 then 1L else if rank = max_int then 3L
          else if rank < 0 || rank > 0xffffffff then fail "invalid definition height"
          else obj 2 [] ~extra:(scalar (word rank)) in
        let body = match d.body_binders with
          | [] -> annotated v
          | kinds ->
              let rec prefix ks t = match t.node with
                | Lam (_,b) ->
                    let k,ks = next_binder ks in k :: prefix ks b
                | _ -> kinds in
              fst (expr e ~domains:d.domains ~binders:(prefix d.binders v) ~labels:d.labels v) in
        let code = match safety with Olean_decode.Unsafe -> 0 | Safe -> 1 | Partial -> 2 in
        value ~bytes:[code] 1 [body;hint;all ()]
    | Theorem v -> value 2 [annotated v;all ()]
    | Opaque v -> value ~bytes:[0] 3 [annotated v;all ()]
    | Quotient ->
        let k = match d.name with
          | "Quot" -> 0 | "Quot.mk" -> 1 | "Quot.lift" -> 2 | "Quot.ind" -> 3
          | _ -> fail "invalid quotient name" in
        value ~bytes:[k] 4 []
    | Inductive k ->
        value ~bytes:[Bool.to_int k.recursive;0;(match k.features with Reflexive r -> Bool.to_int r | Declared _ -> 0)] 5
          [box k.params;box k.indices;names e k.all;names e k.ctors;box k.nested]
    | Constructor k ->
        value ~bytes:[0] 6 [name e k.parent;box k.index;box k.params;box k.fields]
    | Recursor k ->
        let rule (r:Env.rule) = obj 0 [name e r.ctor;box r.fields;term r.rhs] in
        value ~bytes:[Bool.to_int k.k;0] 7
          [names e k.all;box k.params;box k.indices;box k.motives;box k.minors;
           list e.heap (List.map rule k.rules)] in
  n,ci
