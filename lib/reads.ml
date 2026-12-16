(* The in-process equivalent of slean's keyed environment queries.
   Only immutable inputs can be witnesses. Positions can move between
   builds, but earlier/same-block/later must agree for every lookup. *)
open Env

type t = {
  position : int;
  constants : (string * decl option) list;
  quote_only : (string * unit option) list;
  simp : (string * simp_bucket option) list;
  instances : (string * ranked list option) list;
  classes : (string * unit option) list;
  protected : (string * unit option) list;
  match_patterns : (string * unit option) list;
  aliases : (string * string list option) list;
  records : (string * record_info option) list;
}

let record (env:Env.t) position f =
  let r = {simp_read=Hashtbl.create 4; constants_read=Hashtbl.create 16; instances_read=Hashtbl.create 4;
           match_patterns_read=Hashtbl.create 4; protected_read=Hashtbl.create 4; aliases_read=Hashtbl.create 4; classes_read=Hashtbl.create 4; records_read=Hashtbl.create 4} in
  let result = f {env with reads=Some r} in
  let capture keys map = Hashtbl.fold (fun key () rest ->
    (key,Names.find_opt key map)::rest) keys [] in
  result,{position;constants=capture r.constants_read env.names;
          quote_only=capture r.constants_read env.quote_only;
          simp=capture r.simp_read env.simp;
          instances=capture r.instances_read env.instances;
          classes=capture r.classes_read env.classes;
          protected=capture r.protected_read env.protected;
          match_patterns=capture r.match_patterns_read env.match_patterns;
          aliases=capture r.aliases_read env.aliases;
          records=capture r.records_read env.records}

let same_decl a b =
  a == b || (a.ty == b.ty && a.kind == b.kind && a.name = b.name &&
             a.params = b.params && a.binders = b.binders && a.labels = b.labels && a.domains = b.domains && a.body_binders = b.body_binders && a.synth_order = b.synth_order)

let valid (env:Env.t) position reads =
  let binding a b =
    Int.compare a.line reads.position = Int.compare b.line position &&
    (same_decl a b ||
     (* These readers never unfold proofs. The proof itself needs
        its own successful check even when the interface is reused. *)
     match a.kind,b.kind with
     | Theorem _,Theorem _ ->
         a.ty == b.ty && a.name = b.name && a.params = b.params && a.binders = b.binders && a.labels = b.labels && a.domains = b.domains && a.body_binders = b.body_binders && a.synth_order = b.synth_order
     | _ -> false) in
  let matches map eq = List.for_all (fun (key,previous) ->
    Option.equal eq previous (Names.find_opt key map)) in
  matches env.names binding reads.constants &&
  matches env.quote_only (=) reads.quote_only &&
  matches env.simp (=) reads.simp &&
  matches env.instances (List.equal (fun (p,k,_,a) (q,l,_,b) -> p=q && k=l && binding a b)) reads.instances &&
  matches env.protected (=) reads.protected &&
  matches env.match_patterns (=) reads.match_patterns &&
  matches env.aliases (=) reads.aliases &&
  matches env.classes (=) reads.classes && matches env.records (=) reads.records

(* Early cutoff for ordinary definitions. Reuse the old output only
   when the two local DAGs have identical sharing and all external
   edges point to the same nodes. This also preserves exact NDJSON
   sharing when a definition was rebuilt through a different path. *)
type allocation = { start : int; stride : int; last : int }

let same_output old_range new_range a b =
  let open Term in
  let owns range id =
    id > range.start && id <= range.last && (id-range.start) mod range.stride = 0 in
  let forward = Ids.create 16 and backward = Ids.create 16 in
  let rec same x y =
    x == y ||
    (owns old_range x.id && owns new_range y.id &&
     match Ids.find_opt forward x.id with
     | Some id -> id = y.id
     | None when Ids.mem backward y.id -> false
     | None ->
         Ids.add forward x.id y.id;
         Ids.add backward y.id ();
         match x.node,y.node with
         | App (x,u),App (y,v) | Pi (x,u),Pi (y,v) | Lam (x,u),Lam (y,v) ->
             same x y && same u v
         | Let (d,v,x,m),Let (e,w,y,n) -> m=n && same d e && same v w && same x y
         | Proj (s,i,x),Proj (t,j,y) -> s=t && i=j && same x y
         | Local _,_ -> false
         | _ -> Node_key.equal x.node y.node) in
  a.name = b.name && a.params = b.params && a.binders = b.binders && a.labels = b.labels && a.domains = b.domains && a.body_binders = b.body_binders && a.synth_order = b.synth_order && same a.ty b.ty &&
  match a.kind,b.kind with
  | Definition (p,v),Definition (q,w) -> p=q && same v w
  | Opaque v,Opaque w -> same v w
  | Axiom,Axiom -> true
  | _ -> false
