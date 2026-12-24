(* Merge realized declarations in import order and topologically order
   the chosen declarations. Members of one inductive or mutual block
   share a line. Workers enforce these lines even on cache hits. *)
open Compact
open Olean_decode
module S = Store

open Olean_segment

(* Structural equality of two terms of the assembled store. *)
let same ({nodes;levels;lists;nats;strs;_} : layout) x y =
  let seen = Hashtbl.create 64 in
  let rec level a b =
    a = b || begin
      let k = levels.(3*a) in
      k = levels.(3*b) && (if k = S.param then levels.(3*a+1) = levels.(3*b+1)
                           else level levels.(3*a+1) levels.(3*b+1) && level levels.(3*a+2) levels.(3*b+2))
    end in
  let rec term x y =
    x = y || Hashtbl.mem seen (x,y) || begin
      let p = S.width * x and q = S.width * y in
      let k = Ints.get nodes p land 15 in
      let a i = Ints.get nodes (p+i) and b i = Ints.get nodes (q+i) in
      k = Ints.get nodes q land 15 && begin
        let r =
          if k = S.bound then a 1 = b 1
          else if k = S.sort then level (a 1) (b 1)
          else if k = S.const then
            a 1 = b 1 && (let u = lists.(a 2) and v = lists.(b 2) in
                          Array.length u = Array.length v && Array.for_all2 level u v)
          else if k = S.app || k = S.lam || k = S.pi then term (a 1) (b 1) && term (a 2) (b 2)
          else if k = S.let_ then term (a 1) (b 1) && term (a 2) (b 2) && term (a 3) (b 3)
          else if k = S.nat then Z.equal nats.(a 1) nats.(b 1)
          else if k = S.str || k = S.bytes then String.equal strs.(a 1) strs.(b 1)
          else a 1 = b 1 && a 2 = b 2 && term (a 3) (b 3) in
        if r then Hashtbl.add seen (x,y) ();
        r
      end
    end in
  term x y

(* The entries of the modules decoded, by constant: none for one that
   the store they extend already holds. *)
let choose ~name_of ~total ~base (layout : layout) segments =
  let { node_base; proof_base; nodes; _ } = layout in
  (* Move an entry's terms to their place in the whole. *)
  let placed (e : entry) =
    let tb = node_base.(e.owner) in
    let kind = match e.kind with
      | S.Defn { value; rank } -> S.Defn { value = tb + value; rank }
      | Thm j -> Thm (proof_base.(e.owner) + j)
      | Opaque v -> Opaque (tb + v)
      | Rec r -> Rec { r with rules = Array.map (fun (x : S.rule) -> { x with rhs = tb + x.rhs }) r.rules }
      | k -> k in
    { e with ty = tb + e.ty; kind } in
  let chosen : entry option array = Array.make total None in
  let type_of i = match chosen.(i) with
    | Some e -> Some e.ty
    | None when i < Array.length base -> Some base.(i).S.ty
    | None -> None in
  (* Lean.Environment.subsumesInfo only merges duplicate axioms whose
     types have an already-known proposition as fully applied head. *)
  let proposition ty =
    let kind t = Ints.get nodes (S.width*t) land 15 in
    let rec strip t = if kind t = S.pi then strip (Ints.get nodes (S.width*t+2)) else t in
    let rec spine t n = if kind t = S.app then spine (Ints.get nodes (S.width*t+1)) (n+1) else t,n in
    let h,n = spine (strip ty) 0 in
    kind h = S.const && match type_of (Ints.get nodes (S.width*h+1)) with
    | None -> false
    | Some ty ->
        let rec result t n =
          if n = 0 then kind t = S.sort && Ints.get nodes (S.width*t+1) = 0
          else kind t = S.pi && result (Ints.get nodes (S.width*t+2)) (n-1) in
        result ty n in
  let subsumes (a : entry) (b : entry) =
    a.safety = Safe && b.safety = Safe && a.params = b.params
    && same layout a.ty b.ty
    && match a.kind,b.kind with
    | S.Thm _,S.Thm _ -> a.all = b.all
    | S.Thm _,S.Axiom -> a.all = [|a.id|]
    | S.Axiom,S.Axiom -> proposition a.ty
    | _ -> false in
  let roots = Dynarray.create () in
  Iarray.iter (fun s -> Array.iter (fun (e : entry) ->
    let e = placed e in
    match chosen.(e.id) with
    | None ->
        chosen.(e.id) <- Some e;
        Dynarray.add_last roots e.id
    | Some old ->
        (* Of two that subsume each other (a theorem realized in two
           modules), the first is kept: its proof's dependencies, taken
           relative to its own module (see Olean_walk), are complete
           where it is visited, its module's turn. *)
        if subsumes old e then ()
        else if subsumes e old then chosen.(e.id) <- Some e
        else fail "conflicting imported declaration %s" (name_of e.id)) s.entries) segments;
  chosen,roots

(* [base] declares its constants already, on the lines they have. *)
let order ~name_of ~ids ?(base=[||]) (chosen : entry option array) roots =
  let total = Array.length chosen in
  let find i = match chosen.(i) with
    | None -> fail "unknown olean declaration %s" (name_of i)
    | Some e -> e in
  let named s = match Hashtbl.find_opt ids s with
    | Some i -> i | None -> fail "unknown olean declaration %s" s in
  (* An inductive block is checked as a whole: its types, then their
     constructors, then its recursors. *)
  let inductives all =
    if Array.length all = 0 then fail "empty inductive group";
    let types = Array.to_list (Array.map find all) in
    let ctors = List.concat_map (fun (t : entry) ->
      match t.kind with
      | S.Induct k when k.all = all ->
          List.mapi (fun i c ->
            let e = find c in
            match e.kind with
            | S.Ctor v when v.parent = t.id && v.index = i -> e
            | _ -> fail "invalid constructor %s of %s" (name_of c) (name_of t.id))
            (Array.to_list k.ctors)
      | _ -> fail "inconsistent inductive group %s" (name_of t.id)) types in
    let nested = match (List.hd types).kind with S.Induct k -> k.nested | _ -> assert false in
    let recursor s =
      let e = find (named s) in
      match e.kind with
      | S.Rec k when k.all = all -> e
      | _ -> fail "invalid recursor %s" s in
    let first = name_of all.(0) in
    types @ ctors
    @ List.map (fun t -> recursor (name_of t ^ ".rec")) (Array.to_list all)
    @ List.init nested (fun i -> recursor (Printf.sprintf "%s.rec_%d" first (i+1))) in
  let package (e : entry) =
    let group = match e.kind with
      | S.Induct k -> inductives k.all
      | Rec k -> inductives k.all
      | Ctor k ->
          (match (find k.parent).kind with
           | S.Induct t -> inductives t.all
           | _ -> fail "invalid inductive parent %s" (name_of k.parent))
      | Quot _ ->
          List.map (fun s ->
            let q = find (named s) in
            (match q.kind with S.Quot _ -> () | _ -> fail "invalid quotient package");
            q) ["Quot";"Quot.mk";"Quot.lift";"Quot.ind"]
      | Defn _ when e.safety <> Safe && Array.mem e.id e.all ->
          (* [all] is compiler metadata. A partial definition generated
             from a recursor can even inherit the inductive types' names.
             Grant mutual visibility only to definitions that agree on
             the whole group, safety and universe parameters. *)
          List.filter_map (fun i ->
            match chosen.(i) with
            | Some ({kind = Defn _; _} as m)
              when m.safety = e.safety && m.params = e.params && m.all = e.all -> Some m
            | _ -> None) (Array.to_list e.all)
      | _ -> [e] in
    if not (List.exists (fun x -> x == e) group) then fail "orphaned block member %s" (name_of e.id);
    group in
  let state = Bytes.make total '\000' and line = ref 0 in
  let lines = Array.make total max_int in
  Array.iteri (fun i (d : S.decl) ->
    if d.line < max_int then begin
      Bytes.set state i '\002'; lines.(i) <- d.line; line := max !line d.line
    end) base;
  let order = Dynarray.create () in
  let emit block =
    incr line;
    List.iter (fun (e : entry) ->
      Bytes.set state e.id '\002'; lines.(e.id) <- !line; Dynarray.add_last order e.id) block in
  let rec visit i =
    match Bytes.get state i with
    | '\002' -> ()
    | '\001' -> fail "cyclic definition involving %s" (name_of i)
    | _ ->
        let e = find i in
        let group = package e in
        List.iter (fun (x : entry) ->
          if Bytes.get state x.id <> '\000' then fail "overlapping declaration group at %s" (name_of x.id);
          Bytes.set state x.id '\001') group;
        let quot = match e.kind with S.Quot _ -> true | _ -> false in
        if quot then visit (named "Eq");
        List.iter (fun (x : entry) ->
          Array.iter (fun dep ->
            if not (List.exists (fun (m : entry) -> m.id = dep) group) then visit dep) x.deps) group;
        if quot then List.iter (fun x -> emit [x]) group else emit group in
  Dynarray.iter visit roots;
  lines,Dynarray.to_array order

let declarations ~name_of ~lines ~(base : S.decl array) (chosen : entry option array) =
  (* Declarations with one scope have the same universe names. *)
  let scopes = Hashtbl.create 64 in
  let first = Array.fold_left (fun n (d : S.decl) -> max n d.scope) 0 base in
  Array.init (Array.length chosen) (fun i ->
    if i < Array.length base then base.(i) else
    match chosen.(i) with
    | Some e ->
        let scope = match Hashtbl.find_opt scopes e.params with
          | Some s -> s
          | None -> let s = first + Hashtbl.length scopes + 1 in Hashtbl.add scopes e.params s; s in
        let kind = match e.kind with
          | S.Rec r when Array.length r.rules > 0 ->
              let major = match chosen.(r.rules.(0).ctor) with
                | Some { kind = S.Ctor k; _ } -> k.parent
                | _ -> -1 in
              S.Rec { r with major }
          | k -> k in
        let safety = match e.safety with Safe -> S.safe | Partial -> S.partial | Unsafe -> S.unsafe in
        { S.name = name_of i; params = e.params; scope; ty = e.ty; kind; line = lines.(i); safety }
    | None -> S.undeclared (name_of i))
