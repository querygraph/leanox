(* Lean discovers nested occurrences and the recursive flag from
   constructor syntax. Evaluation can erase an occurrence (a discarded
   argument) or merge two distinct arguments of a nested family.
   Use the syntax checker when beta, projection or let reduction
   can change that shape. Decide before checking,
   independently of the claimed metadata or a checker's verdict. *)
open Nbe

let needs_syntax (store : S.t) all =
  let seen = Term.Ids.create 16 in
  let rec visit t =
    if Term.Ids.mem seen t then false else begin
      Term.Ids.add seen t ();
      let k = S.kind_at store.nodes t in
      k = S.let_ || k = S.proj ||
      ((k = S.app || k = S.pi || k = S.lam) &&
       let f = S.op_at store.nodes t 1 in
       (k = S.app && S.kind_at store.nodes f = S.lam) ||
       visit f || visit (S.op_at store.nodes t 2))
    end in
  Array.exists (fun i ->
    match store.decls.(i).kind with
    | S.Induct k -> Array.exists (fun c -> visit store.decls.(c).ty) k.ctors
    | _ -> fail "expected an inductive type") all

(* A block's recursors, without generating them. Lean
   src/kernel/inductive.cpp builds each recursor's type and rules from
   the inductive types and their constructors; here each declared
   recursor's type is walked binder by binder and each rule applied to
   variables, and every part is compared with what the block gives.
   Parts are compared up to definitional equality, which is what makes
   a declared recursor as good as the generated one. *)

type rfield = { field : int; hyps : int array; target : int; rindices : int array }
type rcase = { family : int; ctor : int; fields : int array; result : int array;
               recursive : rfield list }

let apps w f args =
  let base = reserve w (Array.length args) in
  Array.iteri (fun j x -> w.stack.%(base + j) <- x) args;
  let r = mk_apps w f base (base + Array.length args) in
  set_sp w base; r

let elim_name params =
  let rec choose i =
    let p = if i = 0 then "u" else "u_" ^ string_of_int i in
    if List.mem p params then choose (i+1) else p in
  choose 0

(* Whether a value mentions a free variable outside [allowed], looking
   through applications, projections and closures' environments. *)
let foreign_locals w allowed v =
  let seen = Hashtbl.create 16 in
  let rec value v =
    is_open w v && not (Hashtbl.mem seen v) && begin
      Hashtbl.add seen v ();
      let t = tag w v in
      if t = vfvar then not (Array.exists (( = ) v) allowed)
      else if t = vapp then begin
        value (va w v) || begin
          let found = ref false and i = ref 0 in
          while not !found && !i < vc w v do found := value (arg w v !i); incr i done;
          !found
        end
      end
      else if t = vproj then value (vc w v)
      else if t = vlam || t = vpi || t = vpit then begin
        let range = node w (va w v) 0 lsr S.range_shift and env = vb w v in
        let found = ref false and i = ref 0 in
        while not !found && !i < range do
          let x = lookup w env !i in
          if tag w x <> vdummy && value x then found := true;
          incr i
        done;
        !found
      end
      else false
    end in
  value v

type family = { owner : int; levels : int; arguments : int array; findices : int array;
                universe : int; rec_name : string }

let check w ~fuel i =
  let decls = w.store.decls in
  let d = decls.(i) in
  let all = match d.kind with S.Rec r -> r.all | _ -> invalid_arg "Store_recursor.check" in
  start w ~fuel d;
  w.limit <- d.line + 1;
  let members = Array.length all in
  if members = 0 then fail "recursor of no inductive type";
  let main = decls.(all.(0)) in
  let np = match main.kind with S.Induct k -> k.params | _ -> fail "expected an inductive type" in
  let opened = Dynarray.create () in
  let keep xs = Array.iter (Dynarray.add_last opened) xs in
  let own = own_levels w main in
  let mentions v = mentions_block w d.line v in
  let ps,_ = binders w (eval w main.ty 0 0) np in
  keep ps;
  let member c = Array.exists (( = ) c) all in
  let families = Dynarray.create () in
  (* A family: an inductive type at levels, applied to arguments for its
     parameters. Its indices are opened and its sort is read. *)
  let add owner levels arguments rec_name =
    let od = decls.(owner) in
    let nidx,npar = match od.kind with
      | S.Induct k -> k.indices,k.params
      | _ -> fail "expected an inductive type" in
    if npar <> Array.length arguments then fail "bad inductive arity: %s" od.name;
    let ty = ref (const_type w owner levels) in
    Array.iter (fun x -> ty := applied w !ty x) arguments;
    let is,rest = binders w !ty nidx in
    keep is;
    Dynarray.add_last families
      { owner; levels; arguments; findices = is; universe = ensure_sort w rest; rec_name } in
  Array.iter (fun c ->
    let dc = decls.(c) in
    (match dc.kind with
     | S.Induct k when dc.line = d.line && k.params = np && k.all = all && dc.params = main.params -> ()
     | _ -> fail "incorrect inductive metadata for %s" dc.name);
    add c own ps (dc.name ^ ".rec")) all;
  let universe = (Dynarray.get families 0).universe in
  (* Member occurrences take the block's own levels and parameters. *)
  let rec uniform v =
    if mentions v then begin
      let t = tag w v in
      if t = vapp then begin
        let head = va w v in
        if tag w head = vconst && member (va w head) then begin
          if not (list_eq w (vb w head) own) then fail "nonuniform universe levels";
          if vc w v < np then fail "nonuniform parameters";
          for j = 0 to np - 1 do if arg w v j <> ps.(j) then fail "nonuniform parameters" done;
          for j = np to vc w v - 1 do uniform (arg w v j) done
        end else begin
          uniform head;
          for j = 0 to vc w v - 1 do uniform (arg w v j) done
        end
      end
      (* Under a binder: the domain, and the body applied to a variable. *)
      else if t = vlam || t = vpi || t = vpit then begin
        let dom = pi_dom w v in
        uniform dom;
        let x = open_local w dom in
        uniform (if t = vlam then apply w v x else pi_apply w v x);
        close_local w x
      end
      else if t = vproj then uniform (vc w v)
    end in
  (* An occurrence of the block: its family, created for a nested
     occurrence the first time it is met, and its indices. *)
  let resolve v =
    let head = if tag w v = vapp then va w v else v in
    let n = if tag w v = vapp then vc w v else 0 in
    if tag w head <> vconst then fail "invalid recursive occurrence";
    let owner = va w head and levels = vb w head in
    let od = decls.(owner) in
    let npar,nidx,block = match od.kind with
      | S.Induct k -> k.params,k.indices,k.all
      | _ -> fail "invalid recursive occurrence" in
    if n <> npar + nidx then fail "invalid recursive occurrence";
    let arguments = Array.init npar (fun j -> arg w v j) in
    let idx = Array.init nidx (fun j -> arg w v (npar + j)) in
    if Array.exists mentions idx then fail "recursive occurrence in an index";
    let find () =
      let r = ref (-1) in
      Dynarray.iteri (fun j (f : family) ->
        if !r < 0 && f.owner = owner && list_eq w f.levels levels
           && Array.length f.arguments = npar
           && Array.for_all2 (fun a b -> a = b) f.arguments arguments then r := j) families;
      !r in
    let t = find () in
    let t =
      if t >= 0 then t
      else begin
        if member owner then fail "nonuniform parameters";
        if od.line >= d.line || not (Array.exists mentions arguments) then
          fail "invalid recursive application of %s" od.name;
        if Array.exists (foreign_locals w ps) arguments then
          fail "nested parameters depend on local fields of %s" main.name;
        Array.iter uniform arguments;
        Array.iter (fun nested ->
          let k = Dynarray.length families - members + 1 in
          add nested levels arguments (Printf.sprintf "%s.rec_%d" main.name k)) block;
        let t = find () in
        if t < 0 then fail "missing family %s" od.name;
        t
      end in
    t,idx in
  let recursive = ref false and reflexive = ref false in
  let cases = Dynarray.create () in
  let j = ref 0 in
  while !j < Dynarray.length families do
    let f = Dynarray.get families !j in
    if not (level_eq w f.universe universe) then
      fail "mutual universe mismatch for %s" decls.(f.owner).name;
    let ctors = match decls.(f.owner).kind with S.Induct k -> k.ctors | _ -> [||] in
    Array.iteri (fun index ctor ->
      let dc = decls.(ctor) in
      let nf = match dc.kind with
        | S.Ctor k when k.index = index && k.parent = f.owner -> k.fields
        | _ -> fail "wrong constructor metadata for %s" dc.name in
      let ty = ref (const_type w ctor f.levels) in
      Array.iter (fun x -> ty := applied w !ty x) f.arguments;
      let fs,res = binders w !ty nf in
      keep fs;
      let recs = List.filter_map (fun x ->
        let fty = type_of w x in
        let u = ensure_sort w (type_of w fty) in
        if not (level_is_zero w universe || Level.geq (to_level w universe) (to_level w u)) then
          fail "field universe exceeds the inductive's in %s" dc.name;
        if not (mentions fty) then None else begin
          recursive := true;
          if tag w fty = vpi then reflexive := true;
          let hyps = Dynarray.create () in
          let rec open_all v =
            let v = whnf w v in
            if tag w v = vpi || tag w v = vpit then begin
              let h = open_local w (pi_dom w v) in
              Dynarray.add_last hyps h; Dynarray.add_last opened h;
              open_all (pi_apply w v h)
            end else v in
          let res = open_all fty in
          let hyps = Dynarray.to_array hyps in
          if Array.exists (fun h -> mentions (type_of w h)) hyps then
            fail "negative occurrence in %s" dc.name;
          if not (mentions res) then None else begin
            uniform res;
            let target,rindices = resolve res in
            Some { field = x; hyps; target; rindices }
          end
        end) (Array.to_list fs) in
      let res = whnf w res in
      uniform res;
      let t,result = resolve res in
      if t <> !j then fail "bad result for %s" dc.name;
      Dynarray.add_last cases { family = !j; ctor; fields = fs; result; recursive = recs }) ctors;
    incr j
  done;
  let fams = Dynarray.to_array families in
  let m = Array.length fams in
  let nested = m - members in
  let cases = Dynarray.to_array cases in
  Array.iter (fun c -> match decls.(c).kind with
    | S.Induct k when k.recursive = !recursive && k.reflexive = !reflexive && k.nested = nested -> ()
    | _ -> fail "incorrect inductive metadata for %s" decls.(c).name) all;
  let large =
    positive w universe
    || (m = 1 && match cases with
        | [||] -> true
        | [|k|] ->
            Array.for_all (fun x ->
              level_is_zero w (ensure_sort w (type_of w (type_of w x)))
              || Array.exists (( = ) x) k.result) k.fields
        | _ -> false) in
  let kflag = m = 1 && level_is_zero w universe && Array.length cases = 1
              && Array.length cases.(0).fields = 0 in
  let param_names = Array.to_list (Array.map (fun p -> w.store.params.(p)) main.params) in
  let expected_params =
    if large then elim_name param_names :: param_names else param_names in
  let nminors = Array.length cases in
  let motives = Array.make m 0 and minors = Array.make nminors 0 in
  let elim = ref 0 in
  let major_type j =
    let f = fams.(j) in
    apps w (mk_const w f.owner f.levels) (Array.append f.arguments f.findices) in
  let recursor j =
    match Hashtbl.find_opt w.store.ids fams.(j).rec_name with
    | Some x -> x | None -> fail "missing recursor %s" fams.(j).rec_name in
  (* One recursor of the block: type, metadata and rules. *)
  let check_one first j =
    let f = fams.(j) in
    let name = f.rec_name in
    let ri = recursor j in
    let rd = decls.(ri) in
    let rules = match rd.kind with
      | S.Rec rr ->
          if rr.params <> np || rr.indices <> Array.length f.findices || rr.k <> kflag
             || rr.motives <> m || rr.minors <> nminors || rr.prefix <> np + m + nminors
             || rr.all <> all then fail "incorrect recursor metadata for %s" name;
          rr.rules
      | _ -> fail "incorrect recursor kind for %s" name in
    if rd.line <> d.line
       || Array.to_list (Array.map (fun p -> w.store.params.(p)) rd.params) <> expected_params then
      fail "incorrect recursor parameters for %s" name;
    if first then elim := (if large then lvl w S.param rd.params.(0) 0 else 0);
    let rec_levels = own_levels w rd in
    let t = ref (eval w rd.ty 0 0) in
    Array.iter (fun x -> t := applied w !t x) ps;
    (* Motives: a function of a family's indices and an element to a sort. *)
    for g = 0 to m - 1 do
      if first then begin
        let p = ensure_pi w !t in
        let dom = pi_dom w p in
        let v = ref dom in
        Array.iter (fun x -> v := applied w !v x) fams.(g).findices;
        let q = ensure_pi w !v in
        if not (defeq w (pi_dom w q) (major_type g)) then fail "incorrect motive in %s" name;
        let x = open_local w (pi_dom w q) in
        let s = whnf w (pi_apply w q x) in
        close_local w x;
        if tag w s <> vsort || not (level_eq w (va w s) !elim) then fail "incorrect motive in %s" name;
        let mv = open_local w dom in
        Dynarray.add_last opened mv; motives.(g) <- mv;
        t := pi_apply w p mv
      end else t := applied w !t motives.(g)
    done;
    (* Minor premises: one per constructor, over its fields and an
       induction hypothesis per recursive field. *)
    Array.iteri (fun ci (c : rcase) ->
      if first then begin
        let p = ensure_pi w !t in
        let dom = pi_dom w p in
        let v = ref dom in
        Array.iter (fun x -> v := applied w !v x) c.fields;
        let ihs = List.map (fun (rf : rfield) ->
          let q = ensure_pi w !v in
          let e = pi_dom w q in
          let u = ref e in
          Array.iter (fun h -> u := applied w !u h) rf.hyps;
          let expected = apps w motives.(rf.target)
              (Array.append rf.rindices [| apps w rf.field rf.hyps |]) in
          if not (defeq w !u expected) then fail "incorrect minor premise in %s" name;
          let ih = open_local w e in
          v := pi_apply w q ih; ih) c.recursive in
        let cf = fams.(c.family) in
        let intro = apps w (mk_const w c.ctor cf.levels) (Array.append cf.arguments c.fields) in
        let goal = apps w motives.(c.family) (Array.append c.result [| intro |]) in
        if not (defeq w !v goal) then fail "incorrect minor premise in %s" name;
        List.iter (close_local w) (List.rev ihs);
        let nv = open_local w dom in
        Dynarray.add_last opened nv; minors.(ci) <- nv;
        t := pi_apply w p nv
      end else t := applied w !t minors.(ci)) cases;
    (* Indices and the major premise, then the motive applied to them. *)
    Array.iter (fun x -> t := applied w !t x) f.findices;
    let p = ensure_pi w !t in
    if not (defeq w (pi_dom w p) (major_type j)) then fail "incorrect major premise in %s" name;
    let x = open_local w (major_type j) in
    let goal = apps w motives.(j) (Array.append f.findices [| x |]) in
    if not (defeq w (pi_apply w p x) goal) then fail "incorrect recursor type for %s" name;
    close_local w x;
    (* Rules: the minor premise applied to the fields and to the
       recursor at each recursive field. *)
    let own_cases = List.filter (fun (c : rcase) -> c.family = j) (Array.to_list cases) in
    if List.length own_cases <> Array.length rules then fail "incorrect recursor rules for %s" name;
    let prefix = Array.concat [ps; motives; minors] in
    List.iteri (fun k (c : rcase) ->
      let rule = rules.(k) in
      if rule.ctor <> c.ctor || rule.fields <> Array.length c.fields then
        fail "incorrect recursor rules for %s" name;
      closed w rule.rhs;
      let v = ref (eval w rule.rhs 0 0) in
      Array.iter (fun x -> v := apply w !v x) prefix;
      Array.iter (fun x -> v := apply w !v x) c.fields;
      let v = !v in
      let ci = let rec find q = if cases.(q) == c then q else find (q+1) in find 0 in
      let nf = Array.length c.fields and nr = List.length c.recursive in
      let head = if tag w v = vapp then va w v else v in
      let n = if tag w v = vapp then vc w v else 0 in
      if head <> minors.(ci) || n <> nf + nr then
        fail "incorrect recursor rules for %s" name;
      Array.iteri (fun q x -> if not (defeq w (arg w v q) x) then fail "incorrect recursor rules for %s" name) c.fields;
      List.iteri (fun q (rf : rfield) ->
        let b = ref (arg w v (nf + q)) in
        Array.iter (fun h -> b := apply w !b h) rf.hyps;
        let expected = apps w (mk_const w (recursor rf.target) rec_levels)
            (Array.concat [prefix; rf.rindices; [| apps w rf.field rf.hyps |]]) in
        if not (defeq w !b expected) then fail "incorrect recursor rules for %s" name) c.recursive)
      own_cases in
  for j = 0 to m - 1 do check_one (j = 0) j done;
  for k = Dynarray.length opened - 1 downto 0 do close_local w (Dynarray.get opened k) done
