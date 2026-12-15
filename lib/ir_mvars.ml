(* instantiateMVars, as Lean 4.36's C++ runtime implements it
   (instantiate_mvars.cpp, after slean's port): two passes over an
   expression with a metavariable context.

   Pass 1 replaces assigned metavariables, beta-reducing assigned heads,
   and instantiates level metavariables, writing normalized assignments
   back to the context. Pass 2 runs only when pass 1 met a
   delayed-assigned metavariable whose pending metavariable is assigned:
   it replaces such an application by the pending value with the
   delayed free variables substituted by the arguments.

   The context is read and updated through Lean's exported functions,
   and terms are built by Lean's constructors, so this module holds only
   the traversal. *)
open Ir_value
open Ir_expr

let some_value = function Int _ -> None | v -> Some (field v 0)

(* Tables keyed by name, with Lean's name equality and stored hash. *)
module Names = Hashtbl.Make (struct
  type t = value
  let equal = name_eq
  let hash = function
    | Int _ -> 1723
    | v -> Int64.to_int (u64_of v 0)
end)

type state = { ctx : context; mutable mctx : value }
let call st name args = st.ctx.call name args

(* Levels, with the kernel's simplifying max and imax. *)
let level_has_mvar l = bits (data l) 32 1 = 1
let rec explicit l = tag l = 0 || (tag l = 1 && explicit (field l 0))
let rec not_zero l = match tag l with
  | 1 -> true | 2 -> not_zero (field l 0) || not_zero (field l 1) | 3 -> not_zero (field l 1)
  | _ -> false
let rec offset l k = if tag l = 1 then offset (field l 0) (k + 1) else l,k

let mk_max st a b =
  if explicit a && explicit b then (if level_depth a >= level_depth b then a else b)
  else if level_eq a b then a
  else if tag a = 0 then b
  else if tag b = 0 then a
  else if tag b = 2 && (level_eq (field b 0) a || level_eq (field b 1) a) then b
  else if tag a = 2 && (level_eq (field a 0) b || level_eq (field a 1) b) then a
  else
    let x,i = offset a 0 and y,j = offset b 0 in
    if level_eq x y then (if i > j then a else b) else call st "Lean.mkLevelMaxEx" [a;b]

let mk_imax st a b =
  if not_zero b then mk_max st a b
  else if tag b = 0 || tag a = 0 || (tag a = 1 && tag (field a 0) = 0) then b
  else if level_eq a b then a
  else call st "Lean.mkLevelIMaxEx" [a;b]

let level_visitor st =
  let cache = Hashtbl.create 16 in
  let rec visit l =
    if not (level_has_mvar l) then l
    else if tag l = 5 then
      match some_value (call st "Lean.getLevelMVarAssignmentExp" [st.mctx;field l 0]) with
      | None -> l
      | Some a when not (level_has_mvar a) -> a
      | Some a ->
          let a' = visit a in
          if not (same a' a) then st.mctx <- call st "Lean.assignLevelMVarExp" [st.mctx;field l 0;a'];
          a'
    else match Hashtbl.find_opt cache (address l) with
      | Some r -> r
      | None ->
          let r =
            if tag l = 1 then
              let a = visit (field l 0) in
              if same a (field l 0) then l else call st "Lean.mkLevelSuccEx" [a]
            else
              let a = visit (field l 0) in
              let b = visit (field l 1) in
              if same a (field l 0) && same b (field l 1) then l
              else if tag l = 2 then mk_max st a b else mk_imax st a b in
          Hashtbl.replace cache (address l) r;
          r in
  visit

(* List.map that keeps the list when nothing changes and shares the
   suffix after the last change, mapping from the end as the C++ does. *)
let map_reuse f l =
  let rec cells acc = function
    | Int _ -> acc
    | c -> let t = field c 1 in cells ((c,field c 0,t) :: acc) t in
  let rec from_end = function
    | [] -> l
    | (_,h,t) :: earlier ->
        let h' = f h in
        if same h' h then from_end earlier
        else List.fold_left (fun r (_,h,_) -> obj 1 [|f h;r|]) (obj 1 [|h';t|]) earlier in
  from_end (cells [] l)

let rec app_fn e = if tag e = app then app_fn (field e 0) else e
let rec num_args e = if tag e = app then 1 + num_args (field e 0) else 0

(* The arguments of an application, last first, each visited. *)
let rev_args visit e =
  let rec go e acc = if tag e = app then go (field e 0) (visit (field e 1) :: acc) else List.rev acc in
  Array.of_list (go e [])

(* Head beta reduction of [f] applied to [rev] (last argument first),
   through lets (zeta) and metadata. *)
let apply_beta st f rev =
  let n = Array.length rev in
  let rec go e i =
    let fallback e =
      let k = n - i in
      let body = instantiate st.ctx ~rev:false e (Array.sub rev k i) in
      let r = ref body in
      for j = k - 1 downto 0 do r := call st "Lean.mkAppEx" [!r;rev.(j)] done;
      !r in
    match tag e with
    | 6 -> if i + 1 < n then go (field e 2) (i + 1) else instantiate st.ctx ~rev:false (field e 2) rev
    | 8 when i < n -> go (instantiate st.ctx ~rev:false (field e 3) [|field e 2|]) i
    | 10 -> go (field e 1) i
    | _ -> fallback e in
  if n = 0 then f else go f 0

let expr_mvar e = bits (data e) 41 1 = 1

let pending st mid =
  match some_value (call st "Lean.MetavarContext.getDelayedMVarAssignmentExp" [st.mctx;mid]) with
  | Some d -> Some (call st "Lean.DelayedMetavarAssignment.fvarsExp" [d],
                    call st "Lean.DelayedMetavarAssignment.mvarIdPendingExp" [d])
  | None -> None
let assignment st mid = some_value (call st "Lean.MetavarContext.getExprAssignmentExp" [st.mctx;mid])
let assign st mid v = st.mctx <- call st "Lean.assignExp" [st.mctx;mid;v]
let size = function Array a -> a.Varray.length | v -> fail_kind "array" v
let element a i = match a with Array a -> Varray.get a i | v -> fail_kind "array" v

(* Pass 1. Returns the result and whether pass 2 is needed. *)
let direct st e =
  let level = level_visitor st in
  let normalized = Names.create 16 in
  let cache = Hashtbl.create 64 in
  let delayed = ref false in
  let rebuild_app e f a = if same f (field e 0) && same a (field e 1) then e else call st "Lean.mkAppEx" [f;a] in
  let rec visit e =
    if not (has_mvar e) then e
    else if tag e = mvar then begin
      match get (field e 0) with
      | Some r -> r
      | None -> check (field e 0); e
    end else match Hashtbl.find_opt cache (address e) with
      | Some r -> r
      | None ->
          let r = match tag e with
            | 3 -> let l = level (field e 0) in if same l (field e 0) then e else call st "Lean.mkSortEx" [l]
            | 4 ->
                let ls = map_reuse level (field e 1) in
                if same ls (field e 1) then e else call st "Lean.mkConstEx" [field e 0;ls]
            | 5 ->
                let f = app_fn e in
                if tag f <> mvar then nonmvar e
                else (match get (field f 0) with
                  | Some f' -> apply_beta st f' (rev_args visit e)
                  | None -> check (field f 0); nonmvar e)
            | _ -> rebuild st.ctx e (List.map (fun (i,_) -> visit (field e i)) (children e)) in
          Hashtbl.replace cache (address e) r;
          r
  and nonmvar e =
    let a = visit (field e 1) in
    let f = field e 0 in
    let f' = if tag f = app then nonmvar f else visit f in
    rebuild_app e f' a
  and get mid =
    match assignment st mid with
    | None -> None
    | Some a when not (has_mvar a) || Names.mem normalized mid -> Some a
    | Some a ->
        Names.replace normalized mid ();
        let a' = visit a in
        if not (same a' a) then assign st mid a';
        Some a'
  and check mid =
    match pending st mid with
    | Some (_,p) -> if get p <> None then delayed := true
    | None -> () in
  let r = visit e in
  r,!delayed

(* Pass 2. A result computed under substitution scopes is cached in the
   table of the current scope, with the outermost scope it depends on;
   when a scope ends, entries that do not depend on it move down. *)
type binding = { depth : int; scope : int; value : value }

let delayed st e =
  let subst = Names.create 16 in
  let depth = ref 0 in
  let scopes = ref [Hashtbl.create 64] in
  let scope () = List.length !scopes - 1 in
  let result_scope = ref 0 in
  let normalized = Names.create 16 in
  let resolvable_exprs = Hashtbl.create 64 in
  let resolvable_pending = Names.create 16 in
  let lifts = Hashtbl.create 16 in
  let rebuild_app e f a = if same f (field e 0) && same a (field e 1) then e else call st "Lean.mkAppEx" [f;a] in
  let lift v d =
    let key = (address v,d) in
    match Hashtbl.find_opt lifts key with
    | Some r -> r
    | None -> let r = shift st.ctx ~up:true v 0 d in Hashtbl.replace lifts key r; r in
  let rec resolvable_pend p =
    match Names.find_opt resolvable_pending p with
    | Some v -> v
    | None ->
        Names.replace resolvable_pending p false;
        let ok = match assignment st p with Some v -> resolvable v | None -> false in
        Names.replace resolvable_pending p ok;
        ok
  and resolvable e =
    if not (expr_mvar e) then true
    else match Hashtbl.find_opt resolvable_exprs (address e) with
      | Some r -> r
      | None ->
          let r = match tag e with
            | 2 -> false
            | 5 ->
                let f = app_fn e in
                if tag f = mvar then
                  match pending st (field f 0) with
                  | None -> false
                  | Some (fvars,p) ->
                      size fvars <= num_args e && resolvable_pend p &&
                      let rec args e = tag e <> app || (resolvable (field e 1) && args (field e 0)) in
                      args e
                else resolvable (field e 0) && resolvable (field e 1)
            | _ -> List.for_all (fun (i,_) -> resolvable (field e i)) (children e) in
          Hashtbl.replace resolvable_exprs (address e) r;
          r in
  let outer () = Names.length subst = 0 in
  let rec visit e =
    if (not (has_fvar e) || outer ()) && not (expr_mvar e) then e
    else
      let k = tag e in
      if k = fvar || k = mvar then
        if k = mvar then e
        else match Names.find_opt subst (field e 0) with
          | None -> e
          | Some b ->
              result_scope := max !result_scope b.scope;
              let d = !depth - b.depth in
              if d = 0 then b.value else lift b.value d
      else
        let key = (address e,!depth) in
        match Hashtbl.find_opt (List.hd !scopes) key with
        | Some (r,rs) -> result_scope := max !result_scope rs; r
        | None ->
            let saved = !result_scope in
            result_scope := 0;
            let under d f = depth := !depth + d; let r = f () in depth := !depth - d; r in
            let r = if k = app then visit_app e
              else rebuild st.ctx e (List.map (fun (i,d) -> under d (fun () -> visit (field e i))) (children e)) in
            Hashtbl.replace (List.hd !scopes) key (r,!result_scope);
            result_scope := max saved !result_scope;
            r
  and nonmvar e =
    let a = visit (field e 1) in
    let f = field e 0 in
    let f' = if tag f = app then nonmvar f else visit f in
    rebuild_app e f' a
  and visit_app e =
    let f = app_fn e in
    if tag f <> mvar then nonmvar e
    else match pending st (field f 0) with
      | None -> nonmvar e
      | Some (fvars,_) when size fvars > num_args e -> nonmvar e
      | Some (fvars,p) ->
          if resolvable_pend p then substitute fvars p e
          else (ignore (get p); nonmvar e)
  and get mid =
    match assignment st mid with
    | None -> None
    | Some a when not (outer ()) -> Some (visit a)
    | Some a when Names.mem normalized mid -> Some a
    | Some a ->
        Names.replace normalized mid ();
        let a' = visit a in
        if not (same a' a) then assign st mid a';
        Some a'
  and substitute fvars p e =
    let args = rev_args visit e in
    let n = size fvars in
    let extra = Array.length args - n in
    scopes := Hashtbl.create 16 :: !scopes;
    let names = Array.init n (fun i -> field (element fvars i) 0) in
    let saved = Array.map (Names.find_opt subst) names in
    Array.iteri (fun i x ->
      Names.replace subst x {depth = !depth; scope = scope (); value = args.(Array.length args - 1 - i)}) names;
    let v = match assignment st p with
      | Some v -> visit v
      | None -> fail "instantiateMVars: pending metavariable is not assigned" in
    (match !scopes with
     | top :: (below :: _ as rest) ->
         let level = List.length rest - 1 in
         Hashtbl.iter (fun key (r,rs) ->
           if rs <= level && not (Hashtbl.mem below key) then Hashtbl.replace below key (r,rs)) top;
         scopes := rest
     | _ -> ());
    result_scope := min !result_scope (scope ());
    Array.iteri (fun i x -> match saved.(i) with
      | None -> Names.remove subst x
      | Some b -> Names.replace subst x b) names;
    apply_beta st v (Array.sub args 0 extra) in
  visit e

let resolve name : (context -> value list -> value option) option =
  match name with
  | "Lean.instantiateExprMVarsImp" -> Some (fun ctx -> function
      | [m;e] ->
          let st = {ctx;mctx=m} in
          let e1,again = direct st e in
          let e2 = if again then delayed st e1 else e1 in
          Some (obj 0 [|st.mctx;e2|])
      | _ -> None)
  | "Lean.instantiateLevelMVarsImp" -> Some (fun ctx -> function
      | [m;l] ->
          let st = {ctx;mctx=m} in
          let l' = level_visitor st l in
          Some (obj 0 [|st.mctx;l'|])
      | _ -> None)
  | _ -> None
