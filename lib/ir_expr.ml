(* Expression traversal and reconstruction follow instantiate.cpp,
   abstract.cpp, for_each_fn.cpp and replace_fn.cpp.

   New expressions are built by Lean's own constructors (the exported
   mk*Ex functions), so the hash and the cached data of an expression
   have one definition. A traversal remembers the subterms it has seen
   by identity (Ir_value.address), for the length of one call, as the
   C++ does by pointer. *)
open Ir_value

include Ir_expr_compare

(* Type inference turns a lambda into a forall with the same binder. *)
let binding (ctx:context) ~lambda source d b =
  let ctor = if lambda then "Lean.mkLambdaEx" else "Lean.mkForallEx" in
  ctx.call ctor [field source 0;d;b;of_int (byte source 8)]

(* Keep the old node when its children are physically unchanged.
   Application spines and kernel query results can supply these children
   directly, without going through a general traversal. *)
let rebuild_app (ctx:context) e g x =
  if same g (field e 0) && same x (field e 1) then e
  else ctx.call "Lean.mkAppEx" [g;x]

let rebuild_let (ctx:context) e t v b =
  if same t (field e 1) && same v (field e 2) && same b (field e 3) then e
  else ctx.call "Lean.mkLetEx" [field e 0;t;v;b;of_int (byte e 8)]

(* Visit left to right. Only the body of a binder sees another variable.
   Keep results in locals instead of building a list at every node. *)
let map_children (ctx:context) e depth visit =
  let child i = visit depth (field e i) in
  let body i = visit (depth + 1) (field e i) in
  match tag e with
  | 5 ->
      let g = child 0 in
      rebuild_app ctx e g (child 1)
  | (6 | 7) as k ->
      let d = child 1 in
      let b = body 2 in
      if same d (field e 1) && same b (field e 2) then e
      else binding ctx ~lambda:(k = lam) e d b
  | 8 ->
      let t = child 1 in
      let v = child 2 in
      rebuild_let ctx e t v (body 3)
  | 10 ->
      let x = child 1 in
      if same x (field e 1) then e else ctx.call "Lean.mkMDataEx" [field e 0;x]
  | 11 ->
      let x = child 2 in
      if same x (field e 2) then e else ctx.call "Lean.mkProjEx" [field e 0;field e 1;x]
  | _ -> e

(* The children of a node with the binder depth each one sits under. *)
let children e = match tag e with
  | 10 -> [1,0] | 11 -> [2,0] | 5 -> [0,0;1,0] | 6 | 7 -> [1,0;2,1] | 8 -> [1,0;2,0;3,1]
  | _ -> []

(* The root cannot reappear below itself. A shared subterm can occur
   at several binder depths, each with its own replacement. *)
let replace ctx f e =
  let cache = Address_pairs.create 16 in
  let rec descend e depth =
    match f e depth with
    | Some r -> r
    | None -> map_children ctx e depth visit
  and visit depth e =
    let key = address e, depth in
    match Address_pairs.find_opt cache key with
    | Some r -> r
    | None ->
        let r = descend e depth in
        Address_pairs.add cache key r;
        r in
  descend e 0

let mk_bvar (ctx:context) n = ctx.call "Lean.mkBVarEx" [of_z n]

(* Lift or lower the loose bound variables at or above [s] by [d]. *)
let shift ctx ~up e s d =
  if d = 0 || s >= loose_range e then e
  else replace ctx (fun m offset ->
    let s1 = s + offset in
    if s1 >= loose_range m then Some m
    else if tag m = bvar then
      (let i = field m 0 in
       if is_num i && Z.geq (to_z i) (Z.of_int s1) then
         Some (mk_bvar ctx ((if up then Z.add else Z.sub) (to_z i) (Z.of_int d)))
       else None)
    else None) e

(* Substitute [subst] for the loose bound variables 0 .. n-1, counted
   from the end of [subst] if [rev], lowering the others by n. *)
let instantiate ctx ~rev e subst =
  let n = Array.length subst in
  if loose_range e = 0 || (n = 0 && not rev) then e
  else replace ctx (fun m offset ->
    if offset >= loose_range m then Some m
    else if tag m = bvar then
      (let i = field m 0 in
       if not (is_num i && Z.geq (to_z i) (Z.of_int offset)) then None
       else
         let i = to_z i in
         if Z.lt i (Z.of_int (offset + n)) then
           let v = Z.to_int i - offset in
           Some (shift ctx ~up:true subst.(if rev then n - v - 1 else v) 0 offset)
         else Some (mk_bvar ctx (Z.sub i (Z.of_int n))))
    else None) e

(* Replace the free or meta variables among the first [n] of [xs] by
   bound variables, the last one innermost. *)
let abstract ctx e n xs =
  if not (has_fvar e || has_mvar e) then e
  else replace ctx (fun m offset ->
    if not (has_fvar m || has_mvar m) then Some m
    else
      let k = tag m in
      if k = fvar || k = mvar then
        let rec find i =
          if i < 0 then None
          else let v = xs.(i) in
            if tag v = k && name_eq (field v 0) (field m 0) then
              Some (mk_bvar ctx (Z.of_int (offset + n - i - 1)))
            else find (i - 1) in
        find (n - 1)
      else None) e

(* for_each_fn: visit each subterm once, leaves every time; [f] says
   whether to go on into the children. Without [partial], the function
   of an application spine is not itself visited as a term. *)
let for_each ~partial f e =
  let seen = Addresses.create 64 in
  let rec visit e =
    let k = tag e in
    if k = const || k = bvar || k = sort then ignore (f e)
    else if not (Addresses.mem seen (address e)) then begin
      Addresses.replace seen (address e) ();
      if f e then
        if k = app && not partial then (spine (field e 0); visit (field e 1))
        else List.iter (fun (i,_) -> visit (field e i)) (children e)
    end
  and spine e = if tag e = app then (spine (field e 0); visit (field e 1)) else visit e in
  visit e

let has_loose_bvar e i =
  let found = ref false in
  let seen = Address_pairs.create 64 in
  let rec visit e offset =
    let n = i + offset in
    if !found || n >= loose_range e then ()
    else if tag e = bvar then found := nat_eq (field e 0) (of_int n)
    else if not (Address_pairs.mem seen (address e,offset)) then begin
      Address_pairs.replace seen (address e,offset) ();
      List.iter (fun (c,d) -> visit (field e c) (offset + d)) (children e)
    end in
  if loose_range e > 0 then visit e 0;
  !found

let find (ctx:context) ~ext p e =
  let found = ref None in
  for_each ~partial:(not ext) (fun e ->
    if !found <> None then false
    else match small_index (ctx.apply p [e]) with
      | Some 0 -> if ext then (found := Some e; false) else true
      | Some 1 -> if ext then true else (found := Some e; false)
      | _ -> false) e;
  of_option !found

(* Expr.replaceImpl: a Lean function may answer for each subterm. *)
let replace_with (ctx:context) f e =
  replace ctx (fun m _ -> to_option (ctx.apply f [m])) e

(* Lean 4.37 instantiateLevelParamsImpl: instantiateLevelParamsCore with
   getParamSubst, the first parameter of that name taking effect, through
   the same update functions, so unchanged parts stay shared. *)
let instantiate_level_params (ctx:context) e names levels =
  let has_level_param e = bits (data e) 43 1 = 1 and has_param u = bits (data u) 33 1 = 1 in
  let rec subst ns us n =
    if is_ctor ns && is_ctor us then
      if name_eq (field ns 0) n then Some (field us 0) else subst (field ns 1) (field us 1) n
    else None in
  (* The update!Impl functions: keep the node when its parts are the
     same objects; max and imax still simplify, as Lean's do. *)
  let pair simp mk u a b =
    let x = field u 0 and y = field u 1 in
    if a == x && b == y then ctx.call simp [a;b;u] else ctx.call mk [a;b] in
  let rec level u =
    if is_num u || not (has_param u) then u else
    match tag u with
    | 1 -> let v = level (field u 0) in
        if v == field u 0 then u else ctx.call "Lean.mkLevelSucc" [v]
    | 2 -> pair "Lean.simpLevelMax'" "Lean.mkLevelMax'" u (level (field u 0)) (level (field u 1))
    | 3 -> pair "Lean.simpLevelIMax'" "Lean.mkLevelIMax'" u (level (field u 0)) (level (field u 1))
    | 4 -> Option.value (subst names levels (field u 0)) ~default:u
    | _ -> u in
  let rec level_list l = if is_ctor l then obj 1 [|level (field l 0);level_list (field l 1)|] else l in
  let rec same_list a b =
    if is_ctor a && is_ctor b then field a 0 == field b 0 && same_list (field a 1) (field b 1)
    else is_ctor a = is_ctor b in
  replace ctx (fun m _ ->
    if not (has_level_param m) then Some m
    else if tag m = const then
      let us = level_list (field m 1) in
      Some (if same_list us (field m 1) then m else ctx.call "Lean.mkConst" [field m 0;us])
    else if tag m = sort then
      let u = level (field m 0) in
      Some (if u == field m 0 then m else ctx.call "Lean.mkSort" [u])
    else None) e

(* The kernel and profiler print raw name components, including
   explicit empty components and numerical suffixes. *)
let print_name (add @ local) n =
  let rec components n =
    let p = field n 0 in
    if not (is_num p) then (components p; add ".");
    let c = field n 1 in
    if is_num c then add (Z.to_string (to_z c))
    else if is_string c then add (match Ir_value.to_string c with "" -> "«»" | s -> s) in
  if is_num n then add "[anonymous]" else components n [@nontail]

(* Expr.dbgToString: the kernel's printer (Lean 4.36 print.cpp). Bound
   variables of binders are opened as free variables named after the
   binder, made unique against the names used in the body. *)
let to_string (ctx:context) e =
  let b = Buffer.create 64 in
  let add = Buffer.add_string b in
  let anonymous = is_num in
  let prefix n = field n 0 in
  let atomic_name n = anonymous n || anonymous (prefix n) in
  let numeral n = not (anonymous n) && tag n = 2 in
  let nat v = if is_num v then Z.to_string (to_z v) else "?" in
  let name n = print_name add n in
  let escaped s =
    let s = match String.index_opt s '\000' with Some i -> String.sub s 0 i | None -> s in
    for i = 0 to String.length s - 1 do
      if s.[i] = '"' then Buffer.add_char b '\\';
      Buffer.add_char b s.[i]
    done in
  let string v = if is_string v then escaped (Ir_value.to_string v) in
  let rec explicit l = match tag l with 0 -> true | 1 -> explicit (field l 0) | _ -> false in
  let rec level l =
    if explicit l then add (string_of_int (level_depth l))
    else match tag l with
      | 4 -> name (field l 0)
      | 5 -> add "?"; name (field l 0)
      | 1 -> add "succ "; level_child (field l 0)
      | k ->
          add (if k = 2 then "max " else "imax ");
          level_child (field l 0);
          let rec rest l =
            if tag (field l 1) = k then (add " "; level_child (field (field l 1) 0); rest (field l 1))
            else (add " "; level_child (field l 1)) in
          rest l [@nontail]
  and level_child l =
    if explicit l || tag l = 4 || tag l = 5 then level l else (add "("; level l; add ")") in
  let root n =
    let rec go n = if not (anonymous n) && not (anonymous (prefix n)) then go (prefix n) else n in go n in
  let used t n =
    let found = ref false in
    for_each ~partial:true (fun e ->
      if !found then false
      else if (tag e = const && name_eq (root (field e 0)) n) || (tag e = fvar && name_eq (field e 0) n)
      then (found := true; false)
      else true) t;
    !found in
  let mk_str p s = ctx.call "Lean.Name.mkStr" [p;of_string s] in
  let fresh body n =
    let rec numerical n = if atomic_name n then numeral n else numerical (prefix n) in
    let n = if numerical n then mk_str unit "x" else n in
    let rec pick r i = if used body r then pick (ctx.call "Lean.Name.appendIndexAfter" [n;of_int i]) (i + 1) else r in
    let n = pick n 1 in
    let c = ctx.call "Lean.mkFVarEx" [n] in
    instantiate ctx ~rev:false body [|c|],c in
  let rec fix_name a =
    if atomic_name a then (if numeral a then mk_str unit "M" else a)
    else
      let p = fix_name (prefix a) in
      if name_eq p (prefix a) then a
      else ctx.call (if numeral a then "Lean.Name.mkNum" else "Lean.Name.mkStr") [p;field a 1] in
  let rec atomic a = match tag a with
    | 4 | 3 | 0 | 9 | 2 | 1 -> true
    | 11 -> atomic (field a 2)
    | _ -> false in
  let arrow t =
    tag t = pi && byte t 8 = 0 &&
    (if loose_range t > 0 then not (has_loose_bvar (field t 2) 0) else loose_range (field t 2) = 0) in
  let rec print a =
    match tag a with
    | 2 -> add "?"; name (fix_name (field a 0))
    | 1 -> name (field a 0)
    | 10 ->
        add "[mdata ";
        list_iter (fun kv ->
          name (field kv 0); add ":";
          let v = field kv 1 in
          (match tag v,v with
           | 1,_ -> add (if ctx.call "Lean.DataValue.getBoolEx" [v] <> unit then "1" else "0")
           | 2,_ -> name (field v 0)
           | 3,_ -> add (nat (field v 0))
           | 0,_ -> string (field v 0)
           | _ -> ());
          add " ") (field a 0);
        print (field a 1); add "]"
    | 11 -> child (field a 2); add "."; add (let i = field a 1 in if is_num i then Z.to_string (Z.succ (to_z i)) else "?")
    | 0 -> add "#"; add (nat (field a 0))
    | 4 ->
        name (field a 0);
        let ls = field a 1 in
        if not (is_num ls) then begin
          add ".{"; let first = ref true in
          list_iter (fun l -> if not !first then add ", "; first := false; level l) ls; add "}"
        end
    | 5 -> if tag (field a 0) = app then print (field a 0) else child (field a 0); add " "; child (field a 1)
    | 8 ->
        add (if byte a 8 <> 0 then "have " else "let ");
        let body,n = fresh (field a 3) (field a 0) in
        print n; add " : "; print (field a 1); add " := "; print (field a 2); add "; "; print body
    | 6 -> binding "fun" a true
    | 7 ->
        if not (arrow a) then binding "forall" a false
        else begin
          child (field a 1); add " -> ";
          let body = shift ctx ~up:false (field a 2) 1 1 in
          if atomic body || arrow body then print body else child body
        end
    | 3 ->
        let l = field a 0 in
        if tag l = 0 then add "Prop"
        else if tag l = 1 && tag (field l 0) = 0 then add "Type"
        else if tag l = 1 then (add "Type.{"; level (field l 0); add "}")
        else (add "Sort.{"; level l; add "}")
    | _ ->
        let v = field a 0 in
        if tag v = 0 then add (nat (field v 0))
        else (add "\""; string (field v 0); add "\"")
  and child a = if atomic a then print a else (add "("; print a; add ")")
  and binding word e lambda =
    let k = tag e in
    add word;
    let rec go e =
      if tag e = k && not (arrow e) then begin
        add " ";
        let body,n = fresh (field e 2) (field e 0) in
        let o,c = match byte e 8 with 1 -> "{","}" | 3 -> "[","]" | 2 -> "{{","}}" | _ -> "(",")" in
        add o; print n; add " : "; print (field e 1); add c;
        go body
      end else (add (if lambda then " => " else ", "); print e) in
    go e [@nontail]
  and list_iter f l = if is_ctor l then (f (field l 0); list_iter f (field l 1)) in
  print e;
  Buffer.contents b

let resolve name : (context -> value list -> value option) option =
  let ok = Option.some in
  let range what b e subst =
    let s = to_array subst in
    match small_index b,small_index e with
    | Some b,Some e when 0 <= b && b <= e && e <= Array.length s -> Array.sub s b (e - b)
    | _ -> fail "invalid range for Expr.%s" what in
  let index v = match small_index v with Some n when n >= 0 && n < 1 lsl 31 -> Some n | _ -> None in
  match name with
  | "Lean.Expr.mkData" -> Some (fun _ -> function
      | [h;r;d;a;b;c;e] ->
          ok (mk_data (to_uint64 h) r (to_int d)
                (to_int a + 2 * to_int b + 4 * to_int c + 8 * to_int e))
      | _ -> None)
  | "Lean.Level.mkData" -> Some (fun _ -> function
      | [h;d;m;p] -> ok (level_mk_data (to_uint64 h) d (to_int m) (to_int p))
      | _ -> None)
  | "Lean.Expr.eqv" -> Some (fun ctx -> function
      | [a;b] -> ok (of_bool (equal ctx ~binders:false a b)) | _ -> None)
  | "Lean.Expr.equal" -> Some (fun ctx -> function
      | [a;b] -> ok (of_bool (equal ctx ~binders:true a b)) | _ -> None)
  | "Lean.Expr.eqvBudgeted" | "Lean.Expr.equalBudgeted" ->
      let binders = name = "Lean.Expr.equalBudgeted" in
      Some (fun ctx -> function
        | [a;b;n] ->
            let budget = match small_index n with Some n -> n | None -> max_int in
            let lbool = match equal_budgeted ctx ~binders ~budget a b with
              | Some false -> 0 | Some true -> 1 | None -> 2 in
            ok (of_int lbool) (* a BaseIO result is the value itself *)
        | _ -> None)
  | "_private.Lean.Util.InstantiateLevelParams.0.Lean.Expr.instantiateLevelParamsImpl" ->
      Some (fun ctx -> function
        | [e;names;levels] -> ok (instantiate_level_params ctx e names levels) | _ -> None)
  | "Lean.Expr.lt" -> Some (fun ctx -> function
      | [a;b] -> ok (of_bool (less ctx ~use_hash:false a b)) | _ -> None)
  | "Lean.Expr.quickLt" -> Some (fun ctx -> function
      | [a;b] -> ok (of_bool (less ctx ~use_hash:true a b)) | _ -> None)
  | "Lean.Expr.instantiate1" -> Some (fun ctx -> function
      | [e;s] -> ok (instantiate ctx ~rev:false e [|s|]) | _ -> None)
  | "Lean.Expr.instantiate" | "Lean.Expr.instantiateRev" ->
      let rev = name = "Lean.Expr.instantiateRev" in
      Some (fun ctx -> function [e;s] -> ok (instantiate ctx ~rev e (to_array s)) | _ -> None)
  | "Lean.Expr.instantiateRange" | "Lean.Expr.instantiateRevRange" ->
      let rev = name = "Lean.Expr.instantiateRevRange" in
      let what = if rev then "instantiateRevRange" else "instantiateRange" in
      Some (fun ctx -> function [e;b;f;s] -> ok (instantiate ctx ~rev e (range what b f s)) | _ -> None)
  | "Lean.Expr.abstract" -> Some (fun ctx -> function
      | [e;xs] -> let xs = to_array xs in ok (abstract ctx e (Array.length xs) xs) | _ -> None)
  | "Lean.Expr.abstractRange" -> Some (fun ctx -> function
      | [e;n;xs] ->
          let xs = to_array xs in
          let n = match small_index n with Some n -> min n (Array.length xs) | None -> Array.length xs in
          ok (abstract ctx e n xs)
      | _ -> None)
  | "Lean.Expr.hasLooseBVar" -> Some (fun _ -> function
      | [e;i] -> ok (of_bool (match index i with Some i -> has_loose_bvar e i | None -> false))
      | _ -> None)
  | "Lean.Expr.lowerLooseBVars" | "Lean.Expr.liftLooseBVars" ->
      let up = name = "Lean.Expr.liftLooseBVars" in
      Some (fun ctx -> function
        | [e;s;d] ->
            ok (match index s,index d with
                | Some s,Some d when up || s >= d -> shift ctx ~up e s d
                | _ -> e)
        | _ -> None)
  | "Lean.Expr.findImpl?" | "Lean.Expr.findExtImpl?" ->
      let ext = name = "Lean.Expr.findExtImpl?" in
      Some (fun ctx -> function [p;e] -> ok (find ctx ~ext p e) | _ -> None)
  | "Lean.Expr.dbgToString" -> Some (fun ctx -> function [e] -> ok (of_string (to_string ctx e)) | _ -> None)
  | "Lean.Expr.replaceImpl" -> Some (fun ctx -> function
      | [f;e] -> ok (replace_with ctx f e) | _ -> None)
  | _ -> None
