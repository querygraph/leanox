(* Lean's names, universe levels and expressions as the IR represents
   them, and the operations Lean's runtime implements natively on them:
   cached data, equality and order, instantiation and abstraction of
   bound variables, search and replacement. The semantics follow Lean
   4.36's C++ kernel (expr.cpp, level.cpp, instantiate.cpp,
   abstract.cpp, for_each_fn.cpp, replace_fn.cpp, expr_eq_fn.cpp,
   expr_lt.cpp), as slean ports them.

   New expressions are built by Lean's own constructors (the exported
   mk*Ex functions), so the hash and the cached data of an expression
   have one definition. A traversal remembers the subterms it has seen
   by identity (Ir_value.address), for the length of one call, as the
   C++ does by pointer. *)
open Ir_value

(* Atoms: name components and literals, each a string or a number.
   Atoms of different kinds are neither equal nor ordered. *)
let atom_eq x y =
  if is_string x then is_string y && String.equal (to_string x) (to_string y)
  else is_num x && is_num y && Z.equal (to_z x) (to_z y)
let atom_compare x y =
  if is_string x && is_string y then String.compare (to_string x) (to_string y)
  else if is_num x && is_num y then Z.compare (to_z x) (to_z y)
  else 0
let nat_eq a b = is_num a && atom_eq a b
let nat_lt a b = is_num a && atom_compare a b < 0

(* Names compare by stored hash, then component by component. *)
let rec name_eq a b = same a b ||
  if is_num a || is_num b then nat_eq a b
  else is_ctor a && is_ctor b
       && tag a = tag b && Int64.equal (u64_of a 0) (u64_of b 0)
       && atom_eq (field_of a 1) (field_of b 1)
       && name_eq (field_of a 0) (field_of b 0)

(* Name order: component by component from the root, numbers before
   strings, then by value; a prefix comes first. *)
let name_compare a b =
  let rec limbs acc n = if is_ctor n then limbs (n :: acc) (field_of n 0) else acc in
  let rec go = function
    | [],[] -> 0 | [],_ -> -1 | _,[] -> 1
    | x :: xs,y :: ys ->
        if tag x <> tag y then (if tag x = 1 then 1 else -1) else
        let c = atom_compare (field_of x 1) (field_of y 1) in
        if c <> 0 then c else go (xs,ys) in
  go (limbs [] a,limbs [] b)

(* The object view. Every level and expression carries its cached data
   word as the first scalar. *)
let field = field_of
(* Level zero is a scalar: depth 0, and its hash is only compared with
   another zero's. *)
let data v = if is_num v then 0L else u64_of v 0
let byte = u8_of
let bits d lo n = Int64.to_int (Int64.shift_right_logical d lo) land (1 lsl n - 1)
let hash v = bits (data v) 0 32
let loose_range e = bits (data e) 44 20
let has_fvar e = bits (data e) 40 1 = 1
let has_mvar e = bits (data e) 41 2 <> 0
let level_depth l = bits (data l) 40 24

(* Expression constructors, by tag. *)
let bvar = 0 and fvar = 1 and mvar = 2 and sort = 3 and const = 4 and app = 5
and lam = 6 and pi = 7 and let_ = 8 and lit = 9 and mdata = 10 and proj = 11

let small_index v = if is_num v && Z.fits_int (to_z v) then Some (to_int v) else None

(* lean_expr_mk_data and friends: pack the parts Lean computed. *)
let mk_data h range depth flags =
  match small_index range with
  | Some r when r >= 0 && r <= 0xfffff ->
      let ( + ) = Int64.add and sl = Int64.shift_left in
      of_uint64 (Int64.logand h 0xffffffffL + sl (Int64.of_int (min depth 255)) 32
           + sl (Int64.of_int flags) 40 + sl (Int64.of_int r) 44)
  | _ -> fail "too many bound variables"

let mk_app_data f a =
  let depth d = bits d 32 8 and range d = bits d 44 20 in
  let h = Int64.logand (Hash64.mix f a) 0xffffffffL in
  let sl = Int64.shift_left in
  of_uint64 (Int64.logor (Int64.logand (Int64.logor f a) (sl 15L 40))
         (Int64.logor h (Int64.logor (sl (Int64.of_int (min 255 (max (depth f) (depth a) + 1))) 32)
                           (sl (Int64.of_int (max (range f) (range a))) 44))))

let level_mk_data h depth has_mvar has_param =
  match small_index depth with
  | Some d when d >= 0 && d <= 0xffffff ->
      let sl = Int64.shift_left in
      of_uint64 (Int64.add (Int64.logand h 0xffffffffL)
             (Int64.add (sl (Int64.of_int has_mvar) 32)
                (Int64.add (sl (Int64.of_int has_param) 33) (sl (Int64.of_int d) 40))))
  | _ -> fail "universe level depth is too big"

(* Levels: zero, succ, max, imax, param, mvar. *)
let rec level_eq a b =
  same a b ||
  (tag a = tag b && hash a = hash b &&
   match tag a with
   | 0 -> true
   | 4 | 5 -> name_eq (field a 0) (field b 0)
   | 1 -> level_depth a = level_depth b && level_eq (field a 0) (field b 0)
   | _ -> level_depth a = level_depth b && level_eq (field a 0) (field b 0)
          && level_eq (field a 1) (field b 1))

let rec levels_eq a b =
  if is_num a || is_num b then is_num a && is_num b
  else level_eq (field a 0) (field b 0) && levels_eq (field a 1) (field b 1)

let rec level_lt ~use_hash a b =
  if same a b then false else
  let da = level_depth a and db = level_depth b in
  if da <> db then da < db
  else if tag a <> tag b then tag a < tag b
  else if use_hash && hash a <> hash b then hash a < hash b
  else if level_eq a b then false
  else match tag a with
    | 4 | 5 -> name_compare (field a 0) (field b 0) < 0
    | 1 -> level_lt ~use_hash (field a 0) (field b 0)
    | _ ->
        if not (level_eq (field a 0) (field b 0)) then level_lt ~use_hash (field a 0) (field b 0)
        else level_lt ~use_hash (field a 1) (field b 1)

let rec levels_lt ~use_hash a b =
  if is_num b then false
  else if is_num a then true
  else
      let x = field a 0 and y = field b 0 in
      if level_eq x y then levels_lt ~use_hash (field a 1) (field b 1) else level_lt ~use_hash x y

(* Literals: natVal, strVal. *)
let lit_eq a b = tag a = tag b && atom_eq (field a 0) (field b 0)
let lit_lt a b =
  if tag a <> tag b then tag a < tag b else atom_compare (field a 0) (field b 0) < 0

(* Metadata maps are lists of (name, value); values compare by Lean's
   own equality. *)
let rec kvmap_eq (ctx:context) a b =
  if is_num a || is_num b then is_num a && is_num b
  else
      same a b ||
      let x = field a 0 and y = field b 0 in
      name_eq (field x 0) (field y 0)
      && (same (field x 1) (field y 1) || to_bool (ctx.call "Lean.DataValue.beqExp" [field x 1;field y 1]))
      && kvmap_eq ctx (field a 1) (field b 1)

(* Data values: ofString, ofBool, ofName, ofNat, then others unordered. *)
let data_value_lt (ctx:context) a b =
  let get_bool d = to_bool (ctx.call "Lean.DataValue.getBoolEx" [d]) in
  if tag a <> tag b then tag a < tag b
  else if tag a = 1 then not (get_bool a) && get_bool b
  else match tag a with
    | 0 -> is_string (field a 0) && atom_compare (field a 0) (field b 0) < 0
    | 2 -> name_compare (field a 0) (field b 0) < 0
    | 3 -> nat_lt (field a 0) (field b 0)
    | _ -> false

let rec kvmap_lt ctx a b =
  if is_num b then false
  else if is_num a then true
  else
      if same a b then false else
      let x = field a 0 and y = field b 0 in
      let kv_lt x y =
        if not (name_eq (field x 0) (field y 0)) then name_compare (field x 0) (field y 0) < 0
        else data_value_lt ctx (field x 1) (field y 1) in
      if kv_lt x y then true else if kv_lt y x then false else kvmap_lt ctx (field a 1) (field b 1)

(* Structural equality; [binders] also compares binder names and infos
   (Expr.equal), otherwise it is alpha equivalence (Expr.eqv). Pairs of
   composite subterms found equal are remembered. *)
let equal ctx ~binders a b =
  let seen = Hashtbl.create 16 in
  let rec eq ~root a b =
    same a b ||
    (hash a = hash b && tag a = tag b &&
     match tag a with
     | 0 -> nat_eq (field a 0) (field b 0)
     | 9 -> lit_eq (field a 0) (field b 0)
     | 1 | 2 -> name_eq (field a 0) (field b 0)
     | 3 -> level_eq (field a 0) (field b 0)
     | k ->
         let key = (address a,address b) in
         (not root && Hashtbl.mem seen key) ||
         (let r = match k with
            | 10 -> eq ~root:false (field a 1) (field b 1) && kvmap_eq ctx (field a 0) (field b 0)
            | 11 -> eq ~root:false (field a 2) (field b 2) && name_eq (field a 0) (field b 0)
                    && nat_eq (field a 1) (field b 1)
            | 4 -> name_eq (field a 0) (field b 0) && levels_eq (field a 1) (field b 1)
            | 5 ->
                eq ~root:false (field a 1) (field b 1) &&
                let rec spine x y =
                  if tag x <> app then eq ~root:false x y
                  else tag y = app && eq ~root:false (field x 1) (field y 1)
                       && spine (field x 0) (field y 0) in
                spine (field a 0) (field b 0)
            | 6 | 7 ->
                eq ~root:false (field a 1) (field b 1) && eq ~root:false (field a 2) (field b 2)
                && (not binders || (name_eq (field a 0) (field b 0) && byte a 8 = byte b 8))
            | _ ->
                eq ~root:false (field a 1) (field b 1) && eq ~root:false (field a 2) (field b 2)
                && eq ~root:false (field a 3) (field b 3) && byte a 8 = byte b 8
                && (not binders || name_eq (field a 0) (field b 0)) in
          if r && not root then Hashtbl.replace seen key ();
          r)) in
  eq ~root:true a b

(* The total orders Expr.lt (structural) and Expr.quickLt (hashes
   first). *)
let rec less ctx ~use_hash a b =
  let same x y = equal ctx ~binders:false x y in
  let lt = less ctx ~use_hash in
  if same a b then false
  else if tag a <> tag b then tag a < tag b
  else if use_hash && hash a <> hash b then hash a < hash b
  else if same a b then false
  else match tag a with
    | 9 -> lit_lt (field a 0) (field b 0)
    | 0 -> nat_lt (field a 0) (field b 0)
    | 10 -> if not (same (field a 1) (field b 1)) then lt (field a 1) (field b 1)
            else kvmap_lt ctx (field a 0) (field b 0)
    | 11 -> if not (same (field a 2) (field b 2)) then lt (field a 2) (field b 2)
            else if not (name_eq (field a 0) (field b 0)) then name_compare (field a 0) (field b 0) < 0
            else nat_lt (field a 1) (field b 1)
    | 4 -> if not (name_eq (field a 0) (field b 0)) then name_compare (field a 0) (field b 0) < 0
           else levels_lt ~use_hash (field a 1) (field b 1)
    | 5 | 6 | 7 -> let i,j = if tag a = app then 0,1 else 1,2 in
             if not (same (field a i) (field b i)) then lt (field a i) (field b i)
             else lt (field a j) (field b j)
    | 8 -> if byte a 8 <> byte b 8 then byte a 8 < byte b 8
           else if not (same (field a 1) (field b 1)) then lt (field a 1) (field b 1)
           else if not (same (field a 2) (field b 2)) then lt (field a 2) (field b 2)
           else lt (field a 3) (field b 3)
    | 3 -> level_lt ~use_hash (field a 0) (field b 0)
    | _ -> name_compare (field a 0) (field b 0) < 0

(* Type inference turns a lambda into a forall with the same binder. *)
let binding (ctx:context) ~lambda source d b =
  let ctor = if lambda then "Lean.mkLambdaEx" else "Lean.mkForallEx" in
  ctx.call ctor [field source 0;d;b;of_int (byte source 8)]

(* Rebuilding: a node whose children come back physically unchanged is
   kept, so sharing and pointer equality survive a traversal. *)
let rebuild (ctx:context) e children =
  let f i = field e i in
  let changed = List.exists2 (fun i c -> not (same (f i) c)) in
  match tag e,children with
  | 10,[x] -> if changed [1] children then ctx.call "Lean.mkMDataEx" [f 0;x] else e
  | 11,[x] -> if changed [2] children then ctx.call "Lean.mkProjEx" [f 0;f 1;x] else e
  | 5,[g;x] -> if changed [0;1] children then ctx.call "Lean.mkAppEx" [g;x] else e
  | (6|7) as k,[d;b] ->
      if changed [1;2] children then
        binding ctx ~lambda:(k = lam) e d b
      else e
  | 8,[t;v;b] ->
      if changed [1;2;3] children then ctx.call "Lean.mkLetEx" [f 0;t;v;b;of_int (byte e 8)] else e
  | _ -> e

(* The children of a node with the binder depth each one sits under. *)
let children e = match tag e with
  | 10 -> [1,0] | 11 -> [2,0] | 5 -> [0,0;1,0] | 6 | 7 -> [1,0;2,1] | 8 -> [1,0;2,0;3,1]
  | _ -> []

(* replace_rec_fn: [f e offset] may answer for a subterm; otherwise its
   children are replaced, under one more binder in a body. *)
let replace ctx f e =
  let cache = Hashtbl.create 64 in
  let rec go e offset =
    let key = (address e,offset) in
    match Hashtbl.find_opt cache key with
    | Some r -> r
    | None ->
        let r = match f e offset with
          | Some r -> r
          | None ->
              rebuild ctx e (List.map (fun (i,d) -> go (field e i) (offset + d)) (children e)) in
        Hashtbl.replace cache key r;
        r in
  go e 0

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
  let seen = Hashtbl.create 64 in
  let rec visit e =
    let k = tag e in
    if k = const || k = bvar || k = sort then ignore (f e)
    else if not (Hashtbl.mem seen (address e)) then begin
      Hashtbl.replace seen (address e) ();
      if f e then
        if k = app && not partial then (spine (field e 0); visit (field e 1))
        else List.iter (fun (i,_) -> visit (field e i)) (children e)
    end
  and spine e = if tag e = app then (spine (field e 0); visit (field e 1)) else visit e in
  visit e

let has_loose_bvar e i =
  let found = ref false in
  let seen = Hashtbl.create 64 in
  let rec visit e offset =
    let n = i + offset in
    if !found || n >= loose_range e then ()
    else if tag e = bvar then found := nat_eq (field e 0) (of_int n)
    else if not (Hashtbl.mem seen (address e,offset)) then begin
      Hashtbl.replace seen (address e,offset) ();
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
  | "Lean.Expr.data" -> Some (fun _ -> function [e] -> ok (of_uint64 (data e)) | _ -> None)
  | "Lean.Expr.mkData" -> Some (fun _ -> function
      | [h;r;d;a;b;c;e] ->
          ok (mk_data (to_uint64 h) r (to_int d)
                (to_int a + 2 * to_int b + 4 * to_int c + 8 * to_int e))
      | _ -> None)
  | "Lean.Expr.mkAppData" -> Some (fun _ -> function
      | [f;a] -> ok (mk_app_data (to_uint64 f) (to_uint64 a)) | _ -> None)
  | "Lean.Level.mkData" -> Some (fun _ -> function
      | [h;d;m;p] -> ok (level_mk_data (to_uint64 h) d (to_int m) (to_int p))
      | _ -> None)
  | "Lean.Level.beq" -> Some (fun _ -> function [a;b] -> ok (of_bool (level_eq a b)) | _ -> None)
  | "Lean.Expr.eqv" -> Some (fun ctx -> function
      | [a;b] -> ok (of_bool (equal ctx ~binders:false a b)) | _ -> None)
  | "Lean.Expr.equal" -> Some (fun ctx -> function
      | [a;b] -> ok (of_bool (equal ctx ~binders:true a b)) | _ -> None)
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
