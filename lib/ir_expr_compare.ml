(* Comparisons of Lean IR expressions and their cached data follow
   expr_eq_fn.cpp, expr_lt.cpp and level.cpp. *)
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
  (* Lean 4.37 lean_expr_mk_app_data: a 32-bit mix of the two hashes. *)
  let low32 x = Int64.to_int (Int64.logand x 0xffffffffL) in
  let h = Int64.of_int (Hash64.mix32 (low32 f) (low32 a)) in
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

(* Expr.equal includes binder names and infos. Expr.eqv ignores them.
   A hash mismatch settles inequality, a match still requires the fields.
   Only recursive comparisons need a table. In an acyclic expression the
   root cannot recur, so it needs neither a key nor a table entry. *)
exception Out_of_budget

(* Lean 4.37 eqvBudgeted and equalBudgeted: each compound comparison the
   table does not settle costs one unit, and a string literal its byte
   length; running out answers undef. Uncapped comparisons pass None. *)
let charge budget n = match budget with
  | None -> ()
  | Some left -> left := !left - n; if !left < 0 then raise Out_of_budget

let rec equal_node ?budget ctx ~binders seen a b =
  same a b ||
  (hash a = hash b && tag a = tag b &&
   match tag a with
   | 0 -> nat_eq (field a 0) (field b 0)
   | 1 | 2 -> name_eq (field a 0) (field b 0)
   | 3 -> level_eq (field a 0) (field b 0)
   | 4 -> name_eq (field a 0) (field b 0) && levels_eq (field a 1) (field b 1)
   | 9 ->
       (match budget with
        | Some _ when tag (field a 0) = 1 && is_string (field (field a 0) 0) ->
            charge budget (String.length (to_string (field (field a 0) 0)))
        | _ -> ());
       lit_eq (field a 0) (field b 0)
   | k ->
       match seen with
       | Null -> charge budget 1; equal_children ?budget ctx ~binders (Hashtbl.create 16) k a b
       | This pairs ->
           let key = address a, address b in
           Hashtbl.mem pairs key ||
           (charge budget 1;
            equal_children ?budget ctx ~binders pairs k a b &&
            (Hashtbl.add pairs key (); true)))

and equal_children ?budget ctx ~binders pairs k a b =
  let eq x y = equal_node ?budget ctx ~binders (This pairs) x y in
  let child i = eq (field a i) (field b i) in
  let names () = name_eq (field a 0) (field b 0) in
  match k with
  | 5 ->
      let rec spine x y =
        same x y ||
        (if tag x <> app then eq x y
         else tag y = app && eq (field x 1) (field y 1)
              && spine (field x 0) (field y 0)) in
      child 1 && spine (field a 0) (field b 0)
  | 6 | 7 ->
      child 1 && child 2 && (not binders || (names () && byte a 8 = byte b 8))
  | 8 ->
      child 1 && child 2 && child 3 && byte a 8 = byte b 8
      && (not binders || names ())
  | 10 -> child 1 && kvmap_eq ctx (field a 0) (field b 0)
  | 11 -> child 2 && names () && nat_eq (field a 1) (field b 1)
  | _ -> assert false

let equal ctx ~binders a b = equal_node ctx ~binders Null a b

(* Some answer, or None when the budget ran out. *)
let equal_budgeted ctx ~binders ~budget a b =
  match equal_node ~budget:(ref budget) ctx ~binders Null a b with
  | r -> Some r
  | exception Out_of_budget -> None

(* The total orders Expr.lt (structural) and Expr.quickLt (hashes
   first). *)
let rec less ctx ~use_hash a b =
  let eq x y = equal ctx ~binders:false x y in
  let lt = less ctx ~use_hash in
  if same a b then false
  else if tag a <> tag b then tag a < tag b
  else if use_hash && hash a <> hash b then hash a < hash b
  else if eq a b then false
  else match tag a with
    | 9 -> lit_lt (field a 0) (field b 0)
    | 0 -> nat_lt (field a 0) (field b 0)
    | 10 -> if not (eq (field a 1) (field b 1)) then lt (field a 1) (field b 1)
            else kvmap_lt ctx (field a 0) (field b 0)
    | 11 -> if not (eq (field a 2) (field b 2)) then lt (field a 2) (field b 2)
            else if not (name_eq (field a 0) (field b 0)) then name_compare (field a 0) (field b 0) < 0
            else nat_lt (field a 1) (field b 1)
    | 4 -> if not (name_eq (field a 0) (field b 0)) then name_compare (field a 0) (field b 0) < 0
           else levels_lt ~use_hash (field a 1) (field b 1)
    | 5 | 6 | 7 -> let i,j = if tag a = app then 0,1 else 1,2 in
             if not (eq (field a i) (field b i)) then lt (field a i) (field b i)
             else lt (field a j) (field b j)
    | 8 -> if byte a 8 <> byte b 8 then byte a 8 < byte b 8
           else if not (eq (field a 1) (field b 1)) then lt (field a 1) (field b 1)
           else if not (eq (field a 2) (field b 2)) then lt (field a 2) (field b 2)
           else lt (field a 3) (field b 3)
    | 3 -> level_lt ~use_hash (field a 0) (field b 0)
    | _ -> name_compare (field a 0) (field b 0) < 0
