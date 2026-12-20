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
       && tag a = tag b && Int64.equal (box64 (u64_of a 0)) (box64 (u64_of b 0))
       && atom_eq (field_of a 1) (field_of b 1)
       && name_eq (field_of a 0) (field_of b 0)

(* A name's stored hash; the anonymous name is a scalar. *)
let name_hash v = if is_num v then 1723 else Int64.to_int (box64 (u64_of v 0))

(* Tables keyed by name, with Lean's name equality and stored hash. *)
module Names = Hashtbl.Make (struct
  type t = value
  let equal = name_eq
  let hash = name_hash
end)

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
   word as the first scalar. Its readers are inline and take the word
   unboxed, so it is never boxed. *)
let field = field_of
(* Level zero is a scalar: depth 0, and its hash is only compared with
   another zero's. *)
let[@inline] data v = if is_num v then 0L else box64 (u64_of v 0)
let byte = u8_of
let[@inline] bits d lo n = Int64.to_int (Int64.shift_right_logical d lo) land (1 lsl n - 1)
let[@inline] hash v = bits (data v) 0 32
let[@inline] loose_range e = bits (data e) 44 20
let[@inline] has_fvar e = bits (data e) 40 1 = 1
let[@inline] has_mvar e = bits (data e) 41 2 <> 0
let[@inline] level_depth l = bits (data l) 40 24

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

(* Lean 4.37 lean_expr_mk_app_data: a 32-bit mix of the two hashes. *)
let[@inline] mk_app_data_word f a =
  let depth d = bits d 32 8 and range d = bits d 44 20 in
  let low32 x = Int64.to_int (Int64.logand x 0xffffffffL) in
  let h = Int64.of_int (Hash64.mix32 (low32 f) (low32 a)) in
  let sl = Int64.shift_left in
  Int64.logor (Int64.logand (Int64.logor f a) (sl 15L 40))
    (Int64.logor h (Int64.logor (sl (Int64.of_int (min 255 (max (depth f) (depth a) + 1))) 32)
                      (sl (Int64.of_int (max (range f) (range a))) 44)))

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

(* Budgeted comparison (Lean 4.37's budgeted_expr_eq_fn in
   expr_eq_fn.cpp): a meter holds the units left, and running out
   answers undef. Uncapped comparisons pass no meter. *)
exception Out_of_budget
type meter = { mutable left : int }
let charge meter n = match meter with
  | None -> ()
  | Some m -> if n > m.left then raise Out_of_budget else m.left <- m.left - n

(* A string's bytes are charged only when pointer and length leave
   equality open. *)
let string_eq meter a b = match meter with
  | None -> atom_eq a b
  | Some _ ->
      same a b ||
      let x = to_string a and y = to_string b in
      String.length x = String.length y && (charge meter (String.length x); String.equal x y)

(* Syntax metadata is charged by its unfolded size before comparison:
   object fields, array elements, string bytes with Lean's terminator
   and the limbs of naturals beyond Lean's scalars (2^63). *)
let rec charge_payload meter v =
  if is_num v then begin
    let bits = Z.numbits (to_z v) in
    if bits > 63 then charge meter (8 * ((bits + 63) / 64))
  end
  else if is_string v then charge meter (String.length (to_string v) + 1)
  else if is_array v then begin
    let xs = to_array v in
    charge meter (Array.length xs); Array.iter (charge_payload meter) xs
  end
  else if is_ctor v then begin
    let n = nfields v in
    charge meter n; for i = 0 to n - 1 do charge_payload meter (field v i) done
  end
  else raise Out_of_budget

(* Metadata maps are lists of (name, value); values compare by Lean's
   own equality. A meter charges each entry not settled by a shared
   tail. Data values: ofString, ofBool, ofName, ofNat, ofInt, ofSyntax. *)
let rec kvmap_eq ?meter (ctx:context) a b =
  if is_num a || is_num b then is_num a && is_num b
  else
      same a b ||
      (charge meter 1;
       let x = field a 0 and y = field b 0 in
       name_eq (field x 0) (field y 0)
       && data_value_eq ?meter ctx (field x 1) (field y 1)
       && kvmap_eq ?meter ctx (field a 1) (field b 1))

and data_value_eq ?meter ctx a b =
  same a b ||
  (tag a = tag b &&
   match tag a with
   | 0 -> string_eq meter (field a 0) (field b 0)
   | t ->
       if t = 5 && Option.is_some meter then (charge_payload meter a; charge_payload meter b);
       to_bool (ctx.call "Lean.DataValue.beqExp" [a;b]))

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
(* With a meter, as budgeted_expr_eq_fn: every comparison of a constant
   or compound node that the pair table does not settle costs one unit,
   and so does each further application along a spine, which is walked
   without pointer checks. Variables, sorts and literals are free. *)
let rec equal_node ?meter ctx ~binders seen a b =
  match in_place a, in_place b, meter with
  | This r1, This r2, None ->
      (try in_place_eq ctx ~binders seen r1 (in_place_at a) r2 (in_place_at b)
       with Region.Not_in_place -> equal_view ctx ~binders seen a b)
  | _ -> equal_view ?meter ctx ~binders seen a b

and equal_view ?meter ctx ~binders seen a b =
  same a b ||
  (hash a = hash b && tag a = tag b &&
   match tag a with
   | 0 -> nat_eq (field a 0) (field b 0)
   | 1 | 2 -> name_eq (field a 0) (field b 0)
   | 3 -> level_eq (field a 0) (field b 0)
   | 9 ->
       let x = field a 0 and y = field b 0 in
       tag x = tag y && (if tag x = 1 then string_eq meter (field x 0) (field y 0) else lit_eq x y)
   | k ->
       match seen with
       | Null -> charge meter 1; equal_children ?meter ctx ~binders (Address_pairs.create 16) k a b
       | This pairs ->
           let key = address a, address b in
           Address_pairs.mem pairs key ||
           (charge meter 1;
            equal_children ?meter ctx ~binders pairs k a b &&
            (Address_pairs.add pairs key (); true)))

and equal_children ?meter ctx ~binders pairs k a b =
  let eq x y = equal_node ?meter ctx ~binders (This pairs) x y in
  let child i = eq (field a i) (field b i) in
  let names () = name_eq (field a 0) (field b 0) in
  match k with
  | 4 -> names () && levels_eq (field a 1) (field b 1)
  | 5 ->
      let rec spine x y =
        (Option.is_none meter && same x y) ||
        (if tag x <> app then eq x y
         else tag y = app && (charge meter 1; eq (field x 1) (field y 1))
              && spine (field x 0) (field y 0)) in
      child 1 && spine (field a 0) (field b 0)
  | 6 | 7 ->
      child 1 && child 2 && (not binders || (names () && byte a 8 = byte b 8))
  | 8 ->
      child 1 && child 2 && child 3 && byte a 8 = byte b 8
      && (not binders || names ())
  | 10 -> child 1 && kvmap_eq ?meter ctx (field a 0) (field b 0)
  | 11 -> child 2 && names () && nat_eq (field a 1) (field b 1)
  | _ -> assert false

(* Two compacted expressions compared where they lie (Region): as
   equal_view without a meter, reading no view per node. Names, levels
   and literals compare as object graphs (Region.graph_equal): their
   cached data is a function of their structure, so that is Lean's
   equality of each. Metadata takes the view path. *)
and in_place_eq ctx ~binders seen r1 a1 r2 a2 =
  Region.address r1 a1 = Region.address r2 a2 ||
  (bits (Region.data_word r1 a1) 0 32 = bits (Region.data_word r2 a2) 0 32 &&
   let t = Region.tag r1 a1 in
   t = Region.tag r2 a2 &&
   match t with
   | 0 | 1 | 2 | 3 | 9 -> Region.field_equal r1 a1 0 r2 a2 0
   | 10 -> equal_view ctx ~binders seen (Region.view r1 a1) (Region.view r2 a2)
   | k ->
       match seen with
       | Null -> in_place_children ctx ~binders (Address_pairs.create 16) k r1 a1 r2 a2
       | This pairs ->
           let key = Region.address r1 a1, Region.address r2 a2 in
           Address_pairs.mem pairs key ||
           (in_place_children ctx ~binders pairs k r1 a1 r2 a2 &&
            (Address_pairs.add pairs key (); true)))

and in_place_child ctx ~binders pairs r1 a1 r2 a2 i =
  in_place_eq ctx ~binders (This pairs) (Region.child_region r1 a1 i) (Region.child_at r1 a1 i)
    (Region.child_region r2 a2 i) (Region.child_at r2 a2 i)

and in_place_children ctx ~binders pairs k r1 a1 r2 a2 =
  let names () = Region.field_equal r1 a1 0 r2 a2 0 in
  let byte8 () = Region.scalar_byte r1 a1 8 = Region.scalar_byte r2 a2 8 in
  match k with
  | 4 -> names () && Region.field_equal r1 a1 1 r2 a2 1
  | 5 ->
      in_place_child ctx ~binders pairs r1 a1 r2 a2 1
      && in_place_spine ctx ~binders pairs (Region.child_region r1 a1 0) (Region.child_at r1 a1 0)
           (Region.child_region r2 a2 0) (Region.child_at r2 a2 0)
  | 6 | 7 ->
      in_place_child ctx ~binders pairs r1 a1 r2 a2 1 && in_place_child ctx ~binders pairs r1 a1 r2 a2 2
      && (not binders || (names () && byte8 ()))
  | 8 ->
      in_place_child ctx ~binders pairs r1 a1 r2 a2 1 && in_place_child ctx ~binders pairs r1 a1 r2 a2 2
      && in_place_child ctx ~binders pairs r1 a1 r2 a2 3 && byte8 () && (not binders || names ())
  | 11 -> in_place_child ctx ~binders pairs r1 a1 r2 a2 2 && names () && Region.field_equal r1 a1 1 r2 a2 1
  | _ -> assert false

(* An application spine, as equal_view's: arguments pairwise, without
   the pair table, down to the heads. *)
and in_place_spine ctx ~binders pairs r1 a1 r2 a2 =
  Region.address r1 a1 = Region.address r2 a2 ||
  (if Region.tag r1 a1 <> app then in_place_eq ctx ~binders (This pairs) r1 a1 r2 a2
   else Region.tag r2 a2 = app && in_place_child ctx ~binders pairs r1 a1 r2 a2 1
        && in_place_spine ctx ~binders pairs (Region.child_region r1 a1 0) (Region.child_at r1 a1 0)
             (Region.child_region r2 a2 0) (Region.child_at r2 a2 0))

let equal ctx ~binders a b = equal_node ctx ~binders Null a b

(* Some answer, or None when the budget ran out. As in Lean, the units
   spent count as heartbeats. *)
let equal_budgeted ctx ~binders ~budget a b =
  let m = {left=budget} in
  let result = match equal_node ~meter:m ctx ~binders Null a b with
    | r -> Some r
    | exception Out_of_budget -> None in
  let beats = Ir_heartbeat.here () in
  beats := !beats + (budget - m.left);
  result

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
