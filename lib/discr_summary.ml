(* Per-module discrimination tree summaries (Lean 4.37).

   Lean imports instances and simp lemmas through a summary that each
   module stores beside its entries: the root children of the tree that
   inserting the module's entries in order builds, as
   Lean.Meta.DiscrTree.moduleRootsOf computes them. A module without a
   summary contributes none of its global entries. The trie follows
   DiscrTree.insertKeyValue node for node, so the tree that importing
   modules assemble from these roots is the one Lean builds itself. *)
open Env

type 'v trie =
  | Chain of discr_key * 'v trie
  | Node of 'v list * (discr_key * 'v trie) list
  (* The path of a value through keys.(i..), ending in a one value node. *)
  | Suffix of discr_key array * int * 'v

let name_lt a b = Lean_hash.quick_compare a b < 0

let rank = function
  | Star -> 0 | Other -> 1 | LitNat _ | LitStr _ -> 2 | FVarKey _ -> 3
  | ConstKey _ -> 4 | Arrow -> 5 | ProjKey _ -> 6

(* DiscrTree.Key.lt, a strict total order. *)
let key_lt a b = match a,b with
  | LitNat x, LitNat y -> Z.lt x y
  | LitNat _, LitStr _ -> true
  | LitStr x, LitStr y -> String.compare x y < 0
  | LitStr _, LitNat _ -> false
  | (FVarKey (m,x), FVarKey (n,y) | ConstKey (m,x), ConstKey (n,y)) ->
      name_lt m n || (m = n && x < y)
  | ProjKey (s,i,x), ProjKey (t,j,y) ->
      name_lt s t || (s = t && (i < j || (i = j && x < y)))
  | a,b -> rank a < rank b

let key_eq a b = not (key_lt a b) && not (key_lt b a)

let force = function
  | Suffix (ks,i,v) when i < Array.length ks -> Chain (ks.(i),Suffix (ks,i+1,v))
  | Suffix (_,_,v) -> Node ([v],[])
  | t -> t

(* Array.binInsertM on children sorted by key. *)
let rec bin_insert k merge add = function
  | [] -> [k,add ()]
  | (k',c) as child :: rest ->
      if key_lt k' k then child :: bin_insert k merge add rest
      else if key_lt k k' then (k,add ()) :: child :: rest
      else (k,merge c) :: rest

(* insertVal: an equal value is replaced where it stands. *)
let insert_value ~same vs v =
  if List.exists (same v) vs then List.map (fun w -> if same v w then v else w) vs
  else vs @ [v]

let rec insert ~same keys v i t =
  let tail () = Suffix (keys,i+1,v) in
  match force t with
  | Chain (k,c) when i >= Array.length keys -> Node ([v],[k,c])
  | Chain (k,c) when key_eq keys.(i) k -> Chain (k,insert ~same keys v (i+1) c)
  | Chain (k,c) -> Node ([],bin_insert keys.(i) (fun c -> c) tail [k,c])
  | Node (vs,cs) when i >= Array.length keys -> Node (insert_value ~same vs v,cs)
  | Node (vs,cs) -> Node (vs,bin_insert keys.(i) (insert ~same keys v (i+1)) tail cs)
  | Suffix _ -> assert false

(* The root children in the order of the last entry inserted under each. *)
let module_roots ~same entries =
  let roots = List.fold_left (fun roots (index,(keys,v)) ->
    if Array.length keys = 0 then invalid_arg "Discr_summary: empty key sequence";
    let k = keys.(0) in
    let rec go = function
      | [] -> [k,Suffix (keys,1,v),index]
      | (k',t,_) :: rest when key_eq k k' -> (k,insert ~same keys v 1 t,index) :: rest
      | root :: rest -> root :: go rest in
    go roots) [] (List.mapi (fun i e -> i,e) entries) in
  List.map (fun (k,t,_) -> k,t)
    (List.sort (fun (_,_,a) (_,_,b) -> Int.compare a b) roots)

(* ImportedDeclKeyedMap.sortOwned: sorted by key, the last entry of each. *)
let sort_owned ~lt owned =
  let indexed = List.mapi (fun i (k,v) -> i,k,v) owned in
  let order (i,a,_) (j,b,_) =
    if lt a b then -1 else if lt b a then 1 else Int.compare j i in
  let rec dedup = function
    | (_,a,_) as x :: ((_,b,_) :: _ as rest) when not (lt a b) && not (lt b a) ->
        dedup (x :: List.tl rest)
    | x :: rest -> x :: dedup rest
    | [] -> [] in
  List.map (fun (_,k,v) -> k,v) (dedup (List.sort order indexed))

(* Lean.Meta.DiscrTree.Trie: chain 0, node 1, suffix 3. [path v] is the
   encoded key array of v, shared with its entry. *)
let encode ~ctor ~array ~key ~box ~path ~value roots =
  let rec trie = function
    | Chain (k,c) -> ctor 0 [key k;trie c]
    | Node (vs,cs) -> ctor 1 [array (List.map value vs);array (List.map child cs)]
    | Suffix (_,i,v) -> ctor 3 [path v;box i;value v]
  and child (k,c) = ctor 0 [key k;trie c] in
  array (List.map child roots)
