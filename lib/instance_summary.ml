(* Lean.Meta.InstanceModuleSummary for global instances declared in the
   current module. Use fully materialized discrimination tree nodes. *)
type key = Star | Const of string * int

module Children = Map.Make(struct
  type t = key
  let compare a b = match a,b with
    | Star,Star -> 0
    | Star,_ -> -1
    | _,Star -> 1
    | Const (a,i),Const (b,j) ->
        let order = Lean_hash.quick_compare a b in
        if order = 0 then Int.compare i j else order
end)

type trie = { values : int64 list; children : trie Children.t }
let empty = {values=[];children=Children.empty}
let rec insert value keys node = match keys with
  | [] -> {node with values=value::node.values}
  | key::rest ->
      let add child = Some (insert value rest (Option.value child ~default:empty)) in
      {node with children=Children.update key add node.children}

let key (e:Olean_encode.t) = function
  | Star -> 1L
  | Const (name,arity) ->
      Compact_write.ctor e.heap 4 [Olean_encode.name e name;Compact_write.box arity]

let encode (e:Olean_encode.t) entries =
  let open Compact_write in
  let obj = ctor e.heap and arr = array e.heap in
  let pair a b = obj 0 [a;b] in
  let tree = List.fold_left (fun tree (_,keys,value) -> insert value keys tree) empty entries in
  let rec branch node =
    obj 1 [arr (List.rev node.values);arr (children node)]
  and children node =
    Children.bindings node.children |> List.map (fun (k,n) -> pair (key e k) (branch n)) in
  (* Lean exports module roots in order of last insertion. *)
  let _,roots = List.fold_left (fun (i,roots) (_,keys,_) ->
    i+1,Children.add (List.hd keys) i roots) (0,Children.empty) entries in
  let roots = Children.bindings tree.children
    |> List.sort (fun (a,_) (b,_) -> Int.compare (Children.find a roots) (Children.find b roots))
    |> List.map (fun (k,n) -> pair (key e k) (branch n)) in
  let owned = List.rev_map (fun (n,_,v) -> n,v) entries
    |> List.stable_sort (fun (a,_) (b,_) -> Lean_hash.quick_compare a b) in
  let rec unique = function
    | ((a,_) as x) :: (b,_) :: rest when a=b -> unique (x::rest)
    | x::rest -> x::unique rest
    | [] -> [] in
  let names,values = List.split (unique owned) in
  obj 0 [arr roots;pair (arr (List.map (Olean_encode.name e) names)) (arr values);pair (arr []) (arr [])]
