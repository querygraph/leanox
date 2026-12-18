(* Lean.ConstTrie.ofArrays. Group by actual name components so a quoted
   dot stays in its key. Lookup binary-searches unsigned prefix hashes
   and resolves collisions by checking the final component. *)
open Compact_write

module Parts = Map.Make(struct
  type t = [ `Str of string | `Num of int ]
  let compare = compare
end)

type trie = { value : int64 option; children : trie Parts.t }
let empty = {value=None;children=Parts.empty}

let rec insert node value = function
  | [] -> {node with value=Some value}
  | part::rest ->
      let add child = Some (insert (Option.value child ~default:empty) value rest) in
      {node with children=Parts.update part add node.children}

let encode (e:Olean_encode.t) bindings =
  let h = e.heap in
  let tree = List.fold_left (fun tree (name,value) ->
    insert tree value (Emit.components name)) empty bindings in
  let rec write ((key,_) as prefix) node =
    let children = Parts.bindings node.children
      |> List.map (fun (part,child) -> Olean_encode.name_part e prefix part,child)
      |> List.stable_sort (fun ((_,a),_) ((_,b),_) -> Int64.unsigned_compare a b)
      |> List.map (fun (prefix,child) -> write prefix child) in
    match node.value,children with
    | Some v,[] -> ctor h 0 [key;v]
    | None,_ -> ctor h 1 [key;array h children]
    | Some v,_ -> ctor h 2 [key;v;array h children]
  in
  ctor h 1 [write (1L,Lean_hash.anonymous) tree]

let extra e names = encode e (List.map (fun (name,_) -> name,1L) names)
