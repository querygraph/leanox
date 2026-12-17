(* Lean 4.37 ConstTrie (Lean/ConstTrie.lean, ofArrays and ofNames): a
   prefix tree over a part's constant names. Every written part stores
   one over its constants and one over its extra names in ModuleData,
   and import merges them without decoding the constants. Each prefix
   of a name is a node keyed by that prefix; children are sorted by the
   hash of their keys; of duplicate names the last value wins. *)
open Compact_write

let encode (e:Olean_encode.t) (entries : (string * int64) list) =
  let values = Hashtbl.create 64 and children = Hashtbl.create 64
  and seen = Hashtbl.create 64 in
  (* Builder.addName: record the edges from a name and its prefixes to
     their parents, up to the first prefix already seen. *)
  let rec add = function
    | (_::parent) as cur when not (Hashtbl.mem seen cur) ->
        Hashtbl.add seen cur ();
        Hashtbl.replace children parent
          (cur :: Option.value ~default:[] (Hashtbl.find_opt children parent));
        add parent
    | _ -> () in
  List.iter (fun (s,v) ->
    let rev = List.rev (Emit.components s) in
    Hashtbl.replace values rev v;
    add rev) entries;
  let rec node rev =
    let key,_ = Olean_encode.name_parts e rev in
    let kids = List.rev (Option.value ~default:[] (Hashtbl.find_opt children rev))
      |> List.map (fun c -> snd (Olean_encode.name_parts e c),node c)
      |> List.stable_sort (fun (a,_) (b,_) -> Int64.unsigned_compare a b)
      |> List.map snd in
    match Hashtbl.find_opt values rev,kids with
    | Some v,[] -> ctor e.heap 0 [key;v]
    | Some v,_ -> ctor e.heap 2 [key;v;array e.heap kids]
    | None,_ -> ctor e.heap 1 [key;array e.heap kids] in
  (* Option.some *)
  ctor e.heap 1 [node []]
