(* Export ids may be sparse, out of order or aliases. A compact graph
   often maps id i to i+1 for the entire file. Remember how far that
   holds, then store the rest of the dense range in pages. A gap
   leaves later ids in the sparse table even if the gap closes.

   Both decoders supply ids in [0, max_int). Only [add] advances
   [length]. Once a page exists, [prefix] stays fixed so page offsets
   never change. *)
type _ layout = Values : 'a layout | One_based : int layout
type 'a t = { add : int -> 'a -> unit; find : int -> 'a }

let page_size = 4096

let create (type a) (layout : a layout) label =
  let prefix = ref 0 and length = ref 0 in
  let pages = Dynarray.create () and sparse = Hashtbl.create 8 in
  let page i = Dynarray.get pages (i / page_size) in
  let append i (v : a) =
    match layout with
    | One_based when i = !prefix && v = i+1 -> incr prefix
    | _ ->
        let j = i - !prefix in
        if j mod page_size = 0 then Dynarray.add_last pages (Array.make page_size v)
        else (page j).(j mod page_size) <- v
  in
  let add i v =
    if i < !length || (Hashtbl.length sparse > 0 && Hashtbl.mem sparse i) then
      failwith (Printf.sprintf "duplicate %s id %d" label i);
    if i = !length then (append i v; incr length)
    else Hashtbl.add sparse i v
  and find i : a =
    if i < !length then
      match layout with
      | One_based when i < !prefix -> i+1
      | _ -> let j = i - !prefix in (page j).(j mod page_size)
    else match Hashtbl.find_opt sparse i with
      | Some v -> v
      | None -> failwith (Printf.sprintf "undefined %s id %d" label i)
  in
  { add; find }
