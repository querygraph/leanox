(* The linker knows the maximum number of names before it starts.
   Each slot holds the declaration itself, which already stores its key.
   Leave at least half vacant so every probe eventually finds a gap. *)
type t = Ir.entry or_null array

let slot (slots:t) name =
  let mask = Array.length slots - 1 in
  let rec probe i =
    match Array.get slots i with
    | Null -> i
    | This d when String.equal name (Ir.id d) -> i
    | This _ -> probe ((i + 1) land mask) in
  probe (String.hash name land mask)

let build modules =
  let count = Iarray.fold_left (fun n (m:Ir.t) ->
    let size = Iarray.length m.decls in
    if size > Sys.max_array_length / 2 - n then failwith "IR index too large";
    n + size) 0 modules in
  let rec capacity n = if n >= 2 * count then n else capacity (2 * n) in
  let slots : t = Array.make (capacity 1) Null in
  Iarray.iter (fun (m:Ir.t) ->
    Iarray.iter (fun d ->
      let i = slot slots (Ir.id d) in
      match slots.(i) with
      | Null -> slots.(i) <- This d
      | This _ -> ()) m.decls) modules;
  slots

let find_opt slots name =
  match slots.(slot slots name) with Null -> None | This d -> Some d

let mem slots name = Option.is_some (find_opt slots name)
