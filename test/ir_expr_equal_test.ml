(* Expression equality read in place agrees with the view path: on
   constant types of a real module, against each other and against the
   same types in a second mapping of a copy of the file, where every
   object has another identity, with and without binder names. *)
open Leanox
open Ir_value

let rec ctx : context = {
  apply = (fun _ _ -> failwith "apply"); call = (fun f _ -> failwith ("call " ^ f));
  local = (fun () -> ctx); initialize = (fun _ -> false); decl = (fun _ -> None);
  compiled_in = (fun _ -> None); define = (fun _ -> ()); initialized = (fun _ -> None);
  set_initialized = (fun _ _ -> ()) }

let types path =
  let _,root = Ir_region.read path [] in
  Array.map (fun c -> field_of (field_of (field_of c 0) 0) 2) (to_array (field_of root 2))

let () =
  let lib = Sys.argv.(1) in
  let path = Filename.concat lib "Init/Prelude.olean" in
  let copy = Filename.temp_file "prelude" ".olean" in
  let text = In_channel.with_open_bin path In_channel.input_all in
  Out_channel.with_open_bin copy (fun oc -> output_string oc text);
  let a = types path and b = types copy in
  assert (Array.length a = Array.length b && Array.length a > 100);
  let outcome f = match f () with r -> Ok r | exception Failure m -> Error m in
  let check x y =
    List.iter (fun binders ->
      let fast = outcome (fun () -> Ir_expr_compare.equal ctx ~binders x y)
      and slow = outcome (fun () -> Ir_expr_compare.equal_view ctx ~binders Null x y) in
      if fast <> slow then failwith "in-place and view comparisons disagree") [true; false] in
  let equal = ref 0 and needs_ctx = ref 0 in
  Array.iteri (fun i x ->
    check x b.(i);
    (* Metadata other than strings needs the evaluator; this ctx has none. *)
    (match outcome (fun () -> Ir_expr_compare.equal ctx ~binders:true x b.(i)) with
     | Ok true -> incr equal | Error _ -> incr equal; incr needs_ctx | Ok false -> ());
    (* Neighbours, and a stride for pairs far apart. *)
    if i > 0 then check x b.(i-1);
    check x a.((i * 7919) mod Array.length a)) a;
  assert (!equal = Array.length a && !needs_ctx < Array.length a / 10);
  (* same_address agrees with address, asked first so that no object has
     an identity yet: compacted objects, their views (which share their
     address), fresh heap constructors and scalars. *)
  let fresh () = map_ctor 0 [| of_int 1 |] ~words:0 Fun.id in
  let pool = Array.concat [
    Array.sub a 0 8; Array.map view (Array.sub a 0 8); Array.sub b 0 8;
    Array.init 4 (fun _ -> fresh ()); [| of_int 3; of_int 3; of_int 4 |] ] in
  let shared = fresh () in
  let pool = Array.append pool [| shared; shared |] in
  let pairs = ref 0 in
  Array.iter (fun x -> Array.iter (fun y ->
    let fast = same_address x y in
    if fast <> (address x = address y) then failwith "same_address disagrees with address";
    incr pairs) pool) pool;
  Printf.printf "%d types compared in place and by view (%d with metadata), %d address pairs\n"
    (Array.length a) !needs_ctx !pairs
