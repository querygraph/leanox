open Leanox
open Byte_vector

let check v s =
  assert (length v = String.length s);
  String.iteri (fun i c -> assert (get v i = c)) s;
  List.iter (fun i ->
    match get v i with
    | exception Invalid_argument _ -> ()
    | _ -> failwith "spare byte visible") [-1; length v];
  assert (to_string v = s);
  let open Ir_value in
  let a = of_byte_vector v and b = of_bytes s in
  assert (shallow_equal a b && shallow_hash a = shallow_hash b)

let () =
  let bytes = String.init 513 (fun i -> Char.chr (i mod 256)) in
  let versions = Array.make 514 (of_string "") in
  String.iteri (fun i c -> versions.(i+1) <- push versions.(i) c) bytes;
  Array.iteri (fun i v ->
    let prefix = String.sub bytes 0 i in
    check v prefix;
    check (push v 'x') (prefix ^ "x");
    check v prefix) versions

(* Race to extend the same versions, including when a reader is making
   an immutable snapshot. Each branch must retain its own suffix. *)
let () =
  let roots = Array.init 256 (fun _ -> push (of_string "start") ':') in
  let branches = Parallel.init ~jobs:8 ~grain:1 8 (fun i ->
    let byte = Char.chr i in
    Array.map (fun root ->
      let child = push root byte in
      assert (to_string root = "start:");
      push child byte) roots) in
  Iarray.iteri (fun i branch ->
    Array.iter (fun v -> check v ("start:" ^ String.make 2 (Char.chr i)))
      branch) branches;
  Array.iter (fun root -> check root "start:") roots

(* Appends of several bytes share the buffer like pushes: each version
   keeps its prefix, and only one child extends it in place. *)
let () =
  let v = append (of_string "ab") "cdef" in
  let w = append v "gh" and x = append v "XY" in
  check v "abcdef"; check w "abcdefgh"; check x "abcdefXY";
  check (append w "") "abcdefgh";
  let long = ref (of_string "") and expected = Buffer.create 4096 in
  for i = 0 to 999 do
    let piece = string_of_int i in
    long := append !long piece; Buffer.add_string expected piece
  done;
  check !long (Buffer.contents expected)
