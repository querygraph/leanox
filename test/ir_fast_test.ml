(* Each fast path for immediates equals the generic primitive it
   shortcuts, at the boundaries of the immediate and word ranges. *)
open Leanox
open Ir_value

let names = ["Nat.add";"Nat.sub";"Nat.decEq";"Nat.beq";"Nat.decLt";"Nat.decLe";"Nat.ble";
  "Nat.land";"Nat.lor";"Nat.xor";"Nat.div";"Nat.mod";"Nat.shiftRight";"USize.ofNat";"UInt64.ofNat";"UInt64.toUSize";"USize.toUInt64"]
  @ List.concat_map (fun t -> List.map (fun op -> t ^ "." ^ op)
      ["add";"sub";"land";"lor";"xor";"decEq";"decLt";"decLe";"shiftRight"])
      ["UInt8";"UInt16";"UInt32";"UInt64";"USize"]

let samples =
  let z = Z.of_int and two k = Z.shift_left Z.one k in
  [Z.zero; Z.one; z 2; z 7; z 63; z 64; z 65; z 255; z 256; z 65535; z 0xffff_ffff;
   z (max_int / 2); z (max_int / 2 + 1); z (max_int - 1); z max_int;
   two 62; Z.pred (two 64); Z.pred (two 63); two 63; two 70]

let () =
  let checked = ref 0 and fast = ref 0 in
  List.iter (fun name ->
    match Ir_value.Fast.of_primitive name, Ir_runtime.primitive name with
    | None, _ -> ()
    | Some _, None -> failwith ("no primitive " ^ name)
    | Some f, Some op ->
        incr fast;
        (* Inputs must be valid for the type: words below 2^width. *)
        let width = match String.split_on_char '.' name with
          | "UInt8" :: _ -> 8 | "UInt16" :: _ -> 16 | "UInt32" :: _ -> 32
          | ("UInt64" | "USize") :: _ when not (String.ends_with ~suffix:"ofNat" name) -> 64
          | _ -> max_int in
        let valid n = width = max_int || Z.numbits n <= width in
        let xs = List.filter valid samples in
        let show v = if is_num v then Z.to_string (to_z v) else kind v in
        let same a b = show a = show b in
        match f, op with
        | Binary (_,fast), Ir_primitive.Binary g ->
            List.iter (fun a -> List.iter (fun b ->
              let a = of_z a and b = of_z b in
              let expect = g (leaf a) (leaf b) and got = fast (fun a b -> g (leaf a) (leaf b)) a b in
              incr checked;
              if not (same expect got) then
                failwith (Printf.sprintf "%s %s %s: %s, expected %s" name (show a) (show b) (show got) (show expect))) xs) xs
        | Unary (_,fast), Ir_primitive.Unary g ->
            List.iter (fun a ->
              let a = of_z a in
              incr checked;
              if not (same (g (leaf a)) (fast (fun a -> g (leaf a)) a)) then
                failwith (Printf.sprintf "%s %s" name (show a))) xs
        | _ -> failwith ("arity of " ^ name)) names;
  Printf.printf "%d fast primitives agree on %d inputs\n" !fast !checked

(* Array reads agree with the primitives on every index, in range or
   not: a value, the default, or the same failure. As in generated
   code, the primitive sees its arguments decoded (leaf). *)
let () =
  let outcome f = match f () with v -> Ok (if is_num v then Z.to_string (to_z v) else kind v)
    | exception Failure _ -> Error () in
  let heap = [of_array [||]; of_array (Array.init 5 (fun i -> of_int (10 * i)));
              of_varray (Varray.pop (Varray.of_array (Array.init 4 of_int)))] in
  (* The same arrays read where they lie in a compacted region. *)
  let path = Filename.temp_file "fast" ".olean" in
  ignore (Ir_region.save ~path ~key:unit (obj 0 (Array.of_list heap)) None);
  let _,root = Ir_region.read path [] in
  let packed = List.mapi (fun i _ -> field root i) heap in
  assert (List.for_all (fun a -> kind a = "compacted object") packed);
  let arrays = heap @ packed in
  let indices = List.map of_z [Z.zero; Z.one; Z.of_int 3; Z.of_int 4; Z.of_int 5; Z.of_int max_int;
                               Z.shift_left Z.one 70] in
  let fallback = of_int 99 and checked = ref 0 in
  List.iter (fun name ->
    match Ir_value.Fast.of_primitive name, Ir_runtime.primitive name with
    | Some (Unary (_,fast)), Some (Ir_primitive.Unary g) ->
        List.iter (fun a -> incr checked;
          let g a = g (leaf a) in
          assert (outcome (fun () -> g a) = outcome (fun () -> fast g a))) arrays
    | Some (Binary (_,fast)), Some (Ir_primitive.Binary g) ->
        List.iter (fun a -> List.iter (fun i -> incr checked;
          let g a i = g (leaf a) (leaf i) in
          assert (outcome (fun () -> g a i) = outcome (fun () -> fast g a i))) indices) arrays
    | Some (Ternary (_,fast)), Some (Ir_primitive.Ternary g) ->
        List.iter (fun a -> List.iter (fun i -> incr checked;
          let g d a i = g (leaf d) (leaf a) (leaf i) in
          assert (outcome (fun () -> g fallback a i) = outcome (fun () -> fast g fallback a i))) indices) arrays
    | _ -> failwith ("no fast array primitive " ^ name))
    ["Array.size";"Array.usize";"Array.getInternal";"Array.uget";"Array.get!Internal";"Array.get!InternalBorrowed"];
  Ir_region.release path;
  Sys.remove path;
  Printf.printf "fast array reads agree on %d inputs\n" !checked

(* Words above the immediate range box to the Nat of their unsigned bit
   pattern, and read back unchanged. *)
let () =
  let words = [Int64.of_int max_int; Int64.succ (Int64.of_int max_int); Int64.max_int;
               Int64.min_int; -1L; -2L; 0x8000_0000_0000_0001L; 0x4000_0000_0000_0000L] in
  List.iter (fun w ->
    let v = of_uint64 w in
    assert (Z.equal (to_z v) (Z.of_int64_unsigned w));
    assert (Int64.equal (to_uint64 v) w)) words;
  Printf.printf "boxed words agree on %d patterns\n" (List.length words)
