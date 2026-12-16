(* A limit of two limbs exercises the kernel without allocating large
   test values. Runtime arithmetic must still work above this limit. *)
open Leanox

let operation name =
  match Primitive.binary name with
  | Some (_, Primitive.Number f) -> f
  | _ -> failwith ("missing primitive " ^ name)

let refused f =
  match f () with
  | exception Failure msg when String.starts_with ~prefix:"the kernel refused" msg -> ()
  | _ -> failwith "expected a kernel numeral limit error"

let expect actual expected =
  if not (Z.equal actual expected) then
    failwith (Printf.sprintf "expected %s, got %s" (Z.to_string expected) (Z.to_string actual))

let () =
  let first = Z.shift_left Z.one 128 in
  let last = Z.pred first in
  let add = operation "Nat.add" and mul = operation "Nat.mul" in
  let pow = operation "Nat.pow" and shift = operation "Nat.shiftLeft" in
  let two = Z.of_int 2 and wide = Z.shift_left Z.one 32 in
  let half = Z.shift_left Z.one 64 in
  expect (add last Z.zero) last;
  expect (mul wide wide) half;
  refused (fun () -> add last Z.one);
  refused (fun () -> mul half half);
  (* Power and shift use conservative byte estimates. *)
  expect (pow two two) (Z.of_int 4);
  refused (fun () -> pow two (Z.of_int 3));
  refused (fun () -> pow Z.one wide);
  expect (shift Z.zero wide) Z.zero;
  refused (fun () -> shift Z.one (Z.of_int 64));
  expect (Natural.mul half half) first;
  expect (Natural.power two (Z.of_int 128)) first
