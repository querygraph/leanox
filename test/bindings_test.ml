(* Link the generated OCaml interface directly, including nested values. *)
let () =
  let big = Z.shift_left Z.one 100 in
  assert (Z.equal Policy.lean_answer (Z.of_int 42));
  assert (Z.equal (Policy.lean_fee big) (Z.succ big));
  assert (Policy.lean_optional big = Some big);
  assert (Policy.lean_check false && not (Policy.lean_check true));
  assert (Z.equal (Policy.lean_applyTwice Z.succ big) (Z.add big (Z.of_int 2)));
  (match Policy.lean_applyTwice (fun _ -> Z.minus_one) big with
   | exception Invalid_argument _ -> ()
   | _ -> failwith "accepted negative callback result");
  (match Policy.lean_applyTwice (fun _ -> raise Exit) big with
   | exception Exit -> ()
   | _ -> failwith "lost callback exception");
  let members = [Z.zero,"α";big,"😀"] in
  assert (Policy.lean_members members = members);
  let letters = [|Uchar.of_int 0x3b1; Uchar.of_int 0x1f600|] in
  let copy = Policy.lean_letters letters in
  assert (copy = letters && copy != letters);
  (match Policy.lean_fee Z.minus_one with
   | exception Invalid_argument _ -> ()
   | _ -> failwith "accepted negative Nat");
  (match Policy.lean_members [Z.one,"\xff"] with
   | exception Failure _ -> ()
   | _ -> failwith "accepted invalid UTF-8")
