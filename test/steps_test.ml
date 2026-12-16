(* Both Lean types have a constructor called "more". Cross the boundary
   in both directions and check the recursive eliminator at each depth. *)
open Steps

let () =
  let rec check n even =
    assert (Z.equal (lean_evenLength even) (Z.of_int n));
    if n < 100 then begin
      let odd = lean_oddStep even in
      assert (odd = OddSteps_more even);
      let next = lean_evenStep odd in
      assert (next = EvenSteps_more odd);
      check (n + 2) next
    end in
  check 0 EvenSteps_zero;
  assert (Z.equal (lean_unbox (Box Z.one)) Z.one)
