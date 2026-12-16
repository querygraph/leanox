open Leanox

(* Every assignment of up to five slots, including sources on both
   sides of the destination interval, duplicates and erased values. *)
let check n =
  let before = Array.init (n+2) (fun i -> Ir_value.of_int (i+1)) in
  let args = Array.make n Ir.Irrelevant in
  let rec enumerate i =
    if i = n then begin
      let expected = Array.copy before and actual = Array.copy before in
      Array.iteri (fun k src ->
        expected.(k+1) <- (match src with Ir.Var j -> before.(j) | Irrelevant -> Ir_value.unit)) args;
      (* A new callee reads the same operands as a jump, with no
         destination overlap. Check its allocator against the model. *)
      let frame = Ir_eval.Frame.gather (n+2) 1 before args in
      for k = 1 to n do assert (frame.(k) == expected.(k)) done;
      assert (frame.(0) == Ir_value.unit && frame.(n+1) == Ir_value.unit);
      Ir_moves.apply actual (Ir_moves.plan ~base:1 args);
      assert (Array.for_all2 (==) actual expected)
    end else begin
      args.(i) <- Ir.Irrelevant;
      enumerate (i+1);
      for j = 0 to n+1 do
        args.(i) <- Ir.Var j;
        enumerate (i+1)
      done
    end in
  enumerate 0

let () = for n = 0 to 5 do check n done

(* Both the chain of last readers and the closing cycle must fit in
   constant stack, even for an unusually large join. *)
let () =
  let n = 100_000 in
  let args = Array.init n (fun i -> Ir.Var (i+1)) in
  List.iter (fun last ->
    args.(n-1) <- Ir.Var last;
    let frame = Array.init (n+1) Ir_value.of_int in
    Ir_moves.apply frame (Ir_moves.plan ~base:0 args);
    for i = 0 to n-2 do assert (Ir_value.to_int frame.(i) = i+1) done;
    assert (Ir_value.to_int frame.(n-1) = last))
    [n;0]
