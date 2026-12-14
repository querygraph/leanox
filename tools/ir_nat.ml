let () =
  match Array.to_list Sys.argv with
  | _::path::fn::args ->
      let ir = Leanox.Ir_nat.load path in
      let xs = List.map Z.of_string args in
      if List.exists (fun x -> Z.sign x < 0) xs then failwith "expected Nat";
      print_endline (Z.to_string (Leanox.Ir_nat.eval ~fuel:500000 ir fn xs))
  | _ -> failwith "usage: ir_nat FILE.ir FUNCTION [NAT ...]"
