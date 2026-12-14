open Leanox

let () =
  let ir = Ir_nat.load (Sys.argv.(1) ^ "/lib/lean/Lean/Data/Json/Basic.ir") in
  let fn = "_private.Lean.Data.Json.Basic.0.Lean.JsonNumber.countDigits" in
  let eval = Ir_nat.eval ~fuel:500000 ir in
  let check n =
    let digits = String.length (Z.to_string n) in
    if not (Z.equal (eval fn [n]) (Z.of_int digits)) then failwith "digit count";
    if not (Z.equal (eval (fn ^ ".loop") [n;Z.of_int 7]) (Z.of_int (digits+6))) then
      failwith "digit accumulator" in
  List.iter (fun i ->
    let p = Z.pow (Z.of_int 10) i in
    List.iter check [Z.pred p;p;Z.succ p]) [0;1;2;9;19;20;38;78;256];
  let reject prefix name args =
    match eval name args with
    | exception Failure msg when String.starts_with ~prefix msg -> ()
    | _ -> failwith ("unexpected IR acceptance or diagnostic for " ^ name) in
  reject "expected Nat arguments" "Lean.JsonNumber.normalize" [Z.one];
  reject "negative Nat argument" fn [Z.minus_one];
  reject "IR arity mismatch" fn [];
  reject "missing IR entry" "Lean.JsonNumber.nonexistent" [];
  match Ir_nat.eval ~fuel:1 ir fn [Z.one] with
  | exception Failure msg when msg="IR step budget exhausted" -> ()
  | _ -> failwith "missing IR fuel limit"
