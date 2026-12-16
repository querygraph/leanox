(* Nonconsecutive variable IDs and overlapping source and destination
   slots. A compiler may optimize these examples away in a Lean probe. *)
open Leanox
open Ir

let param x = {x;borrow=false;ty=Object}

let () =
  let program = Ir_eval.link ~jobs:1 [] in
  let machine = Ir_eval.machine ~fuel:100 program in
  let define id params body =
    Ir_eval.define program {id;params;result=Object;code=Some body;symbol=None} in
  let join args =
    Join (19,[:param 101;param 102:],Ret (Var 102),
      Let (40,Object,Num (Z.of_int 3),
      Let (90,Object,Num (Z.of_int 7),Jump (19,args)))) in
  let call name = Ir_eval.call machine name [Ir_value.unit] in
  let reject name message =
    match call name with
    | exception Failure text when text = message -> ()
    | _ -> failwith ("expected " ^ message) in
  define "swap" [:param 5:] (join [:Var 90;Var 40:]);
  assert (Ir_value.to_int (call "swap") = 3);
  define "badJump" [:param 5:] (join [:Var 90:]);
  reject "badJump" "badJump: jump to join point 19 has wrong arity";
  (* The callee is already resolved, so this uses direct transfer. *)
  define "badCall" [:param 3:]
    (Let (4,Object,Fap ("swap",[:Var 3;Irrelevant:]),Ret (Var 4)));
  reject "badCall" "IR arity mismatch for swap"
