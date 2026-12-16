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
  reject "badCall" "IR arity mismatch for swap";
  (* Two pointers, one USize and nine packed bytes. A clear releases
     the argument after construction and consumes no step. *)
  let c = {name="Pair";cidx=1;size=2;usize=1;ssize=9} in
  define "make" [:param 5:]
    (Let (6,Object,Ctor (c,[:Irrelevant;Var 5:]),Del (5,Ret (Var 6))));
  let make () = Ir_eval.call machine "make" [Ir_value.of_int 42] in
  machine.fuel <- 2;
  let v = make () in
  assert (machine.fuel = 0);
  assert (Ir_value.tag v = 1 && Ir_value.nfields v = 2);
  assert (Ir_value.field v 0 == Ir_value.unit && Ir_value.to_int (Ir_value.field v 1) = 42);
  let byte v = Ir_value.to_int (Ir_value.scalar v 32 UInt8) in
  assert (byte v = 0);
  Ir_value.set_scalar v 32 UInt8 (Ir_value.of_int 7);
  machine.fuel <- 2;
  assert (byte (make ()) = 0 && byte v = 7);
  machine.fuel <- 1;
  reject "make" "IR step budget exhausted"
