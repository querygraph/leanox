(* The retained value can be a container. Its nested objects must
   survive even after the caller loses the container itself. *)
open Leanox
open Ir_value

let[@inline never] observe op =
  let weak = Weak.create 1 in
  let child = of_ref unit in
  Weak.set weak 0 (Some child);
  let parent = obj 0 [|child|] in
  (match Ir_runtime.primitive op with
   | Some (Unary f) ->
       let result = f parent in
       assert (result == (if op = "Runtime.forget" then unit else parent))
   | _ -> failwith op);
  weak

let () =
  let ordinary = observe "Runtime.markMultiThreaded" in
  let permanent = observe "Runtime.markPersistent" in
  let forgotten = observe "Runtime.forget" in
  Gc.full_major ();
  assert (not (Weak.check ordinary 0));
  assert (Weak.check permanent 0 && Weak.check forgotten 0)
