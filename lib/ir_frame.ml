(* Resolution numbers parameters first, in source order. The remainder
   of the frame holds local variables. Every invocation owns its frame,
   including a tail call whose arguments alias its caller's slots. *)
open Ir_value

type 'code layout = { size : int; arity : int; body : 'code }

let read vars = function Ir.Var x -> vars.(x) | Irrelevant -> unit

let mismatch name = fail "IR arity mismatch for %s" name

let rec prefix name vars limit i = function
  | [] -> if i <> limit then mismatch name
  | v::rest ->
      if i >= limit then mismatch name;
      vars.(i) <- v;
      prefix name vars limit (i+1) rest

let of_list name layout args =
  let vars = Array.make layout.size unit in
  prefix name vars layout.arity 0 args;
  vars

(* The first parameters come from the closure, the rest from the caller.
   A direct call has an empty prefix. Both sources outlive the copy. *)
external gather : int -> value array -> Ir.arg array -> value array =
  "leanox_gather"

external gather_bound : int -> value array -> Ir.arg array -> value iarray -> value array =
  "leanox_gather_bound"

let transfer name layout caller args =
  if Array.length args <> layout.arity then mismatch name;
  gather layout.size caller args

let bind name layout bound caller args =
  if Iarray.length bound <> layout.arity - Array.length args then mismatch name;
  gather_bound layout.size caller args bound

let capture vars args =
  Iarray.init (Array.length args) (fun i -> read vars args.(i))

let values vars args =
  let rec loop i acc =
    if i < 0 then acc else loop (i-1) (read vars args.(i) :: acc) in
  loop (Array.length args - 1) []
