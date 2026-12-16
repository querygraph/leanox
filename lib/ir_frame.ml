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

(* The new array is initialized to [unit] except for the arguments
   starting at [offset]. A captured prefix is filled in afterwards. *)
external gather : int -> int -> value array -> Ir.arg array -> value array =
  "leanox_gather"

let transfer name layout caller args =
  if Array.length args <> layout.arity then mismatch name;
  gather layout.size 0 caller args

(* A saturated closure supplies the first parameters from its captured
   list and the rest from the caller. Neither needs a new list. *)
let bind name layout bound caller args =
  let split = layout.arity - Array.length args in
  if split < 0 then mismatch name;
  let vars = gather layout.size split caller args in
  prefix name vars split 0 bound;
  vars

let values vars args =
  let rec loop i acc =
    if i < 0 then acc else loop (i-1) (read vars args.(i) :: acc) in
  loop (Array.length args - 1) []
