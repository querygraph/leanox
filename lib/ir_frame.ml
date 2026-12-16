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

let[@inline] copy vars offset caller args =
  for i = 0 to Array.length args - 1 do
    vars.(offset+i) <- read caller args.(i)
  done

let transfer name layout caller args =
  if Array.length args <> layout.arity then mismatch name;
  let vars = Array.make layout.size unit in
  copy vars 0 caller args;
  vars

(* A saturated closure supplies the first parameters from its captured
   list and the rest from the caller. Neither needs a new list. *)
let bind name layout bound caller args =
  let split = layout.arity - Array.length args in
  let vars = Array.make layout.size unit in
  prefix name vars split 0 bound;
  copy vars split caller args;
  vars

let values vars args =
  let rec loop i acc =
    if i < 0 then acc else loop (i-1) (read vars args.(i) :: acc) in
  loop (Array.length args - 1) []
