(* Resolution numbers parameters first, in source order. The remainder
   of the frame holds local variables. Every invocation owns its frame,
   including a tail call whose arguments alias its caller's slots. *)
open Ir_value

type 'code layout = { size : int; arity : int; body : 'code }

let read vars = function Ir.Var x -> vars.(x) | Irrelevant -> unit

let mismatch name = fail "IR arity mismatch for %s" name

(* Runtime callbacks and applied closures already have a list. *)
let of_list name layout args =
  let vars = Array.make layout.size unit in
  let rec bind i = function
    | [] -> if i <> layout.arity then mismatch name
    | v::rest ->
        if i >= layout.arity then mismatch name;
        vars.(i) <- v;
        bind (i+1) rest in
  bind 0 args;
  vars

(* A direct call leaves room for locals after the parameters. A jump
   needs only the operands, read before it overwrites any slots. *)
let gather caller args size =
  let vars = Array.make size unit in
  for i = 0 to Array.length args - 1 do
    vars.(i) <- read caller args.(i)
  done;
  vars

let operands vars args = gather vars args (Array.length args)

let transfer name layout caller args =
  if Array.length args <> layout.arity then mismatch name;
  gather caller args layout.size

let values vars args =
  let rec loop i acc =
    if i < 0 then acc else loop (i-1) (read vars args.(i) :: acc) in
  loop (Array.length args - 1) []
