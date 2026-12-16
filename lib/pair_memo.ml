(* Most keys are consecutive term ids. Mix both coordinates before
   masking. A bucket stores the two integers directly and a lookup
   returns a nullable value, so even successful probes allocate nothing. *)
type 'a bucket = Empty | Entry of int * int * 'a * 'a bucket
type 'a t = { mutable slots : 'a bucket array; mutable size : int }

let create () = {slots=Array.make 16 Empty;size=0}

let index slots #(x,y) =
  ((x * 65599) lxor (y * 16777619)) land (Array.length slots - 1)

let find t (#(x,y) as key) =
  let rec search = function
    | Empty -> Null
    | Entry (i,j,v,rest) ->
        if i = x && j = y then This v else search rest in
  search t.slots.(index t.slots key)

let mem t key = match find t key with Null -> false | This _ -> true

let insert slots (#(x,y) as key) result =
  let i = index slots key in
  slots.(i) <- Entry (x,y,result,slots.(i))

let grow t =
  let slots = Array.make (2 * Array.length t.slots) Empty in
  let rec move = function
    | Empty -> ()
    | Entry (x,y,v,rest) -> insert slots #(x,y) v; move rest in
  Array.iter move t.slots;
  t.slots <- slots

let add t key result =
  if t.size = 2 * Array.length t.slots then grow t;
  insert t.slots key result;
  t.size <- t.size + 1
