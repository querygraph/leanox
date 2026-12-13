include Hash64

let anonymous = 1723L
let name s = List.fold_left (fun h -> function
  | `Str s -> mix h (string s)
  | `Num i -> mix h (Int64.of_int i)) anonymous (Emit.components s)

let base s = Int64.logand (Int64.unsigned_rem (name s) 0x7f0000000000L) (-65536L)
let low d = Int64.logand d 0xffffffffL
let quick_compare a b =
  let k = Int64.unsigned_compare (name a) (name b) in
  if k <> 0 then k else
  let components s = List.rev_map (function
    | `Str s -> Either.Right s | `Num i -> Either.Left i) (Emit.components s) in
  compare (components a) (components b)
