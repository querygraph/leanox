(* The children of a packed term have already been emitted. Derive
   all cached information from those children, independent of input
   format and of the destination arena. *)
module S = Store

(* The tag and flags travel separately until a writer chooses the
   header. Environments already have the loose range and level flag. *)
type t = #{ kind : int; x : int; y : int; z : int; support : int; flags : int }

let[@inline always] make kind x y z range flag support =
  #{ kind; x; y; z; support; flags=flag lor (range lsl S.range_shift) }

let[@inline always] bound i = make S.bound i 0 0 (i+1) 0 (S.bound_support i)
let[@inline always] sort u = make S.sort u 0 0 0 16 0
let[@inline always] const c us = make S.const c us 0 0 (if us = 0 then 0 else 16) 0
let[@inline always] nat i = make S.nat i 0 0 0 0 0
let[@inline always] str i = make S.str i 0 0 0 0 0
let[@inline always] bytes i = make S.bytes i 0 0 0 0 0

let[@inline always] loose h = h lsr S.range_shift
let[@inline always] support word i = S.support word i

let[@inline always] app word f x =
  let a = word f 0 and b = word x 0 in
  (* The third operand caches the length of the application spine. *)
  let len = if a land 15 = S.app then word f 3 + 1 else 1 in
  make S.app f x len (Int.max (loose a) (loose b)) ((a lor b) land 16)
    (support word f lor support word x)

let[@inline always] binder word k dom body =
  let a = word dom 0 and b = word body 0 in
  make k dom body 0 (Int.max (loose a) (loose b - 1)) ((a lor b) land 16)
    (support word dom lor S.under (support word body))

let[@inline always] let_ word ty v body =
  let a = word ty 0 and b = word v 0 and c = word body 0 in
  make S.let_ ty v body (Int.max (loose b) (Int.max (loose a) (loose c - 1)))
    ((a lor b lor c) land 16) (support word ty lor support word v lor S.under (support word body))

let[@inline always] proj word s i x =
  let h = word x 0 in
  make S.proj s (S.projection_index i) x (loose h) (h land 16) (support word x)
