(* Whose kernel's rules apply. Lean 4.38 changed some ("kernel
   renovation", lean4#14977), and a file is checked by the rules of the
   Lean it comes from. *)
type t = Lean_4_37 | Lean_4_38

let level_equal = function
  | Lean_4_37 -> Level.equal
  | Lean_4_38 -> Level_canonical.equal

let level_geq = function
  | Lean_4_37 -> Level.geq
  | Lean_4_38 -> Level_canonical.geq

(* The type of Quot at universe u. From 4.38 a quotient is never a
   proposition. *)
let quotient_level edition u = match edition with
  | Lean_4_37 -> u
  | Lean_4_38 -> Level.Max (Succ Zero,u)

(* What an inductive type may do. *)
type flags = { impredicative : bool; k : bool; projections : bool; eta : bool; large_elim : bool }

(* What an inductive type's declaration says about it. *)
type features =
  (* Until 4.37 only that a field is a function into the block. What the
     type may do follows from its shape. *)
  | Reflexive of bool
  (* From 4.38 the declaration says what the type may do. The kernel
     checks that it may, and derives nothing (Recursor.features). *)
  | Declared of flags

(* Whether a recursor into the type's own kind of motive computes. *)
let[@inline] eliminates = function
  | Reflexive _ -> true
  | Declared d -> d.large_elim

(* Whether an element is its constructor applied to its projections. *)
let[@inline] eta features ~constructors ~indices ~recursive = match features with
  | Reflexive _ -> constructors = 1 && indices = 0 && not recursive
  | Declared d -> d.eta
