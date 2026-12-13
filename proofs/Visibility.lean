/- Visibility along one path through a Lean module graph.
   The pair on each edge records re-export and import-all flags. -/
module
@[expose] public section
namespace Visibility

inductive Access where
  | hidden
  | signature
  | full

def edge : Access → Bool × Bool → Access
  | .hidden, _ => .hidden
  | .signature, e => if e.1 then .signature else .hidden
  | .full, e => if e.2 then .full else .signature

def walk : List (Bool × Bool) → Access → Access
  | [], a => a
  | e :: es, a => walk es (edge a e)

theorem hiddenStaysHidden (es : List (Bool × Bool)) :
    walk es .hidden = .hidden := by
  induction es with
  | nil => rfl
  | cons e tail ih => exact ih

theorem signatureNeverFull (es : List (Bool × Bool)) :
    walk es .signature ≠ .full := by
  induction es with
  | nil => intro h; contradiction
  | cons e tail ih =>
    cases e with
    | mk exported everything =>
      cases exported with
      | false =>
        change walk tail .hidden ≠ .full
        rw [hiddenStaysHidden tail]
        intro h
        contradiction
      | true => exact ih

theorem privateEdge (tail : List (Bool × Bool)) (everything : Bool) :
    walk ((false, everything) :: tail) .signature = .hidden :=
  hiddenStaysHidden tail

theorem restrict (tail : List (Bool × Bool)) (exported : Bool) :
    walk ((exported, false) :: tail) .full ≠ .full :=
  signatureNeverFull tail

def encode : Access → Nat
  | .hidden => 0
  | .signature => 1
  | .full => 2

def visibility (whole : Bool) (edges : List (Bool × Bool)) : Nat :=
  encode (walk edges (if whole then .full else .signature))

end Visibility
