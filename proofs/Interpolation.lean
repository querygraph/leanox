/- The macro appends each converted piece to the accumulated prefix.
   Concatenating the pieces in order can instead produce one flat string.
   The conversion for each piece is arbitrary and happens before joining. -/
namespace Interpolation

def appendEach : List String → String → String
  | [], acc => acc
  | x :: xs, acc => appendEach xs (acc ++ x)

def join : List String → String → String
  | [], first => first
  | x :: xs, first => first ++ join xs x

theorem invariant (xs : List String) :
    ∀ acc first : String, appendEach xs (acc ++ first) = acc ++ join xs first := by
  induction xs with
  | nil => intro acc first; rfl
  | cons x xs ih =>
    intro acc first
    exact Eq.trans (ih (acc ++ first) x) (@String.append_assoc acc first (join xs x))

theorem sameResult (first : String) (rest : List String) :
    appendEach rest first = join rest first := by
  cases rest with
  | nil => rfl
  | cons x xs => exact invariant xs first x

theorem converted {α : Type} (render : α → String) (x : α) (xs : List α) :
    appendEach (List.map render xs) (render x) = join (List.map render xs) (render x) :=
  sameResult (render x) (List.map render xs)

end Interpolation
