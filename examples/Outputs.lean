namespace Outputs

class Decode (α : Type u) (β : outParam (Type v)) where
  decode : α → β

class Measure (α : Type u) where
  measure : α → Nat

class Cost (α : Type u) where
  cost : α → Nat

instance measureNat : Measure Nat where
  measure x := x

instance decodeBool : Decode Bool Nat where
  decode b := if b then 3 else 1

instance decodeList {α : Type u} {β : Type v} [Decode α β] : Decode (List α) (List β) where
  decode xs := xs.map Decode.decode

instance measureList {α : Type u} [Measure α] : Measure (List α) where
  measure xs := (xs.map Measure.measure).sum

-- The second dictionary determines the input to the first.
instance costByDecoding {α : Type u} {β : Type v} [Measure β] [Decode α β] : Cost α where
  cost x := Measure.measure (Decode.decode x)

abbrev Flags := List Bool

def run (xs : Flags) := Cost.cost xs
def direct (xs : List Bool) := Decode.decode xs

-- An unrelated local instance must not fix the output of Decode Bool.
def localTest [_inst : Decode Nat Bool] (x : Bool) := Decode.decode x
theorem unrelated : localTest (_inst := ⟨fun _ => true⟩) true = 3 := rfl

theorem measured : run [true, false, true] = 7 := rfl
theorem mapped : direct [true, false] = [3, 1] := rfl

end Outputs

namespace DependentOutputs

class Key (α : Type) where
  count : α → Nat

class ReadKey (α : Type) (β : outParam Type) [Key β] where
  read : α → β

instance natKey : Key Nat where
  count x := x

instance boolRead : ReadKey Bool Nat where
  read x := if x then 9 else 4

def size {α β : Type} [Key β] [ReadKey α β] (x : α) : Nat :=
  Key.count (ReadKey.read x)

def run (x : Bool) := size x

theorem hit : run true = 9 := rfl
theorem miss : run false = 4 := rfl

class Score (α : Type) where
  score : α → Nat

instance viaRead {α β : Type} [Key β] [ReadKey α β] : Score α where
  score x := size x

theorem nested : Score.score true = 9 := rfl

end DependentOutputs

namespace Choices

class Pick (α : Type) (β : semiOutParam Type) where
  pick : α → β

class Score (α : Type) where
  score : α → Nat

class Total (α : Type) where
  total : α → Nat

instance natScore : Score Nat where
  score x := x

instance viaNat : Pick Nat Nat where
  pick n := n + 1

-- Search tries the newer Boolean result first. No Score Bool exists,
-- so Total must go back and select the natural number result instead.
instance viaBool : Pick Nat Bool where
  pick _ := true

instance totalPick {α β : Type} [Pick α β] [Score β] : Total α where
  total x := Score.score (Pick.pick (β := β) x)

def backtrack (n : Nat) := Total.total n

theorem selected : Total.total 2 = 3 := rfl
theorem known : (Pick.pick 4 : Nat) = 5 := rfl
theorem implicit : Pick.pick 1 = true := rfl

-- The search tests can register this as a second score dictionary.
abbrev boolScore : Score Bool where
  score _ := 0

end Choices

namespace Methods

class Transform (m : Type → Type) where
  preserve (xs : m α) : m α
  replace {β : Type} (ys : m β) : m β

instance lists : Transform List where
  preserve xs := xs
  replace ys := ys

def run (xs : List Nat) := Transform.replace (Transform.preserve xs)
theorem kept : run [3, 5] = [3, 5] := rfl
theorem named : Transform.preserve (α := Bool) [true] = [true] := rfl

end Methods
