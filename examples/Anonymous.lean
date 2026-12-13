namespace Anonymous

class Measure (α : Type u) where
  size : α → Nat

instance : Measure Nat where
  size n := n

def first (x : Nat) := Measure.size x

instance : Measure Nat := ⟨fun n => n + 1⟩
instance [Measure α] : Measure (Option α) where
  size
    | none => 0
    | some x => Measure.size x

def scaled (x : Nat) := Measure.size (some x)
def original (n : Nat) := @Measure.size Nat instMeasureNat n
def latest (n : Nat) := @Measure.size Nat instMeasureNat_1 n

theorem initial : first 7 = 7 := rfl
theorem next : scaled 7 = 8 := rfl
theorem before : original 7 = 7 := rfl
theorem after : latest 7 = 8 := rfl

class Offset (n : Nat) (α : Type) where
  add : α → Nat

instance : Offset 3 Nat where
  add v := v + 3

def offset (n : Nat) := Offset.add 3 n
theorem explicitIndex : offset 2 = 5 := rfl

structure Value where
  n : Nat

instance : OfNat Value 12 where
  ofNat := ⟨24⟩

def twelve : Value := 12
theorem custom : twelve.n = 24 := rfl

def success {α : Type u} : α → Except String α := .ok
def attach (n : Nat) : Nat → Nat × Nat := .mk n
theorem accepted : success 7 = .ok 7 := rfl
theorem attached : attach 7 8 = (7, 8) := rfl

inductive Impossible where

def unreachableValue (x : Impossible) : Nat := nomatch x

def mapOptional {α} {m : Type → Type} [Monad m] (x : m (Option α)) : m (Option α) := do
  let v ← x
  return v

def compose (x : Nat) := (scaled ∘ offset) x
theorem composed : compose 2 = 6 := rfl

end Anonymous
