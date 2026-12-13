def keep.{u} {A : Sort u} (x : A) := x
def flipPair.{u,v} {A : Type u} {B : Type v} (x : A × B) := x.swap
def countItems.{u} {A : Type u} : List A → Nat
  | [] => 0
  | _ :: tail => 1 + countItems tail

inductive Wrapped.{u} (A : Type u) : Type u where
  | value (x : A)

def unwrap.{u} {A : Type u} : Wrapped A → A
  | .value x => x

theorem keepTest : keep 12 = 12 := rfl
theorem explicitTest : @keep Nat 12 = 12 := rfl
theorem wrapTest : unwrap (Wrapped.value 10) = 10 := rfl
theorem countTest : countItems [2,4,6] = 3 := rfl
theorem flipTest (p : Nat × Bool) : flipPair (flipPair p) = p := rfl

theorem testRW (x y : Nat) (h : x = y) : x + x = y + y := by rw [h]
theorem testRev (x y : Nat) (h : x = y) : x + x = y + y := by rw [← h]
theorem testSeq (x y z : Nat) (h : x = y) (g : y = z) : x = z := by rw [h, g]

def Nat.addTwice (x y : Nat) : Nat := x + y + y
theorem methodTest (n : Nat) : n.addTwice 2 = n + 4 := rfl
