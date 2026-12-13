/- Result universes inferred from constructor fields. The annotations on
   the definitions below constrain each result independently. -/
namespace Inferred

structure Entry (α : Type u) (β : Type v) where
  key : α
  value : β

def entryType (α : Type u) (β : Type v) : Type (max u v) := Entry α β

structure Witness (α : Sort u) where
  value : α

def witnessType (α : Sort u) : Sort (max 1 u) := Witness α

inductive Chain (α : Type u) where
  | endAt (x : α)
  | next (t : Chain α)

def chainType (α : Type u) : Type u := Chain α

structure Evidence (p : Prop) where
  proof : p

def evidenceType (p : Prop) : Prop := Evidence p

inductive Choice (p : Prop) where
  | first (a : p)
  | second (b : p)

def choiceType (p : Prop) : Type := Choice p

class Produce (α : Type u) where
  make : Nat → α

def producerType (α : Type u) : Type u := Produce α

end Inferred

namespace Annotated
class Produce (m : Type u → Type v) where
  pure (α : Type u) : α → m α

structure Applied (m : Type u → Type v) (α : Type u) where
  value : m α

def build (xs : List α) (m : Type w → Type w') [Produce m] :=
  (Applied.mk (Produce.pure (List α) xs) : Applied m (List α))

def inferred (xs : List α) (m : _) [Produce m] :=
  (Applied.mk (Produce.pure (List α) xs) : Applied m (List α))

theorem same {α : Type u} (xs : List α) (m : Type u → Type v) [Produce m] :
    inferred xs m = build xs m := rfl
end Annotated
