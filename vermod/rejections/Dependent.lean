def Payload (_ : Bool) : Type := Nat
def invoke (f : (b : Bool) → Payload b) := f true
theorem invoke_eq (f : (b : Bool) → Payload b) : invoke f = f true := by rfl
