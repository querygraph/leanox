namespace Access

inductive Role where
  | reader
  | editor

structure Request where
  role : Role
  locked : Bool

def canEdit (r : Request) : Bool :=
  match r.role with
  | .reader => false
  | .editor => !r.locked

theorem readerDenied (locked : Bool) :
    canEdit (Request.mk Role.reader locked) = false := by rfl

theorem editorPolicy (locked : Bool) :
    canEdit (Request.mk Role.editor locked) = !locked := by rfl

inductive Decision where
  | denied
  | granted (request : Request) (ticket : Nat)

def review (r : Request) (ticket : Nat) : Decision :=
  if canEdit r then Decision.granted r ticket else Decision.denied

theorem lockedDenied (ticket : Nat) :
    review (Request.mk Role.editor true) ticket = Decision.denied := by rfl

theorem grantedTicket (ticket : Nat) :
    review (Request.mk Role.editor false) ticket =
      Decision.granted (Request.mk Role.editor false) ticket := by rfl

end Access
