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

theorem readerReviewDenied (locked : Bool) (ticket : Nat) :
    review (Request.mk Role.reader locked) ticket = Decision.denied := by rfl

theorem lockedDenied (ticket : Nat) :
    review (Request.mk Role.editor true) ticket = Decision.denied := by rfl

theorem grantedTicket (ticket : Nat) :
    review (Request.mk Role.editor false) ticket =
      Decision.granted (Request.mk Role.editor false) ticket := by rfl

def approvedTicket (r : Request) (ticket : Option Nat) : Option Nat :=
  if canEdit r then ticket else Option.none

theorem readerNoTicket (locked : Bool) (ticket : Option Nat) :
    approvedTicket (Request.mk Role.reader locked) ticket = Option.none := by rfl

theorem lockedNoTicket (ticket : Option Nat) :
    approvedTicket (Request.mk Role.editor true) ticket = Option.none := by rfl

theorem editorTicket (ticket : Option Nat) :
    approvedTicket (Request.mk Role.editor false) ticket = ticket := by rfl

inductive Rule where
  | single (request : Request)
  | both (left right : Rule)

def permits : Rule → Bool
  | .single r => canEdit r
  | .both left right => permits left && permits right

theorem singlePolicy (r : Request) :
    permits (.single r) = canEdit r := by rfl

theorem bothPolicy (left right : Rule) :
    permits (.both left right) = (permits left && permits right) := by rfl

def requireEditor (rule : Rule) (r : Request) : Rule :=
  Rule.both rule (.single r)

theorem requiredEditor (rule : Rule) (r : Request) :
    permits (requireEditor rule r) = (permits rule && canEdit r) := by rfl

end Access
