namespace SectionUniverses

class Bridge.{u, v} (F : Type u → Type v) where
  run : F PUnit

def atZero [b : Bridge Id.{0}] := b.run
def atOne [b : Bridge Id.{1}] := b.run

def atLevel.{w} [b : Bridge Id.{w}] := b.run

section
variable [b : Bridge Id]

-- These declarations share one section context. Its open universe
-- is fixed independently by each use, or generalized when unconstrained.
def generic := b.run
def low := atZero
def high := atOne
def arbitrary.{w} := atLevel.{w}
def genericAgain := b.run

end

-- Two inferred instance levels in the same command can be independent.
section
variable [first : Bridge Id] [second : Bridge Id]

def combined := Prod.mk atZero atOne

end

theorem lowSpec [b : Bridge Id.{0}] : low = generic.{0} := rfl
theorem highSpec [b : Bridge Id.{1}] : high = genericAgain.{1} := rfl

theorem arbitrarySpec.{w} [b : Bridge Id.{w}] : arbitrary.{w} = generic.{w} := rfl

theorem combinedSpec [first : Bridge Id.{1}] [second : Bridge Id.{0}] :
    combined = Prod.mk second.run first.run := rfl

def Accept.{u,v} {α : Sort u} {β : Sort v} (_f : α → β) : Prop := True

theorem acceptsMap (f : α → β) : Accept (Option.map f) := True.intro

theorem mapAtLevels.{u,v} {α : Type u} {β : Type v} (f : α → β) :
    Accept (Option.map f) := acceptsMap f

def OneToOne {α β : Type} (f : α → β) : Prop :=
  ∀ ⦃a b⦄, f a = f b → a = b

theorem cancel {f : Nat → Nat} (hf : OneToOne f) (a b : Nat) (h : f a = f b) :
    a = b := hf h

theorem explicitCancel {f : Nat → Nat} (hf : OneToOne f) (a b : Nat) (h : f a = f b) :
    a = b := @hf _ _ h

theorem direct (f : Nat → Nat) (hf : ∀ ⦃a b : Nat⦄, f a = f b → a = b)
    (a b : Nat) (h : f a = f b) : a = b := hf h

theorem mixedLocals (implicitFn : ∀ {α : Type}, α → α)
    (explicitFn : ∀ (α : Type), α → α) (n : Nat) :
    implicitFn n = explicitFn Nat n → implicitFn (α := Nat) n = explicitFn Nat n :=
  fun h => h

class Sample.{u} (α : Type u) where
  value : α

structure Pack (α : Type) where
  elem : α
  [sample : Sample α]

section
variable [s : Sample α]

def packed (a : α) : Pack α := ⟨a⟩
def packedRecord (a : α) : Pack α := { elem := a }

theorem samePack (a : α) : packed a = packedRecord a := rfl

def readSample : α := s.value

theorem readSample_eq : readSample = s.value := rfl
end

def project {α : Type} {n : Nat} (a : α) (_f : Fin n → α) : α := a

def consume (α : Type) (f : ∀ {n : Nat}, α → (Fin n → α) → α) (x : α) :=
  f (n := 1) x (fun _ => x)

def consumeArrow (α : Type) (f : {n : Nat} → α → (Fin n → α) → α) (x : α) :=
  f (n := 1) x (fun _ => x)

theorem callback (x : Nat) : consume Nat project x = consumeArrow Nat project x := rfl

structure Payload where
  carrier : Type
  elem : carrier

def put (ty : Type) (x : ty) : Payload := ⟨ty, x⟩

def package (p : Payload) : Payload :=
  let ty := p.carrier
  let x := p.elem
  let result := put ty x
  result

theorem eta (p : Payload) : package p = p := rfl

def sized {n : Nat} (i : Nat) (_v : Fin (i + n)) : Nat := n

def acceptFamily (β : Nat → Type) (f : (i : Nat) → β i → Nat) := f

def sizedFamily (n : Nat) := acceptFamily (fun i => Fin (i + n)) sized

structure PackedFin where
  {width : Nat}
  index : Fin width

def packIndex {n : Nat} (i : Fin n) : PackedFin := ⟨i⟩

def packRecord {n : Nat} (i : Fin n) : PackedFin := { index := i }

theorem packRecord_width {n : Nat} (i : Fin n) : (packRecord i).width = n := rfl

structure TwoWidths where
  {leftWidth : Nat}
  {rightWidth : Nat}
  left : Fin leftWidth
  right : Fin rightWidth

def packTwo {n m : Nat} (i : Fin n) (j : Fin m) : TwoWidths :=
  { right := j, left := i }

theorem packTwo_eq {n m : Nat} (i : Fin n) (j : Fin m) : packTwo i j = ⟨i, j⟩ := rfl

def unpackIndex (p : PackedFin) : Nat :=
  let ⟨i⟩ := p
  i.val

theorem packIndex_val {n : Nat} (i : Fin n) : unpackIndex (packIndex i) = i.val := rfl

section
variable {α : Type} (unused : Nat)

structure Tagged where
  {size : Nat}
  key : Fin size
  data : α

def tag {n : Nat} (i : Fin n) (x : α) : Tagged (α := α) := ⟨i, x⟩
def tagRecord {n : Nat} (i : Fin n) (x : α) : Tagged (α := α) := { data := x, key := i }
theorem tagRecord_eq {n : Nat} (i : Fin n) (x : α) : tagRecord i x = tag i x := rfl
end

def castIndex {n m : Nat} (h : n = m) (i : Fin n) : Fin m := h ▸ i
def castBack {n m : Nat} (h : n = m) (i : Fin m) : Fin n := h ▸ i
def inferredCast {n m : Nat} (h : n = m) (i : Fin n) := h ▸ i

theorem castIndex_id {n : Nat} (i : Fin n) : castIndex (m := n) rfl i = i := rfl

-- A later binder in the same variable command determines the domains.
section
variable {α β} (f : α → β)

def applyMap (a : α) := f a
theorem applyMap_eq (a : α) : applyMap f a = f a := by
  show f a = f a
  rfl
end

section
variable {n} (i : Fin n)

def indexValue := i.val
end

-- The pair fixes the callback domain beneath both arrows.
def score {α : Type u} (f : α → α → Nat) (p : Prod α α) : Nat :=
  f p.1 p.2

theorem score_eq {α f} {p : Prod α α} : score f p = f p.1 p.2 := rfl

-- The left sides use the same function at different types. Only the
-- right side reveals which projection supplies the implicit argument.
structure Box (α : Type u) where
  contents : Option α

def erase {α : Type u} (_ : α) : Nat := 0
def readBox {α : Type u} (_ : Option α) : Nat := 0
def unpack {α : Type u} (x : Box α) := readBox x.contents

theorem readBox_eq {α : Type u} {a : Option α} : erase a = readBox a := rfl
theorem unpack_eq {α : Type u} {x : Box α} : erase x = unpack x := readBox_eq

-- The section sort stays general until a callback requires Type.
section
variable {α} (cmp : α → α → Nat)

def plainCompare (x : α) := cmp x x
def indexed {α : Type u} {n : Nat} (f : α → α → Nat) (x y : α) : Nat :=
  f x y + n
def checkCompare {α : Type u} (f : α → α → Nat) (x : α) := f x x

def specialized := checkCompare cmp
def explicitType (xs : Option α) := xs
theorem nested {n} (x : α) :
    checkCompare (indexed cmp (n := n)) x = cmp x x + n := rfl
end

-- A method over a wrapper delegates to a proof on its contents.
structure Wrapper (α : Type u) where
  val : α

class Stable {α : Type u} (f : α → Nat) : Prop where
  fixed {x : α} : f x = 0

def offset (n : Nat) (x : Nat) := n + x
def wrapped (n : Nat) (x : Wrapper Nat) := offset n x.val

instance delegated (n : Nat) [Stable (offset n)] : Stable (wrapped n) where
  fixed := Stable.fixed (f := offset n)

-- A class abbreviation keeps the underlying dictionary.
abbrev NatSample := Sample Nat
def throughAlias [s : NatSample] : Nat := readSample

-- The result supplies the index missing inside the explicit type.
def atIndex {n : Nat} (k : Nat) (i : Fin n) := i.val + k
abbrev StableAt (n : Nat) := Stable (atIndex (n := n) 0)
theorem keepProof (p : Prop) (h : p) : p := h
theorem stableAt {n : Nat} (h : StableAt n) : StableAt n :=
  keepProof (Stable (atIndex 0)) h

-- Resolve a callback's result sort through either receiver position.
def Wrapper.mapFirst {α : Type u} {β : Type v} (x : Wrapper α) (f : α → β) : Wrapper β :=
  ⟨f x.val⟩
def Wrapper.mapLast {α : Type u} {β : Type v} (f : α → β) (x : Wrapper α) : Wrapper β :=
  ⟨f x.val⟩

theorem firstVal {α : Type u} {β} (x : Wrapper α) (f : α → β) :
    (x.mapFirst f).val = f x.val := rfl

theorem lastVal {α : Type u} {β} (x : Wrapper α) (f : α → β) :
    (x.mapLast f).val = f x.val := rfl

class ZeroTest {α : Type u} (test : α → α → Nat) : Prop where
  self {x : α} : test x x = 0
  reflect {x y : α} : test x y = 0 → x = y

theorem reflected {α : Type u} {β : Type v} (f : α → β)
    {src : α → α → Nat} {dst : β → β → Nat} [ZeroTest src] [ZeroTest dst]
    (hf : ∀ a b, dst (f a) (f b) = src a b) {a b : α} (h : f a = f b) : a = b :=
  ZeroTest.reflect ((hf a b).symm.trans (h ▸ ZeroTest.self))

theorem viaIdentity {α : Type u} (f : α → α) (hf : ∀ x, f x = x) {a b : α} :
    f a = b ↔ a = b := by
  simp only [hf]

theorem getForward {a b : Nat} (h : a = b) : a = b :=
  (viaIdentity (fun n : Nat => n) (fun _ => rfl)).mp h
theorem getBackward {a b : Nat} (h : a = b) : a = b :=
  (viaIdentity (fun n : Nat => n) (fun _ => rfl)).mpr h

instance sampleNat : NatSample := ⟨42⟩
def chooseNat : Nat := readSample
theorem choseNat : chooseNat = 42 := rfl

-- An alias fixes the carrier even though it has no written arguments.
class Label (α : Type) where
  tag : Nat
abbrev NatLabel := Label Nat
instance specific : NatLabel := ⟨7⟩
instance genericLabel (α : Type) : Label α := ⟨3⟩
def getLabel (α : Type) [l : Label α] := @Label.tag α l
theorem selected : getLabel Nat = 7 := rfl

end SectionUniverses
