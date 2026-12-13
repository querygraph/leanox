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

end SectionUniverses
