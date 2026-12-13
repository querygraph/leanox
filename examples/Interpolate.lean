namespace Interpolate

def describe (s : String) (x : Nat) (b : Bool) : String :=
  s!"{s} → {x+1}, ready={b}"

def embedded (x : Nat) : String :=
  s!"\{{s!"{x} + {x}"} = {x + x}}"

def quoted (n : Nat) : String := s!"{"prefix: "}{n} / {n+2}"
def literal : String := s!"\{hello}\n\u03bb"
def empty : String := s!""
def numbers (x y : Nat) : String := s!"{x}{y}"

def layout (n : Nat) : Std.Format := f!"node({n})"

structure Entry where
  number : Nat

def record (x : Nat) : String :=
  s!"record {({ number := x + 3 : Entry }).number}"

def shadow (x : Nat) := s!"{let x := x+1; x} {x}"

def formatted (n : Nat) : String := (layout n).pretty 80

instance : ToString Entry where
  toString x := s!"entry#{x.number}"

def custom (n : Nat) : String := s!"[{Entry.mk n}]"
def repeated (s : String) : String := s!"{s}:{s}:{s}:{s}:{s}:{s}:{s}:{s}"

end Interpolate
