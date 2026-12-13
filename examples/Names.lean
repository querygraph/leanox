open Lean
namespace Names

def exampleValue := 17
def short := `exampleValue
def full := ``exampleValue
def own := decl_name%
def resolved (exampleValue : Nat) := (``exampleValue, exampleValue)
def root := ``_root_.Nat.add
def dotted := `Foo.«a.b».«27».«! →».«»
def keyword := `if
def escaped := `«namespace»
def long := `one.two.three.four.five.six.seven.eight.nine.ten
def scalar := '猫'
def grin := '😀'
def controls := ['\t', '\r', '\n', '\'', '\\', 'λ', '\x41', '\u2603', '→']
def suffix : Name → String
  | .anonymous => ""
  | .str _ s => s
  | .num _ n => Nat.repr n
def depth : Name → Nat
  | .anonymous => 0
  | .str p _ => depth p + 1
  | .num p _ => depth p + 1
def build (s : String) (n : Nat) := Name.num (Name.str `A.B s) n
def hashed (s : String) (n : Nat) := (hash (build s n)).toNat
def same (s : String) (n : Nat) := build s n == build "x" 123
def joined (s : String) := `A ++ Name.mkSimple s
def unicode (n : Nat) := (Char.ofNat n).toNat
def eqChar (n : Nat) := Char.ofNat n == '😀'
def eqText (s : String) := s == "λ"
def last := suffix full
def nesting := depth long

theorem rawName : short = Name.mkSimple "exampleValue" := rfl
theorem resolvedName : full = `Names.exampleValue := rfl
theorem declName : own = `Names.own := rfl
theorem rootName : root = `Nat.add := rfl
theorem charCode : scalar.toNat = 29483 := rfl
theorem literalParts : `A.«B.C» = Name.str `A "B.C" := rfl
theorem separate : `A.«2» = Name.str `A "2" := rfl

def classify : Name → Nat
  | ``exampleValue => 1
  | `Nat.add => 2
  | `A.«b.c» => 3
  | .num _ i => i + 4
  | _ => 0

def describe : String → Char → Nat
  | "cat", '猫' => 1
  | "cat", _ => 2
  | _, '猫' => 3
  | "λ", 'λ' => 4
  | _, _ => 5

def classifyText (s : String) (n : Nat) := describe s (Char.ofNat n)
def fromText (s : String) := classify (Name.str `Nat s)
def piped (xs : List Nat) := xs |> List.reverse |>.map (fun x => x+1) |>.length
def nested (xs : List Nat) := List.length <| List.reverse <| xs ++ [1,2]
def precedence (x y : Nat) := x == 1 || x == 2 && y == 3

theorem case1 : classify full = 1 := rfl
theorem case2 : classify `A.«b.c» = 3 := rfl
theorem case3 : describe "cat" '猫' = 1 := rfl

end Names
