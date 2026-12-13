import Series.Base

namespace Series.Triangles

def total : Nat → Nat
  | 0 => 0
  | n + 1 => total n + (n + 1)

def triangle (n : Nat) : Sample := { index := n, value := total n }

theorem triangleValue : (triangle 5).value = 15 := rfl

end Series.Triangles
