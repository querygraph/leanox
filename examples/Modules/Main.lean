import Series.Triangles
import Series.Squares

open Series

def combined (n : Nat) := score (square n) + score (Triangles.triangle n)

theorem combinedTest : combined 5 = 50 := by rfl
