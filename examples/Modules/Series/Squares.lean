import Series.Base

namespace Series

def square (n : Nat) : Sample := { index := n, value := n * n }

instance weightSample : Weight Sample where
  weight x := x.value + x.index

theorem squareScore : score (square 5) = 30 := rfl

end Series
