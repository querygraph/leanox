module
public import Numbers
import Offset

public section
namespace Library
def total (n : Nat) := Numbers.twice n + Offset.delta
theorem sample : Numbers.twice 6 = 12 := Numbers.sample
def echo (x : α) := x
def keep (xs : List α) := xs
end Library
