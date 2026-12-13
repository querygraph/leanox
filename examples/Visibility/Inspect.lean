module
public import Library
import all Numbers

private theorem seedValue : Numbers.seed = 12 := rfl
private theorem answerValue : Numbers.answer = 12 := rfl

@[expose] public section
namespace Inspect
def plusOne (x : Nat) := Numbers.twice x + 1
theorem sample : plusOne 10 = 21 := rfl
end Inspect
