module
namespace Numbers
def seed := 12
public def answer := seed
@[expose] public def twice (n : Nat) := n + n
public theorem sample : twice 6 = 12 := rfl
end Numbers
