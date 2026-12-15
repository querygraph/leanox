module

/- Keep a call through a function value beside each direct extern call.
   The interpreter must agree with Lean on both routes. -/
@[noinline, nospecialize] private def indirect {α β : Type} (f : α → β) (a : α) := f a

public def primitiveCalls (n : Nat) : String :=
  let edges : List Int := [0, 2^31, 2^62, 2^64, 2^256]
  let delta := (n : Int) - 1
  let rows := edges.flatMap fun k => [k + delta, -k - delta]
  let arithmetic := rows.map fun a =>
    let b := 1 - a
    let direct := (Int.neg a, Int.add a b, Int.sub a b, a == b, decide (a < b), decide (a ≤ b))
    let via := (indirect Int.neg a, indirect Int.add a b, indirect Int.sub a b,
                indirect (· == ·) a b, indirect (fun x y => decide (x < y)) a b,
                indirect (fun x y => decide (x ≤ y)) a b)
    (direct, direct == via)
  let xs := #[n, n + 1, n + 2]
  let i := n % xs.size
  let ys := indirect (Array.set! (α := Nat)) xs i (n + 3)
  s!"{arithmetic} {ys} {xs.set! i (n + 3) == ys} {xs}"
