/- Capture-avoiding substitution of an open expression in a model of
   de Bruijn indices, applications of addition and nested let binders.
   The replacement may use every outer variable. -/
namespace OpenSubstitution

inductive Expr where
  | var (i : Nat)
  | add (x y : Expr)
  | bind (v body : Expr)

def push (env : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => env i

def eval : Expr → (Nat → Nat) → Nat
  | .var i, env => env i
  | .add x y, env => eval x env + eval y env
  | .bind v body, env => eval body (push env (eval v env))

def shiftIndex : Nat → Nat → Nat → Nat
  | 0, i, n => i + n
  | _+1, 0, _ => 0
  | k+1, i+1, n => shiftIndex k i n + 1

def shift : Expr → Nat → Nat → Expr
  | .var i, k, n => .var (shiftIndex k i n)
  | .add x y, k, n => .add (shift x k n) (shift y k n)
  | .bind v b, k, n => .bind (shift v k n) (shift b (k+1) n)

def shifted (k n : Nat) (a b : Nat → Nat) : Prop :=
  ∀ i : Nat, a (shiftIndex k i n) = b i

theorem shiftPush (k n : Nat) (a b : Nat → Nat) (h : shifted k n a b) (v : Nat) :
    shifted (k+1) n (push a v) (push b v) := by
  intro i
  cases i with
  | zero => rfl
  | succ j => exact h j

theorem shiftEval (e : Expr) (n : Nat) :
    ∀ (k : Nat) (a b : Nat → Nat), shifted k n a b → eval (shift e k n) a = eval e b := by
  induction e with
  | var i =>
    intro k a b h
    exact h i
  | add x y ix iy =>
    intro k a b h
    change eval (shift x k n) a + eval (shift y k n) a = eval x b + eval y b
    rw [ix k a b h, iy k a b h]
  | bind v body iv ib =>
    intro k a b h
    change eval (shift body (k+1) n) (push a (eval (shift v k n) a)) =
      eval body (push b (eval v b))
    rw [iv k a b h]
    exact ib (k+1) (push a (eval v b)) (push b (eval v b)) (shiftPush k n a b h (eval v b))

def replaceIndex : Nat → Nat → Expr → Expr
  | 0, 0, arg => arg
  | 0, i+1, _ => .var i
  | _+1, 0, _ => .var 0
  | k+1, i+1, arg => shift (replaceIndex k i arg) 0 1

def subst : Expr → Nat → Expr → Expr
  | .var i, k, arg => replaceIndex k i arg
  | .add x y, k, arg => .add (subst x k arg) (subst y k arg)
  | .bind v b, k, arg => .bind (subst v k arg) (subst b (k+1) arg)

def agrees (k : Nat) (arg : Expr) (a b : Nat → Nat) : Prop :=
  ∀ i : Nat, eval (replaceIndex k i arg) a = b i

theorem substPush (k : Nat) (arg : Expr) (a b : Nat → Nat) (h : agrees k arg a b) (v : Nat) :
    agrees (k+1) arg (push a v) (push b v) := by
  intro i
  cases i with
  | zero => rfl
  | succ j =>
    have hs : shifted 0 1 (push a v) a := by
      intro t
      rfl
    change eval (shift (replaceIndex k j arg) 0 1) (push a v) = b j
    rw [shiftEval (replaceIndex k j arg) 1 0 (push a v) a hs]
    exact h j

theorem substEval (e arg : Expr) :
    ∀ (k : Nat) (a b : Nat → Nat), agrees k arg a b → eval (subst e k arg) a = eval e b := by
  induction e with
  | var i =>
    intro k a b h
    exact h i
  | add x y ix iy =>
    intro k a b h
    change eval (subst x k arg) a + eval (subst y k arg) a = eval x b + eval y b
    rw [ix k a b h, iy k a b h]
  | bind v body iv ib =>
    intro k a b h
    change eval (subst body (k+1) arg) (push a (eval (subst v k arg) a)) =
      eval body (push b (eval v b))
    rw [iv k a b h]
    exact ib (k+1) (push a (eval v b)) (push b (eval v b)) (substPush k arg a b h (eval v b))

theorem beta (body arg : Expr) (env : Nat → Nat) :
    eval (subst body 0 arg) env = eval body (push env (eval arg env)) := by
  have h : agrees 0 arg env (push env (eval arg env)) := by
    intro i
    cases i with
    | zero => rfl
    | succ j => rfl
  exact substEval body arg 0 env (push env (eval arg env)) h

/- An application of a lambda to an argument has the same binding
   semantics as bind. Later arguments may mention earlier binders.
   Compare syntactic substitution with accumulating the arguments in
   an environment before evaluating the final body. -/
inductive Ladder where
  | done (body : Expr)
  | step (arg : Expr) (rest : Ladder)

def collapse : Ladder → Expr
  | .done body => body
  | .step arg rest => subst (collapse rest) 0 arg

def run : Ladder → (Nat → Nat) → Nat
  | .done body, env => eval body env
  | .step arg rest, env => run rest (push env (eval arg env))

theorem ladderBeta (xs : Ladder) :
    ∀ env : Nat → Nat, eval (collapse xs) env = run xs env := by
  induction xs with
  | done body =>
    intro env
    rfl
  | step arg rest ih =>
    intro env
    change eval (subst (collapse rest) 0 arg) env = run rest (push env (eval arg env))
    rw [beta]
    exact ih (push env (eval arg env))

end OpenSubstitution
