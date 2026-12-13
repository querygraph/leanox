/- Substitution of a natural literal for a de Bruijn variable under
   nested let bindings. The environments agree at every unaffected
   variable and the old slot supplies the value being substituted. -/
namespace InliningProof

inductive Atom where
  | index (i : Nat)
  | lit (n : Nat)

def read : Atom → (Nat → Nat) → Nat
  | .index i, env => env i
  | .lit n, _ => n

def push (env : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => env i

def lift : Atom → Atom
  | .index i => .index (i+1)
  | .lit v => .lit v

def slot : Nat → Nat → Nat → Atom
  | 0, 0, v => .lit v
  | 0, i+1, _ => .index i
  | _+1, 0, _ => .index 0
  | k+1, i+1, v => lift (slot k i v)

def agrees (k v : Nat) (after before : Nat → Nat) : Prop :=
  ∀ i : Nat, read (slot k i v) after = before i

theorem readLift (a : Atom) (env : Nat → Nat) (n : Nat) :
    read (lift a) (push env n) = read a env := by
  cases a with
  | index i => rfl
  | lit v => rfl

theorem underBinder (k v : Nat) (a b : Nat → Nat) (h : agrees k v a b) (n : Nat) :
    agrees (k+1) v (push a n) (push b n) := by
  intro i
  cases i with
  | zero => rfl
  | succ j =>
    change read (lift (slot k j v)) (push a n) = b j
    rw [readLift (slot k j v) a n]
    exact h j

inductive Expr where
  | leaf (x : Atom)
  | plus (l r : Expr)
  | bind (x body : Expr)
  | branch (cond yes no : Expr)

def eval : Expr → (Nat → Nat) → Nat
  | .leaf x, env => read x env
  | .plus l r, env => eval l env + eval r env
  | .bind x body, env => eval body (push env (eval x env))
  | .branch c y n, env => if eval c env = 0 then eval y env else eval n env

def subst : Expr → Nat → Nat → Expr
  | .leaf (.index i), k, v => .leaf (slot k i v)
  | .leaf (.lit n), _, _ => .leaf (.lit n)
  | .plus l r, k, v => .plus (subst l k v) (subst r k v)
  | .bind x body, k, v => .bind (subst x k v) (subst body (k+1) v)
  | .branch c y n, k, v => .branch (subst c k v) (subst y k v) (subst n k v)

theorem preserves (e : Expr) (v : Nat) :
    ∀ (k : Nat) (a b : Nat → Nat), agrees k v a b → eval (subst e k v) a = eval e b := by
  induction e with
  | leaf x =>
    intro k a b h
    cases x with
    | index i => exact h i
    | lit n => rfl
  | plus l r il ir =>
    intro k a b h
    change eval (subst l k v) a + eval (subst r k v) a = eval l b + eval r b
    rw [il k a b h, ir k a b h]
  | bind x body ix ib =>
    intro k a b h
    change eval (subst body (k+1) v) (push a (eval (subst x k v) a)) =
      eval body (push b (eval x b))
    rw [ix k a b h]
    exact ib (k+1) (push a (eval x b)) (push b (eval x b)) (underBinder k v a b h (eval x b))
  | branch c y n ic iy ine =>
    intro k a b h
    change (if eval (subst c k v) a = 0 then eval (subst y k v) a else eval (subst n k v) a) =
      (if eval c b = 0 then eval y b else eval n b)
    rw [ic k a b h, iy k a b h, ine k a b h]

theorem inlineLiteral (e : Expr) (v : Nat) (env : Nat → Nat) :
    eval (subst e 0 v) env = eval e (push env v) := by
  have h : agrees 0 v env (push env v) := by
    intro i
    cases i with
    | zero => rfl
    | succ j => rfl
  exact preserves e v 0 env (push env v) h

def encode : Atom → Nat
  | .index i => i * 2
  | .lit v => v * 2 + 1

def atDepth (k i v : Nat) := encode (slot k i v)

end InliningProof

/- Runtime descent with a machine-integer accumulator. A fast step
   either computes the exact result or requests arbitrary precision.
   In the latter case restart from the initial accumulator. -/
namespace Descent

def run (step : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => run step k (step k a)

def continueWith : Option Nat → (Nat → Option Nat) → Option Nat
  | .none, _ => .none
  | .some a, f => f a

def attempt (step : Nat → Nat → Option Nat) : Nat → Nat → Option Nat
  | 0, a => .some a
  | k+1, a => continueWith (step k a) (fun b => attempt step k b)

def accurate : Option Nat → Nat → Prop
  | .none, _ => True
  | .some a, b => a = b

theorem next (o : Option Nat) (n : Nat) (f : Nat → Option Nat) (g : Nat → Nat)
    (rest : ∀ m : Nat, accurate (f m) (g m)) :
    accurate o n → accurate (continueWith o f) (g n) := by
  cases o with
  | none => intro h; exact True.intro
  | some x =>
    intro h
    change accurate (f x) (g n)
    have eq : x = n := h
    rw [eq]
    exact rest n

theorem invariant (fast : Nat → Nat → Option Nat) (step : Nat → Nat → Nat)
    (ok : ∀ i a : Nat, accurate (fast i a) (step i a)) (n : Nat) :
    ∀ a : Nat, accurate (attempt fast n a) (run step n a) := by
  induction n with
  | zero => intro a; rfl
  | succ k ih =>
    intro a
    exact next (fast k a) (step k a) (fun b => attempt fast k b)
      (fun b => run step k b) ih (ok k a)

def finish : Option Nat → Nat → Nat
  | .none, a => a
  | .some b, _ => b

theorem finishCorrect (o : Option Nat) (n : Nat) : accurate o n → finish o n = n := by
  cases o with
  | none => intro h; rfl
  | some x => intro h; exact h

theorem restartCorrect (fast : Nat → Nat → Option Nat) (step : Nat → Nat → Nat)
    (ok : ∀ i a : Nat, accurate (fast i a) (step i a)) (n a : Nat) :
    finish (attempt fast n a) (run step n a) = run step n a :=
  finishCorrect (attempt fast n a) (run step n a) (invariant fast step ok n a)

end Descent
