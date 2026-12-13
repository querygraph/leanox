/- Nodes represent declaration groups. An edge can be an explicit
   reference or an implicit dependency such as literal support. -/
namespace Closure

inductive Reach (roots : Nat → Prop) (edge : Nat → Nat → Prop) : Nat → Prop where
  | start (x : Nat) (h : roots x) : Reach roots edge x
  | step (x y : Nat) (h : Reach roots edge x) (e : edge x y) : Reach roots edge y

/- Any set that covers the roots and is closed under dependencies
   contains every reachable group, including on graphs with cycles. -/
theorem least (roots : Nat → Prop) (edge : Nat → Nat → Prop) (seen : Nat → Prop)
    (init : ∀ x : Nat, roots x → seen x)
    (closed : ∀ x y : Nat, seen x → edge x y → seen y)
    (n : Nat) (p : Reach roots edge n) : seen n :=
  @Reach.rec roots edge (fun i _ => seen i) init
    (fun x y _ e ih => closed x y ih e) n p

inductive Either (A B : Prop) : Prop where
  | left (a : A)
  | right (b : B)

def union (a b : Nat → Prop) (x : Nat) : Prop :=
  Either (a x) (b x)

theorem mapEither (A B C D : Prop) (f : A → C) (g : B → D)
    (h : Either A B) : Either C D :=
  @Either.rec A B (fun _ => Either C D)
    (fun a => @Either.left C D (f a)) (fun b => @Either.right C D (g b)) h

/- Independent root searches cover every declaration of a single
   combined search, and neither search introduces spurious groups. -/
theorem splitRoots (a b : Nat → Prop) (edge : Nat → Nat → Prop)
    (n : Nat) (p : Reach (union a b) edge n) :
    union (Reach a edge) (Reach b edge) n :=
  least (union a b) edge (union (Reach a edge) (Reach b edge))
    (fun x => mapEither (a x) (b x) (Reach a edge x) (Reach b edge x)
      (@Reach.start a edge x) (@Reach.start b edge x))
    (fun x y h e => mapEither (Reach a edge x) (Reach b edge x)
      (Reach a edge y) (Reach b edge y)
      (fun u => @Reach.step a edge x y u e) (fun v => @Reach.step b edge x y v e) h)
    n p

theorem enlarge (a b : Nat → Prop) (edge : Nat → Nat → Prop)
    (sub : ∀ x : Nat, a x → b x) (n : Nat) (p : Reach a edge n) : Reach b edge n :=
  least a edge (Reach b edge)
    (fun x h => @Reach.start b edge x (sub x h))
    (fun x y h e => @Reach.step b edge x y h e) n p

theorem joinRoots (a b : Nat → Prop) (edge : Nat → Nat → Prop)
    (n : Nat) (p : union (Reach a edge) (Reach b edge) n) :
    Reach (union a b) edge n :=
  @Either.rec (Reach a edge n) (Reach b edge n)
    (fun _ => Reach (union a b) edge n)
    (enlarge a (union a b) edge (fun x => @Either.left (a x) (b x)) n)
    (enlarge b (union a b) edge (fun x => @Either.right (a x) (b x)) n) p

end Closure
