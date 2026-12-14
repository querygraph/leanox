# Making LeanOx faster

Notes on what could close the one-thread gap with slean and what would not.
Measured on Lean 4.36.0's libraries (Init, Std, Lean) on one checking thread.

## Where we stand

On one checking thread LeanOx is about 1.25–1.4× slower than slean (Lean
9.77s against 7.89s, Init 4.73s against 3.35s, Std 7.56s against 5.53s;
`bench/compare.json`). On eight threads it is ahead on Std (1.68s against
1.86s) and Lean (2.43s against 2.71s) and 4% behind on Init (1.11s against
1.07s).

The work done is about the same. On Std we make fewer comparison misses
(2.41M against 2.51M) and fewer evaluation misses (20.1M against 23.1M), and
with slean's derived rules turned off the two make about the same number of
unfoldings (2.49M against 2.38M). The difference is cost per operation: we
retire about 1.3× slean's instructions at about the same instructions per
cycle, and the time sits in evaluation (term node loads, table probes).

## slean's derived rules

slean's `nbe/derive.rs` (about 700 lines) adds "derived rules": compiled
reduction rules for hot definitions.

### How a rule is derived

`whnf` counts the unfoldings of each definition at each universe
instantiation. On the 32nd (`HOT`), slean explores the definition `f`
symbolically:

1. It applies `f` to fresh variables `x₁ … xₙ`, one per leading lambda (at
   most 16, `MAX_ARITY`), and reduces the application to weak head normal
   form.
2. If the result is stuck on a recursor (`casesOn`, `rec`, a compiled
   `match`) whose major premise is one of those variables (`blocker`, which
   looks through projections up to 8 levels), it splits the variable: for each
   constructor `C` of the inductive it substitutes `C y₁ … yₖ` with fresh
   variables for the parameters and fields, then reduces again.
3. It recurses at most 3 splits deep (`MAX_SPLITS`), on inductives of at most
   8 constructors (`MAX_CTORS`), within 64 nodes per tree (`MAX_NODES`), a
   budget of 2^16 steps (`BUDGET`) and 256 derivations per session
   (`MAX_DERIVATIONS`). Natural number operations are excluded, since they
   already reduce natively on literals. An exploration that fails or goes over
   budget marks the definition `Never`.

The result is a decision tree. Each internal node splits one argument on its
constructor; each leaf is the reduced form for that constructor pattern,
compiled into a template of at most 256 open nodes (`TEMPLATE_NODES`) that
substitutes the bound arguments in one pass.

### What a rule does

The next time `whnf` would unfold `f a₁ … aₙ` (`fire_rule`, called from
`whnf` before delta), slean walks the tree instead. It reduces to weak head
normal form only the arguments the tree splits on, matches their
constructors (small literals match `Nat.zero` and `Nat.succ` directly),
binds the constructor arguments, and runs the leaf's template. Extra
arguments beyond the arity are applied to the result. A rule that returns the
call unchanged is ignored, so it cannot loop.

The usual path (evaluate the body, beta-reduce, unfold the `match`
auxiliary, reduce the recursor, select the minor premise, beta-reduce again)
collapses into one step.

It is sound because reduction commutes with substitution: whatever reduction
the exploration performed on variables also holds for any arguments. The
variables have no real types, so reductions that need a type (K-like
recursors, structure eta) do not happen during exploration. A leaf is then
less reduced than it could be, never wrong.

### What it is worth

On Std, slean unfolds 1.68M times with the rules and 2.38M without, but its
total time changes by only 2–4%. The rules save the intermediate steps of
unfolding hot pattern-matching definitions, and those are a small share of
kernel time. Type inference, definitional equality checks and argument
evaluation are untouched.

The rules also do not explain the gap with slean. With them turned off
(`SLEAN_HOT=4000000000`), slean's work counts match ours and it is still
about 1.3× faster on one thread.

### Why we have not ported them

A port would be roughly 250–300 lines in the most delicate part of the
evaluator: fresh variables outside any scope, a guarded exploration that can
fail and must restore state, template substitution over closures and
environments, and invalidation at every session reset. That is new soundness
surface for about 0.3s on Lean with one thread. Not worth it unless we are
after the last few percent.

## What else has been tried

The running log in `HANDOFF.md` has the numbers for each experiment. Kept:
exact wide support masks, lazy computation of whether a value is open,
caching open closures, inference caches keyed by mode. No effect or worse:
immutable arenas, exact inference tables, prefetching, touch loads,
cross-module term sharing, wider fingerprints, an instantiation cache,
session sizes, disabling the prefix-type cache, and the `irc`, `gi` and `ls`
register allocators (`gi` and `ls` add 6–10% instructions).

## Unboxed locals: tested, not worth it

Every 32-bit load from an `Ints` array is followed by two instructions that
tag it as an OCaml int (`orr #1`, `add … lsl #1`): about 10% of the static
instructions in `eval`, `eval_node`, `extend`, `push` and `trim`. A probe of
an env-chain walk written with `Stdlib_upstream_compatible.Int64_u` locals
drops the pair and folds the address arithmetic into the load: 10
instructions per iteration against 12. Each loop iteration also carries a
3-instruction safepoint poll that Rust does not have.

Before rewriting the hot path we measured what fewer instructions buy.
Compiling the library with `-disable-poll-insertion` removes 4% of the
instructions on Lean (95.7G against 99.4G) but only about 0.6% of the
cycles (38.3G against 38.6G, three runs each), which is within noise. The
extra instructions run in the shadow of memory stalls, so unboxing, which
removes a similar share, would be worth about 1%. The one-thread gap is
memory latency in evaluation (term loads, table probes, the extra
indirection through each Bigarray's header), not instruction count.

## What could still close the gap

- **Widen the parallel lead** instead: faster parallel loading, better
  scheduling of declarations across workers, parallelism within a
  declaration.
