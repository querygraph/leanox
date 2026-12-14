# Making LeanOx faster

Notes on what could close the one-thread gap with slean and what would not.
Measured on Lean 4.36.0's libraries (Init, Std, Lean) on one checking thread.

## Where we stand

On one checking thread LeanOx is about 1.25–1.4× slower than slean (Lean
10.06s against 7.92s, Std 7.64s against 5.77s; Init 4.7–4.9s against
3.62s; `bench/compare.json`). On eight threads it is ahead on all three
(Init 1.09s against 1.16s, Std 1.62s against 1.85s, Lean 2.35s against
2.72s).

The work done is about the same. On Std we make fewer comparison misses
(2.41M against 2.51M) and fewer evaluation misses (20.1M against 23.1M), and
with slean's derived rules turned off the two make about the same number of
unfoldings (2.49M against 2.38M). The difference is cost per operation.

## Where the cycles go

Instruments' CPU Counters template ("CPU Bottlenecks" mode) splits each
thread's time into useful work, backend stalls, and the two costs of a
mispredicted branch (discarded work and refetching). The export does not
label its four columns, so they were calibrated on small C programs:
independent arithmetic is 52% useful; a random pointer chase is 98% backend
stalls; a dependent multiply chain is 83% backend stalls; an unpredictable
branch is 89% discarded work and refetching.

The checking thread on Init, one domain:

| | LeanOx | slean | difference |
| --- | --: | --: | --: |
| Useful work | 1.91s | 0.98s | +0.93s |
| Mispredicted branches (discarded and refetching) | 1.73s | 1.13s | +0.60s |
| Backend stalls (memory and latency) | 1.15s | 0.68s | +0.47s |
| Total | 4.79s | 2.79s | +2.00s |

Earlier notes here put the gap down to memory latency. The counters say
otherwise: backend stalls are a quarter of it. Nearly half is more executed
work (we retire about 1.4× slean's instructions on Init, and useful slots
count micro-operations), and almost a third is branch misprediction. The gap
is spread over the whole hot path, not one kind of stall.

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
cycles (38.3G against 38.6G, three runs each), which is within noise. Polls
and tagging are cheap, predictable arithmetic that a wide core runs in
spare slots, so removing them buys little even though useful work is the
largest part of the gap (see above). An unboxed rewrite would be worth
about 1–2%.

## What could still close the gap

- **Fewer mispredicted branches in evaluation.** Misprediction sampling
  works from the command line with a copy of the CPU Counters template
  whose embedded JSON sets `"countingMode":"discarded_sampling"`; samples
  land in the `pmi-sample` table with a program counter (find the load
  offset by requiring the sampled addresses to be branch instructions).
  On Init's checking thread, against slean's: evaluation about 3,100
  samples against 1,820, building applications 870 against 320,
  environments 900 against 390, trimming 370 against 145, while inference
  is lower (1,630 against 1,860). The worst single sites are the
  bound-variable test at the top of `eval`, the environment chain walk in
  `lookup` (the same design as slean's), the spine loops in `eval_node`,
  and the open-addressing probe loops of `intern_app` and `extend` (slean
  probes SwissTable groups). Replacing one data-dependent branch in `eval`
  with a mask cut mispredictions 2%.
- **Less work per operation**: fewer table probes and hash computations per
  evaluation, inference and comparison. This is broad work across the hot
  path, with no single change worth more than a few percent.
- **Parallelism within a declaration would not help on current machines.**
  The longest declaration takes 0.29s (`goCache_Inv_of_Inv._mutual`), Lean's
  summed kernel time is 12.6s, and the largest declarations are checked
  first, so one declaration becomes the critical path only beyond about 40
  checking threads. At eight threads the 0.29s declaration finishes early
  in a 1.8s run.
