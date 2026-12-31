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

## Gruszka (reviewed 2026-12-14)

[Gruszka](https://github.com/jasisz/gruszka) is a Lean kernel in Rust with
the same core as ours: normalization by evaluation over hash-consed values,
terms never rebuilt, sessions kept across declarations in file order,
Pestka's rules for work not to do, and declarations scheduled so that
neighbours share a worker. What it has that we do not:

1. **Derived rules** (Pestka's, nano-lean's, slean's; milestone 53): a hot
   structurally recursive definition becomes one guarded rule. Worth
   Init -1.0%, Std -0.6%, Mathlib -0.1%, but 3-7x on computations over
   lists (`decide`, CFSG certificates). See "slean's derived rules" above.
2. **Iota as a first-order body** (milestone 64): a recursor rule whose
   right side is a variable applied to fields and recursive calls is
   applied directly, without walking its lambdas or pushing an
   environment. 30-40% on list and array computations.
3. **Inference memo under agreeing environments** (0.3.4): an inference
   result is reused under another environment whose *used* entries agree.
   Our `trim` gets part of this by cutting closures to their support.
4. **Cache-miss work** (0.2.6, 0.3.5): an environment's first child and a
   closure's first value recorded beside it rather than in a table; a
   one-entry environment keyed by its value; tables emptied by the slots
   written; direct-mapped tables sized to a worker's share of L2.
   CFSG certificates up to 33% faster, Mathlib -3%.
5. **Races of conversion strategies** under doubling budgets
   (CommonHeadFirst, NatFoldWaits, ProofsComparedBeforeReduced): changes
   time, never the verdict; for pathological pairs, not for libraries.
6. **Regions**: memory given back inside one heavy declaration.
7. **PGO build**, a few percent.

Measured here (M1 Max, Init from `Init.olean`, one thread): load 1.0 s,
kernel 4.9 s, 44.4 G instructions in all (kernel about 37 G). Gruszka's
document gives 22.5 G for Init on one worker (milestone 41, input already
binary). If that holds against a current build, Gruszka does about 1.7x
fewer instructions: more than slean's gap, and so a better guide.
The profile of our kernel on Init (top of stack): `eval` 468 samples,
`intern_join` (hash-consing application spines) 414, `eval_node` 325,
`infer` 286, `extend` 223, `check_chain` 149, `frame_at` 127, `trim` 110:
evaluation and the environment and spine tables, the costs of item 4.

Tried: item 4's first child kept beside an environment (two more words
per environment record; `push` reads them before probing the table). On
Init, interleaved, five runs each: cycles minimum 13.48G before and
13.56G after, instructions 43.19G and 43.70G. Not kept: our pushes already
find their table slot in cache.

**Measured head to head** (M1 Max, 2026-12-14; Gruszka 0.3.5 release
build, input packed beforehand with `susz pack`, 0.44 s for Init; LeanOx
from the `.olean` files):

| | Gruszka | LeanOx |
| --- | --- | --- |
| Init, 1 worker | 2.89 s, 20.2 G instr, 167 MB | 5.9 s (kernel 4.9), 44.4 G, 1.1 GB |
| Init, 8 workers | 0.49 s | 1.04 s |
| Lean, 1 worker | 5.39 s, 38.4 G instr, 324 MB | 10.1 s (kernel 8.8), 95.4 G, 3.4 GB |
| Lean, 8 workers | 1.01 s, 601 MB | 2.44 s (kernel 1.6), 3.4 GB |

So Gruszka is about 2x faster than our kernel on one worker and on eight,
does 2.5x fewer instructions on Lean, and holds a tenth of the memory.
It is now the bar, ahead of slean.

**Work against cost** (Gruszka's `cnt` build, `SK_DECL_INSTR=1`, summed
over Init's declarations; ours `LEANOX_STATS=1`, Init, one worker):

| | Gruszka | LeanOx |
| --- | --- | --- |
| values made | 7.65 M | 8.37 M |
| inferences (misses) | 3.61 M | 3.68 M |
| comparisons | 2.30 M | 2.77 M |
| unfoldings | 1.26 M | 1.95 M |
| evaluations (misses) | 5.36 M | 13.8 M |
| instructions per value made | about 2,600 | about 4,400 |

The values and inferences agree; evaluations do not. `eval_node` evaluates
every argument of an application where it meets it, while Gruszka makes an
argument a thunk (term, environment, substitution), forced and memoized
when something reads it, so an argument nobody reads is never evaluated.
That is the structural difference to port first: lazy arguments, with a
thunk's identity (term, trimmed environment, substitution) hash-consed as
a closure's is, so comparisons by identity still hold before forcing. The
extra unfoldings (1.95 M against 1.26 M) come second. Bound, measured (a probe
around argument evaluation in `eval_node`, exception-safe): 7.19 M of the
13.8 M evaluation misses on Init happen while evaluating arguments; lazy
arguments can save at most those, and Gruszka's 5.36 M in all says most
of them are never read. Plan: a value kind `vthunk` (term, trimmed
environment, substitution) hash-consed like a closure, with its forced
value in a memo word; `eval_node` makes one for an argument that is an
application, a `let` or a projection; one `force` at the entry of
`whnf_core` and of every reader of a value's head (89 `tag w` sites in
nbe.ml, most of them behind `whnf_core`), so a thunk never meets a case
analysis unforced; identity of two thunks of one computation holds by
hash-consing before either is forced.

**Built and measured: not kept.** Lazy arguments as planned (a `vthunk`
value, forced at `whnf_core`, `whnf`, `type_of`, `defeq`, `apply`,
`apply_from`, projection and recursor results; `tag` refusing an
unforced thunk, so a missed site is an error, never a wrong answer): Init
checks with 0 errors, but the kernel takes 6.06 s against about 4.5 s.
Of 4.12 M thunks made, 3.36 M (82%) are forced, so laziness saves only
0.76 M evaluations, while thunks add 4.1 M values and a computation met
both as an argument and as a value is two values, which doubles the
comparisons (2.77 M to 5.68 M) and the unfoldings rise (1.95 M to
2.58 M). Returning a known value in place of a thunk made identity worse
(6.47 s). So our arguments are mostly read, and the evaluation counts are
not comparable: Gruszka's `eval` counter must count something else.
The gap is not in laziness; next, compare cost per operation (instructions
per value made: about 4,400 against 2,600) on a profile of both.

Then: build Gruszka (`cargo build --release`; `cargo install susz`;
`susz pack _build/bench/Init.ndjson Init.susz`), measure it on Init and
Lean at 1 and 8 workers, then compare operation counts (values made,
evaluation and comparison misses, unfoldings) with its knobs build
against ours (`LEANOX_STATS`), to find whether the gap is work done or
cost per operation before porting anything.

**Profiles compared on Init** (superseded by "Profile against Gruszka,
after environments" at the end; one worker, `sample` at 1 ms, own time by
function grouped by role; seconds are the share times each run: Gruszka
2.9 s in all, our kernel 5.3 s):

| | Gruszka | LeanOx | gap |
| --- | --- | --- | --- |
| evaluation (`eval`, `apply_from`, thunks) | 0.55 s | 1.59 s | +1.04 s |
| environments (push, frames, `trim`, lookup) | 0.26 s | 1.06 s | +0.80 s |
| interning values and spines | 0.43 s | 0.85 s | +0.41 s |
| inference | 0.61 s | 0.95 s | +0.34 s |
| reduction | 0.14 s | 0.32 s | +0.17 s |
| comparison | 0.32 s | 0.21 s | -0.11 s |
| load, GC, other | 0.55 s | 0.27 s | -0.29 s |

Environments are the clearest structural gap (4x). Ours are frames plus
runs of up to eight pushes, and a push copies the run's values into the
slot pool so that a lookup is one read (`push` blits up to seven values;
the ninth push copies the whole environment into a frame), and `trim`
builds a new frame for every closure whose support is not the whole
environment. Gruszka's are hash-consed linked lists: a push is one
record, a one-entry environment is keyed by its value, and a lookup
walks. Most of our eval calls come from `unfold` (a definition's body
evaluated at its arguments), so evaluation's gap is likely the same
environments seen from `eval`: `extend` per call and `lookup` per
variable. Next: environments as hash-consed cons cells, bounded first by
counting pushes, lookups and their depths on Init.

**Environment counts on Init** (one worker): 10.1 M pushes that make a
new environment copy 33.2 M values (3.3 each); 1.13 M frames copy 8.8 M;
52.3 M variable lookups by index: 0: 7.2 M, 1: 7.6 M, 2-3: 12.8 M, 4-7:
11.5 M, 8-15: 7.6 M, 16-31: 4.4 M, 32 and up: 1.3 M. A plain linked list
would walk about 340 M steps where we read once: about 0.34 s if each
step hits the cache, against 1.06 s spent on environments now. So a list
environment pays only if a push becomes one record and frames mostly
disappear, and lookups stay short by trimming closures to their support
(Gruszka's design). Run length 4 and 16 measured slower than 8.

**Unfoldings by constant, Gruszka against us** (Init, one worker; Gruszka's
`knobs` build with `SK_UNFOLD_HIST=1`, ours a temporary counter in
`unfold`; after the casesOn and matcher shortcuts): 1.26 M against 1.58 M.
The same where nothing repeats (`LE.le` 29.6 k / 29.4 k, `decide` 27.6 k /
31.0 k, `LinearCombo.eval` 25.8 k / 25.5 k); about 2x on the recursive
and arithmetic ones (`List.zipWithAll._f` and its matcher 25.2 k / 51.5 k,
`List.casesOn` 26.1 k / 49.7 k, `dite` 18.1 k / 29.8 k, `ite` 14.5 k /
26.1 k, `HSub.hSub` 17.3 k / 33.0 k, `Int.add` 14.7 k / 26.2 k) and 3x on
`Option.getD.match_1` (7.6 k / 23.0 k). Gruszka's derived rules
(src/kernel/tc/rules.rs, ~1000 lines: a definition unfolded 32 times in a
session is reduced once on fresh variables, split on the recursor's
major, and later calls matching a path take the leaf; 47 k fires on Init)
are the likely source; they come with fixed limits (arity 16, 3 splits,
64 nodes, a budget of 2^16 ticks), which AGENTS.md asks us to avoid or
justify. Next: check first that our extra unfoldings are repeats of the
same value (memos lost to sessions or the lossy evaluation cache) rather
than distinct calls, which rules would not need to save.

Checked: the extra unfoldings are repeats lost when a session resets.
With sessions of 2^21 values instead of 2^17 Init unfolds 1.06 M times
(fewer than Gruszka) and makes 5.29 M values, but runs slower: Init, one
worker, interleaved, cycles min against 2^17: 2^18 +3%, 2^19 +10%, 2^21
+18%, while instructions fall 2-4%. So the tables' size, not the
reduction strategy, is what costs: a larger working set misses the cache
more than recomputing costs. Derived rules are not needed to match
Gruszka's unfolding count. (The tenth of the memory is not the kernel's
working set: see the memory breakdown below.) The lever is the size of
a value and of an environment, not more memoization.

**Where the memory goes** (Init, one worker; peak 1.03 GB, of which
about 950 MB is reached before the kernel starts):

| | size |
| --- | --- |
| .olean files read whole into heap strings (.olean 94 MB, .olean.private 260 MB, .olean.server 12 MB) | 366 MB |
| decoder memo, one 32-bit word per 8 bytes of file (`decoder`, `memo`) | about 183 MB |
| per-module node buffers (`seg_nodes`, capacity a twelfth of the file) | about 122 MB |
| the assembled store: 7.39 M terms of 20 bytes | 140 MB |

Only the store is needed after loading, and it is already near Gruszka's
whole footprint (167 MB); terms shared across modules would save only
3% (7.16 M distinct). The rest is transient and never given back. To
reach parity: map the files (`Unix.map_file`) instead of reading them
into the heap, one reader for the kernel and the IR runtime (Lean maps
them too); drop each module's memo and buffer as soon as it is
assembled (or decode straight into the final array); then a major
collection and compaction after loading. Expected peak: the store plus
the modules being decoded at once, about 200 MB on Init.

**Mapped .olean files** (done). A part is now the file mapped read-only
(`Compact.part`, `Unix.map_file`), read only through Compact's checked
readers (`u8`, `u16`, `i32`, `i64`, `word`, `sub`), which the IR runtime
uses too. Mapping alone saved little (Init 1.03 GB to 0.97 GB): decoding
touches nearly every page, and the GC does not count mapped bytes, so
the mappings stayed until after loading. What pays is unmapping each
module's parts as soon as it is decoded (`Compact.release`, which leaves
the bigarray empty so a late read fails cleanly instead of touching
freed memory). Max RSS (`/usr/bin/time -l`), 3 interleaved runs, before
and after:

| | before | after |
| --- | --- | --- |
| Init, 8 workers | 982-987 MB | 672-693 MB |
| Init, 1 worker | 948-963 MB | 603-626 MB |
| Lean, 8 workers | 3.07-3.10 GB | 1.68-1.76 GB |
| Lean, 1 worker | 3.06-3.09 GB | 1.43-1.46 GB |

Load time is about equal on Init (0.25-0.28 s either way); on Lean, 8
workers, it is 5-10% longer (median 0.82 s against 0.75 s over 6 runs),
the whole check 2-5%, though cycles fall 3% and system time by a third:
the extra wall time is page faults taken concurrently by 8 domains, not
work. `test/front_end.py` is unchanged (47-49 s against 47 s).

`Gc.compact ()` after loading was measured and not kept: it takes 40 ms
on Init and 150 ms on Lean (7% of the whole check), and saves 30-40 MB
on Init and 250 MB on Lean with 8 workers, nothing on Lean with one. A
`Gc.full_major ()` instead costs 100 ms on Lean and saves nothing. The
peak is now during decoding: memos, node buffers and the store being
assembled, the next items above.

**After mapping** (Lean, check -j 8, resident memory at the end of each
load phase): open 396 MB (heap 57 MB: the mapped pages that discovery
touches reading names and imports stay resident until each module is
decoded and released), decode 1.10 GB, assemble 1.36 GB, end of load 1.39
GB, peak 1.62-1.75 GB during checking. Tried and not kept: building the
store uninitialized and freeing each segment's node buffer as soon as it
is copied (a C free stub): the peak did not move (Init 0.69-0.70 GB, Lean
1.68 GB), since freed malloc memory stays resident on macOS. Next, in
order of size: what decoding holds per module beyond its nodes (heap
57 -> 164 MB, plus the buffers), and discovery not touching every page
(read only headers and imports at open).

**Compact terms, bounded.** Terms by kind on Init (7.39 M): applications
6.19 M (94% open), lambdas 0.63 M, pis 0.37 M, constants 0.16 M, the
rest under 0.05 M. A variable-width layout (ids become word offsets, so
an operand is still one read; closed terms drop the support word; each
kind keeps only its operands) saves about 5% of the store: applications
already use all five words. Dropping an application's spine length too
would make it 4 words, about 20% in all.

How Gruszka gets to 167 MB is different: its shared store holds the
types and definitions (17 bytes a term, like our 20), and a theorem's
proof stays encoded in the file until the worker checking it, or
unfolding it, decodes it into its own arena above the store's ids.
Terms that only proofs reach: Init 5.79 M of 7.39 M (78%), Lean 9.62 M
of 16.8 M (57%); 45.6 k of Init's 66.2 k declarations are theorems. So
the lever is proofs decoded per worker and dropped after the theorem,
not a smaller term. One shape that keeps a node read one read with no
branch: the store in shared memory mapped at the start of each worker's
own reservation, the worker's arena after it, one index space.

**Lazy proofs, bounded and designed.** Measured on check -j 8 with
theorem values not decoded (a probe, checks then fail): peak RSS Init 720
-> 350 MB, Lean 1.78 -> 1.09 GB; load Init 0.28 -> 0.18 s, Lean 0.91 ->
0.68 s. The kernel unfolds a theorem 835 times on Init, 2,013 on Lean, so
decoding a proof on demand costs almost nothing beyond checking it, and
decoding moves from the load into the parallel workers.

How a worker's decoded terms are read: a branch in `node` (store below,
arena above) costs 5% instructions and 4.5% cycles on Init (measured, not
kept). Instead one index space with no branch: the store's term array is
one reservation of address space covering every 32-bit term id (40 GB of
address space; a 32 GB reservation with a few pages written stays at 3
MB resident on this machine, untouched pages read as zero), the store in
its prefix, and workers claim chunks of ids above it from one atomic
counter (a free list when a session ends), writing only their own
chunks. A node read stays `nodes.(5*t+k)`. No new limit: the id space is
the existing 2^31-term one, shared.

Steps: (1) the store in a reservation and the chunk allocator, no
behaviour change, measured flat; (2) `S.Thm` holds a reference to its
proof (module, object), decoded by the worker into its chunks when it
checks or unfolds the theorem, with the mention checks (`dependencies`:
line and safety) done there; levels, level lists and literals of proofs
the same way; (3) a module's mapped parts released once its theorems are
checked, mapped again for a later unfolding.

**Lazy proofs, built (branch `lazy-proofs`).** Theorem proofs stay in
their files; `S.Thm p` names a proof (module, root object), decoded by
the worker that checks, unfolds or masks the theorem into its session's
arena (term ids from 2^16-id chunks above the store's, levels, lists and
literals numbered after the store's). The load walks each proof's objects
for the constants it mentions, per declaration as `dependencies` visits
terms, so the order and lines are unchanged. Measured, interleaved, 3
runs each, old = 627a1ce, machine busy (load 6-15):

| | old | new |
|---|---|---|
| Init -j 8 peak RSS | 684-690 MB | 627-640 MB |
| Init -j 8 load / kernel | 0.26-0.30 / 0.65-0.71 s | 0.24-0.25 / 0.76-0.79 s |
| Init -j 1 peak RSS | 587-627 MB | 455-468 MB |
| Init -j 1 kernel | 3.79-3.93 s | 4.40-4.54 s |
| Lean -j 8 peak RSS | 1543-1555 MB | 1215-1221 MB |
| Lean -j 8 load / kernel | 0.82-0.91 / 1.40-1.46 s | 0.83-0.86 / 1.58-1.64 s |
| Lean -j 1 peak RSS | 1412-1421 MB | 924-968 MB |
| Lean -j 1 kernel | 8.23-8.64 s | 9.46-10.63 s |

`tools/ab.sh Init 3` (one domain, load included): cycles min 12.57G ->
14.17G (+13%), instructions 39.62G -> 43.15G (+9%). Store terms on Init
7.39M -> 1.60M; the kernel makes the same values (6.69M vs 6.75M) and
unfoldings. What the kernel time pays for: decoding the proofs (0.42 s
of the 0.6 s on Init, one domain: ~70 ns an object, the memo a page
table seeded from the load), now in the kernel instead of the load. The
load is not faster: the walk (0.37 s of 0.76 s single-domain decode on
Init) costs what decoding did, since an object is walked again for each
declaration that reaches it, as terms were visited.

Where the memory is: the load peak is now 380-395 MB on Init (was 573-
585); at 8 domains the kernel phase adds about 250 MB (worker state,
arenas, and the pages of modules whose theorems are not all checked yet:
without giving those back when a module's last theorem is checked, the
peak is 930 MB). One domain stays near 390 MB through the kernel and
reaches 455 MB in its last seconds, as the old one rises by 60 MB there.

Found on the way: sharing changes the path the kernel takes. With proof
terms decoded apart from the module's types (no shared ids),
`Lean.Grind.CommRing.Mon.mul_k_eq_mul` did not finish (it reduced
`hugeFuel`, a million steps) in the context of the declarations checked
before it, though it checked in 0.02 s alone. The decoded proof is
structurally identical (compared for every proof on a module set); with
the load's terms shared again (the walk records them and seeds the
arena's memo) it checks as before. The kernel's heuristics depend on
cache state; that fragility is the kernel's, not the decoder's.

Next for memory: the per-worker state at 8 domains (vals, spines,
tables, about 25 MB each); and the pages of a module read again for a
proof, given back only when its last theorem is checked. For time: the
walk (constants per declaration without walking shared objects again).

**Where lazy proofs' time goes** (Init, one worker, after the merge):
decoding proofs is 12.7% of the kernel's samples (`Olean_store.expr` 243,
`where` 64, `page` 34 of 3,167). Keeping every module's pages resident
instead of giving them back after the load walk changes nothing (kernel
4.45/4.79 s against 4.47/5.06 s) while peak RSS rises 490 -> 810 MB: the
cost is the decoding, not page faults. The load is no faster because
walking a proof for its constants costs about what decoding it did:
both chase the same objects, once per declaration that reaches them.
To win the speed back: (1) the load needs only the constants a proof
mentions from its own module (imports come earlier by module order), so
a per-module pass that visits each object once and records, per object,
whether anything below it mentions a constant of the module, could skip
most of the walk; (2) `where` (finding an address's part, a linear
search over the parts) on every object: a module has three parts, so
checking the likeliest first, or one range table, would cut most of it.

**The line rule made complete, then the cheap walk** (branch cheap-walk).
The kernel tests a constant's line only on an inference cache miss and
its caches outlive a declaration, so .olean stores now keep `latest` too
(one parallel pass per module after the order, ~10 ms on Init and 15 ms
on Lean; workers compute it for proof terms in `Proof.add`) and
`Nbe.closed` holds every declaration's terms to earlier lines. With that,
the load's walk needs from a proof only the constants of its own module,
and walks each object once per module. Measured on Init with one loading
domain: the walk visited 7.83 M proof objects before, 5.79 M now (only
26% were re-walks across declarations), and its time fell 0.49 -> 0.40 s
of a 0.79 s decode: the walk is bound by the objects themselves (~70 ns
each), not by re-walking. The bound in FASTER.md's previous section was
too high. Interleaved runs on a loaded laptop (3 each, min; bc851c8 / line
rule / both):

| | load s | kernel s | peak RSS MB |
|---|---|---|---|
| Init -j 8 | 0.257 / 0.257 / 0.242 | 0.748 / 0.754 / 0.754 | 637 / 646 / 647 |
| Init -j 1 | 0.254 / 0.251 / 0.243 | 4.86 / 4.71 / 4.60 | 456 / 471 / 415 |
| Lean -j 8 | 0.840 / 0.847 / 0.801 | 1.631 / 1.631 / 1.640 | 1185 / 1235 / 1217 |
| Lean -j 1 | 0.845 / 0.868 / 0.844 | 9.90 / 9.69 / 9.57 | 934 / 962 / 896 |

`tools/ab.sh Init 3` (one domain, load included): instructions 43.0-43.15 G
before, 43.4-43.5 G with the line rule (+0.8%), 43.3 G with both; cycles
within noise (min 14.8 / 15.4 / 15.1 G). So the line rule costs about 1%
of instructions and 15-50 MB (a 32-bit word per term, store and arena),
the cheap walk wins back a little load time and its memory (it drops the
per-declaration stamps and met bytes). Proofs are not in a usable order
in a module's constant array (a theorem's own dependencies come later in
it for 43% of theorems on Init), so the walk cannot be skipped by order.
What remains of the load's walk is per object: making each object cheaper
(`where`, the validity checks) helps the walk and the workers' decoding
alike.

**The store cache** (branch store-cache, `lib/store_cache.ml`). The store
of a closure is written once and mapped on later runs: terms and `latest`
straight into their reservations, the tables by Marshal, each proof as a
block a worker relocates (one pass rewriting ids) instead of decoding.
Interleaved, 3 runs each on a loaded M1 Max (load average ~7), min /
median; old = 1f651d9, off = this build with `LEANOX_CACHE=off`, cold =
first run (builds, writes, then maps the file), warm = later runs:

| | load s | kernel s | total s | peak RSS MB |
|---|---|---|---|---|
| Init -j 1 old | 0.239 / 0.267 | 4.40 / 4.62 | 4.64 / 4.89 | 426 / 435 |
| Init -j 1 off | 0.235 / 0.242 | 4.20 / 4.40 | 4.45 / 4.64 | 432 / 440 |
| Init -j 1 cold | 1.09 / 1.24 | 4.17 / 4.17 | 5.41 / 5.74 | 842 / 851 |
| Init -j 1 warm | 0.046 / 0.046 | 4.16 / 4.38 | 4.21 / 4.43 | 210 / 214 |
| Init -j 8 old | 0.246 / 0.263 | 0.716 / 0.742 | 0.962 / 1.004 | 675 / 675 |
| Init -j 8 off | 0.244 / 0.247 | 0.717 / 0.721 | 0.965 / 0.991 | 679 / 679 |
| Init -j 8 cold | 1.08 / 1.21 | 0.666 / 0.667 | 1.74 / 1.87 | 850 / 854 |
| Init -j 8 warm | 0.046 / 0.046 | 0.699 / 0.742 | 0.745 / 0.788 | 505 / 508 |
| Lean -j 1 old | 0.851 / 0.869 | 8.93 / 10.29 | 9.80 / 11.14 | 957 / 981 |
| Lean -j 1 off | 0.900 / 0.922 | 8.82 / 8.91 | 9.72 / 9.84 | 967 / 974 |
| Lean -j 1 cold | 3.45 / 4.13 | 8.27 / 8.80 | 11.73 / 12.93 | 1803 / 1806 |
| Lean -j 1 warm | 0.137 / 0.140 | 8.02 / 8.37 | 8.15 / 8.51 | 420 / 421 |
| Lean -j 8 old | 0.837 / 0.905 | 1.55 / 1.66 | 2.39 / 2.57 | 1272 / 1286 |
| Lean -j 8 off | 0.826 / 0.891 | 1.56 / 1.74 | 2.38 / 2.63 | 1258 / 1280 |
| Lean -j 8 cold | 3.61 / 3.86 | 1.44 / 1.55 | 5.16 / 5.68 | 1801 / 1835 |
| Lean -j 8 warm | 0.137 / 0.137 | 1.52 / 1.57 | 1.66 / 1.71 | 789 / 797 |

- Warm load: 0.05 s on Init, 0.14 s on Lean (validate 37 ms: a stat per
  part and a resolution per import; body hash 15 ms for 570 MB in
  parallel `pread`; tables 40 ms; map 10 ms; derived tables 30 ms). Lean
  -j 8 total 2.39 -> 1.66 s (-30%), Init 0.96 -> 0.75 s (-23%).
- Kernel: relocating is cheaper than decoding. One domain: Init 4.40 ->
  4.16 s, Lean 8.93 -> 8.02 s (-10%), about the lazy-proofs cost won back;
  eight domains within noise (-2%).
- Memory: blocks are read with `pread`, so their pages are the page
  cache's, not the process's; the terms are clean file pages. Peak RSS
  Lean -j 1 981 -> 421 MB, -j 8 1286 -> 797 MB; Init -j 1 435 -> 214 MB.
- Files: Init 267 MB, Lean 570 MB (blocks 7 words a term, shared
  subterms repeated per proof: 7.8 M block terms on Init where the eager
  store had 5.8 M proof terms). The cold run pays decoding every proof
  once into blocks (~0.5 s on Lean at -j 8) and writing them: on this
  laptop macOS flushes about 250 MB/s and the write stalls in `close`
  (1.7 s of Lean's 2.5-3 s), so the cold run costs one extra old load
  plus ~3 s on Lean, ~0.9 s on Init, and twice the memory while both
  stores live. Smaller blocks would make it cheaper: the mask, spine
  length and `latest` can be recomputed from the operands (7 -> 4 words,
  but a second copy of the decoder's rules), or the module's proofs
  could share one block's common terms.

**Environments: cons lists built and measured, runs kept** (branch
list-envs). Reading Gruszka 0.3.5's code (`push_env`, `push_loc`,
`env_get`, `prune_build` in src/kernel/tc.rs) showed its environments
are not linked lists: each is a run `(start, length)` in one slot pool,
oldest first, read in one index; a push whose parent's run ends at the
top of the pool appends in place, any other push copies the parent's
run; a trimmed closure gets a whole frame. Three list shapes were built
as replacements of ours and measured against the branch point (c024b1e),
`tools/ab.sh Init 3`, one domain, interleaved (load 5-7):

| | cycles min / median | instructions |
| --- | --- | --- |
| frames + runs of 8 (before) | 16.91 / 17.07 G | 43.42 G |
| hash-consed cons cells, lookup walks | 17.63 / 17.77 G (+4%) | 44.27 G |
| cons cells, placeholders take no cell | 18.52 / 18.55 G (+8%) | 46.16 G |
| cons cells with skew-binary jump pointers | 18.22 / 18.34 G (+7%) | 44.82 G |

The plain list: 35.0 M pushes made 8.6 M cells (one probe each, no
copying) and 2.07 M trims pushed 12.5 M cells (a trim keeps the bottom
run of read variables as it is and pushes only those above it), but
33.1 M lookups walked 209 M steps (6.3 each), half of them over
placeholders. Skipping placeholders (a cell records its position, a
placeholder push is the same cell one longer) halves the steps but adds
a position test and a placeholder read to every lookup; jump pointers
cut deep walks but add two words a cell and a branch a step. A lookup
that is one read is worth more than the copies it costs.

Kept: Gruszka's actual shape. Every environment is a run in the slot
pool, outermost first; lookup is one bounds test and one read with no
frame/run branch; a push at the top of the pool writes one value; frames
from `trim` are the same kind of run, so pushing on a fresh frame is in
place too. The run limit, the collapse of a full run into a frame and the
`collapsed` table are gone. On Init 7.45 M new pushes: 3.16 M in place,
4.29 M copy 18.1 M values (before: 10.1 M pushes copied 33.2 M); trims
build 2.09 M frames of 16.5 M values, 0.80 M new. Measured against
c024b1e, interleaved, load 5-7:

| | before | runs |
| --- | --- | --- |
| Init, `ab.sh` 5 runs: cycles min / median | 16.76 / 17.10 G | 16.62 / 16.74 G (-0.8% / -2.1%) |
| Init instructions | 43.45 G | 42.89 G (-1.3%) |
| Lean, `ab.sh` 3 runs: cycles min / median | 38.18 / 38.54 G | 37.22 / 37.47 G (-2.5% / -2.8%) |
| Lean instructions | 95.72 G | 94.37 G (-1.4%) |
| Init `check -j 8` wall, min of 3 | 1.10 s | 1.07 s |
| Lean `check -j 8` wall, min of 3 | 2.80 s | 2.64 s |
| Lean `-j 8` peak RSS | 1.26-1.31 GB | 1.28-1.32 GB |

So the environment gap with Gruszka (1.06 s against 0.26 s) is not its
representation, which is now the same; what remains is how many
environments are made and read (Gruszka skips pushing arguments a body
never reads, `ARG_SKIP`, and applies first-order recursor rules without
an environment).

**Fewer environments: beta without one** (branch fewer-envs). Where
Init's environments came from (one worker, `LEANOX_STATS`, counted by
the caller of `push`; branch point 7237f14):

| site | pushes | new |
| --- | --: | --: |
| checking an application's Pi chain (`check_chain`) | 10.87 M | 2.85 M |
| beta: definition unfolded (`unfold`) | 3.73 M | 1.00 M |
| beta: lambda applied in a term (`eval_node`) | 1.63 M | 0.82 M |
| matcher's environment of its arguments | 1.58 M | 0.90 M |
| `check_lam` (both chains) | 1.60 M | 0.54 M |
| beta: matcher minor / casesOn minor / recursor rule | 0.42 / 0.20 / 0.58 M | 0.31 / 0.14 / 0.14 M |
| beta: other (`apply_spine` of a projection, quotients) | 0.30 M | 0.19 M |
| `infer` binders, comparing binders, `apply_type`, `pi_apply`, `let` | 1.58 M | 0.55 M |
| trims (closures in `eval`, `infer`, `check_lam`) | 2.95 M | 2.05 M misses, 0.80 M new frames |

Beta (`apply_from`, 2.89 M calls) pushed 6.86 M arguments; 1.21 M
(18%) were never read by the body (support bit clear), and in 1.49 M
calls the body read nothing of the closure's environment. 2.05 M of the
2.89 M bodies are first order (variables, constants, applications,
projections), the recursor rules nearly all (114 K of 116 K).

Gruszka's ARG_SKIP alone (`bind`: an unread argument gets the
placeholder, a body that reads nothing below starts from the empty
environment, a closed body gets none) moved little: environments 8.26 M
-> 7.98 M, `tools/ab.sh Init 5` cycles min 16.06 -> 16.66 G, median
16.92 -> 17.03 G, instructions -0.6%. Skipping is not where the
environments are.

What was built instead, generalizing Gruszka's first-order rules:
`eval_at t env first stop sub` evaluates a term in an environment
extended by stack slots without making it: a variable is one read of
the slots or of env, a closed term is `eval` in the empty environment,
an application evaluates its spine the same way and applies, a binder's
closure gets its frame straight from the slots (`frame_of`, shared with
`trim`); only a `let` or a binder over thirty variables makes the
environment (`bind`). Used by `apply_from` (so every beta: definitions,
recursor rules, cases and matcher minors, lambdas in terms; `apply` is
`apply_from` on one slot), by the matcher for its arguments, and by
`check_chain`, which keeps the arguments' values in slots. Nothing new
is remembered: an `eval_at` application is not in the evaluation cache
(it has no environment to key it by), which is where the extra
instructions on Lean come from. Environments on Init 8.26 M -> 2.03 M,
on Lean 16.24 M -> 5.56 M.

Steps, `tools/ab.sh Init 5` cycles min / median, interleaved, load 5-9:
beta by `eval_at` 15.37 / 16.34 -> 14.80 / 15.08 G; plus the matcher
14.77 / 15.08 -> 12.87 / 14.88 G; plus `check_chain` 13.24 / 13.87 ->
12.92 / 13.21 G. `check_chain` costs instructions on Lean (95.1 ->
100.2 G: its domains are evaluated again instead of found in the cache)
and is neutral to -3% in cycles there (7 runs each, mixed). Binding the
values lazily, at the first domain that is neither a variable nor
closed, brought Lean back to 97.8 G instructions but was slower in
cycles (34.50 against 33.42 G): making environments, not instructions,
is the cost. Final, against 7237f14 (LEANOX_CACHE=off):

| | before | after |
| --- | --- | --- |
| Init `ab.sh` 5: cycles min / median | 15.57 / 16.57 G | 14.33 / 14.54 G (-8.0% / -12%) |
| Init instructions | 42.78 G | 42.31 G (-1.1%) |
| Lean `ab.sh` 3: cycles min / median | 35.63 / 35.83 G | 34.03 / 34.10 G (-4.5% / -4.8%) |
| Lean instructions | 94.58 G | 100.05 G (+5.8%) |
| Init `check -j 8` wall, min of 3 | 1.15 s | 0.99 s |
| Lean `check -j 8` wall, min of 3 | 2.93 s | 2.66 s |
| Lean `-j 8` peak RSS | 1.32-1.33 GB | 1.21 GB |

Open: the Lean instructions. An `eval_at` result could be remembered
under a key made of the term and the slot values it reads, without an
environment; and what is left (Init 2.03 M: trims, binders that open a
free variable) is the next count to take.

**`eval_at` results: counted, cached two ways, not kept** (branch
chain-memo, off b84e9d1). How often `eval_at` evaluates the same
application, projection or `let` again with the same values: keyed
exactly by session, term, substitution and the values the term reads
(stack slots and environment alike), unbounded, at each caller's call
(one worker, `LEANOX_CACHE=off`; "saved" is the evaluations inside the
repeated calls, not counting a repeat inside a repeat):

| caller | Init calls | repeats | evaluations saved / spent | Lean calls | repeats | saved / spent |
| --- | --: | --: | --: | --: | --: | --: |
| beta (`apply_from`) | 2.45 M | 0.67 M (27%) | 2.43 / 24.7 M | 3.78 M | 0.96 M (25%) | 3.36 / 43.7 M |
| matcher arguments | 0.10 M | 0.03 M | 0.10 / 0.29 M | 0.16 M | 0.04 M | 0.13 / 0.46 M |
| `check_chain` domains | 2.37 M | 1.51 M (64%) | 3.79 / 7.09 M | 5.28 M | 3.73 M (71%) | 10.9 / 18.7 M |
| `check_chain` codomains | 1.29 M | 0.54 M (42%) | 2.35 / 9.28 M | 2.60 M | 1.24 M (48%) | 10.5 / 25.7 M |

Of all evaluations that is 15% on Init (8.7 of 57.4 M) and 20% on Lean
(25 of 127 M). Keying by the closure's environment id and the stack
values instead of all values read finds the same repeats within 1%.
Domains repeat most and are small (Lean, `check_chain`: a term reading
one value repeats 85% of the time, two 58%, three 50%); of the 10.5 M
codomain evaluations saved on Lean, 4.4 M are in 70 calls reading 15-16
values.

Two keys were built, both sound (no hash stands for values):

- The frame the term reads (`frame_of`, hash-consed, the trimmed
  environment that would have been built), then `eval` in it, so the
  result is in the evaluation cache under (term, frame, substitution).
  Domains and codomains: Lean evaluation misses 35.6 -> 25.9 M, but
  environments 5.56 -> 7.99 M; Lean instructions -3.3%, cycles min
  29.92 -> 29.96 G; Init cycles min 12.59 -> 13.18 G, instructions
  +1.5%. Domains alone: instructions unchanged, cycles +0.7%.
  Codomains alone (the best, left in the code as `eval_memo`): Lean
  `ab.sh` 5 cycles min / median 35.41 / 35.93 -> 35.33 / 35.84 G,
  instructions 100.0 -> 97.5 G (-2.5%); Init two rounds of 5, 15.12 /
  15.16 -> 15.15 / 15.46 G and 15.00 / 15.18 -> 15.28 / 15.38 G,
  instructions +0.7%; `check -j 8` min of 3 Init 1.03 -> 1.07 s, Lean
  2.60 -> 2.63 s.
- A term that reads one value (its outermost variable), keyed by term,
  value and substitution in a Memo_cache of its own: Lean evaluations
  127.4 -> 122.4 M but instructions 100.0 -> 100.3 G and cycles min
  35.59 -> 35.71 G; with frames for the rest, instructions 97.1 G and
  cycles 35.88 G.

So the repeats are many but cheap: what a repeated domain or codomain
costs to evaluate again (mostly a closed term in the front table, a
variable read and an application interned) is about what a frame or a
probe costs to find it. The +5.8% instructions after b84e9d1 are paid
for in cycles by the 6 M environments not made; recomputing is the
cheaper side. Not kept; the codomain frame is left on the branch as WIP.

Where Init's 2.03 M environments come from after b84e9d1 (new
environments by caller, one worker; Lean in brackets, 5.56 M):

| caller | calls | new |
| --- | --: | --: |
| closure frames in `eval_at` (lambdas and Pis in beta bodies, matcher arguments, chains) | 2.73 M | 679 K [1.39 M] |
| trims: closures in `eval`, `check_lam`, `infer` of a lambda | 1.42 M | 222 K [652 K] |
| `check_lam`: the lambda's side (opens a free variable, then `infer`) | 0.80 M | 309 K [940 K] |
| `check_lam`: the expected type's side (evaluated only) | 0.80 M | 203 K [657 K] |
| comparing binders (`binding`, evaluated only) | 0.45 M | 182 K [482 K] |
| `infer` of a Pi body / lambda body / `let` body | 0.45 M | 203 K [718 K] |
| instantiating a Pi: `apply_chain` / `apply_type` / `pi_apply` | 0.65 M | 187 K [533 K] |
| `let` in `eval`, `let` or a wide binder in `eval_at` (`bind`) | 0.06 M | 43 K [187 K] |

Grouped: closures' frames 0.90 M (44%), binders opening a free variable
0.88 M (44%: 0.50 M that `infer` needs as its cache key, 0.39 M only
evaluated), Pi instantiation 0.19 M (9%), `let` (with `infer` of a `let`
body) 0.06 M (3%).

Recommendation: stop reducing environments. What is left is either a
closure's frame, which is the closure's identity (hash-consed, 2.73 M
calls finding 0.68 M new), or an environment `infer` keys its cache by.
The evaluated-only chains (expected side of `check_lam`, `binding`,
`apply_chain`/`apply_type`/`pi_apply`: 0.57 M, 28%) could read their
free variable or argument from a stack slot the way `check_chain` does,
but `check_chain`'s 2.85 M environments were worth about 2% of Init
cycles and this result says the evaluations they would give up are no
cheaper to remember: the bound is under 1%. The next gap to Gruszka is
not in environments.

## Profile against Gruszka, after environments

Re-profiled on 2026-12-15 at 4e1bad7 (after the casesOn and matcher
shortcuts, lazy proofs, the store cache, environments as runs and
`eval_at`), with the method of "Profiles compared on Init" above:
Init, one worker, `sample` at 1 ms, own time by function grouped by
role, two profiles of each checker summed (LeanOx 8,001 samples,
Gruszka 5,695), seconds being the share times the median unprofiled
run. Gruszka is the 0.3.5 release build in ~/src/lean/gruszka on the
same `Init.susz`; LeanOx is `check -j 1` with `LEANOX_LOAD_JOBS=1` and
a warm store cache.

Totals, five runs each, interleaved (M1 Max, load average 5-6):

| | Gruszka | LeanOx | ratio |
| --- | --: | --: | --: |
| wall, min / median | 3.01 / 3.05 s | 4.31 / 4.35 s (load 0.085 s) | 1.43 |
| cycles, min / median | 8.01 / 8.13 G | 11.48 / 11.57 G | 1.42 |
| instructions | 20.24 G | 31.97 G | 1.58 |
| peak RSS | 173 MB | 183 MB | |

At the last comparison (2026-12-14) the numbers were 2.89 s against
5.9 s and 20.2 G against 44.4 G instructions: the gap fell from 2x to
1.43x, and memory is at parity.

| | Gruszka | LeanOx | gap |
| --- | --: | --: | --: |
| evaluation (`eval`, `eval_at`, `eval_node`, `apply_from`, `spread`; Gruszka `thunk_nv`, `eval_loop`, `eval_node`, `beta_from`) | 0.50 s | 1.15 s | +0.65 s |
| interning values and spines (`intern_join`, `closure`, `add_value`; `neu_spine`, `intern_vmap`) | 0.37 s | 0.84 s | +0.47 s |
| decoding proofs (`relocate`, `pread`; `decode_block`) | 0.11 s | 0.29 s | +0.18 s |
| environments (`frame_at`, `bind1`, `frame_of`, `agree`; `push_env`, `prune_build`, `same_used_entries`) | 0.38 s | 0.50 s | +0.11 s |
| comparison (`defeq`, `alike`, `quick`, `same_args`; `defeq_ne`, `same_term`, `same_val`) | 0.25 s | 0.36 s | +0.10 s |
| unfolding, rules, whnf | 0.17 s | 0.23 s | +0.05 s |
| universe levels | 0.09 s | 0.08 s | -0.01 s |
| GC, allocation, libc | 0.07 s | 0.05 s | -0.02 s |
| other | 0.09 s | 0.07 s | -0.02 s |
| other tables and memos (Gruszka's term names `nm_node`/`nv`, hash maps, session clears; our `Int_table`, table fills) | 0.14 s | 0.05 s | -0.09 s |
| inference (`infer`, `check_chain`, `check_args`, `check_lam`, `open_local`; `infer_full`, `infer_core`, `sh_get`, `eq_sh`, `domain_neutral`) | 0.87 s | 0.74 s | -0.13 s |
| total | 3.05 s | 4.35 s | +1.30 s |

Environments went from +0.80 s to +0.11 s and inference is now ours.
The checker's logic (inference, comparison, unfolding, levels) costs
the same in both (1.41 s against 1.38 s); the evaluator (evaluation,
interning, environments) is +1.24 s of the +1.30 s.

Operation counts (`LEANOX_STATS` with temporary counters in a scratch
copy; Gruszka's `cnt` build with `SK_DECL_INSTR=1`):

| | Gruszka | LeanOx |
| --- | --: | --: |
| values made | 7.65 M (2.2 M of them thunks) | 6.75 M |
| neutral spines interned: calls / found / made | 9.09 / 4.17 / 4.91 M | 15.28 / 10.36 / 4.92 M |
| other interns | 13.7 M | 8.2 M |
| `eval_at` calls: variables / closed / applications / binders | | 57.7 M: 23.6 / 19.3 / 11.4 / 2.7 M |
| closed terms through the front table (hits) | | 34.5 M (30.6 M) |
| open evaluations through the lossy cache (hits) | | 8.8 M (4.1 M) |
| proof terms decoded or relocated | | 7.84 M read, 1.87 M found in the memo, 5.97 M made |

Our evaluations by the innermost caller: checking an application's
arguments 34.1 M of 58.0 M (domains 10.0 M, argument values the
codomain reads 6.8 M, codomains 10.6 M, `check_args` 6.8 M),
`check_lam` 5.2 M, `whnf` 7.6 M, `defeq` 9.6 M, other inference 1.5 M;
of the spine interns, 8.3 M of 15.3 M come from checking applications.
(`sample` cannot attribute LeanOx time to callers: most OCaml stacks
come back unwalked, so callers were counted instead.)

### 1. Evaluation (+0.65 s) and interning (+0.47 s)

These two are one path: an application's spine is evaluated argument
by argument (`eval_at`, `eval_node`) and, when the head is not a
lambda, interned whole (`apply_from` -> `mk_apps` -> `intern_join`).
Both checkers make the same number of new neutral values (4.91 M and
4.92 M), but we intern 6.2 M more spines that already exist (10.36 M
found against 4.17 M).

Where Gruszka avoids them is in checking applications (`infer_core`'s
APP case in src/kernel/tc.rs): (a) a direct-mapped memo `tdm` resumes
at the longest prefix of the spine already checked in an environment
agreeing on the entries the prefix reads; (b) a domain that is an
application is checked against the argument's inferred type without
evaluating it (`domain_neutral`: the type's spine is matched against
the domain term, variables read from the environment, inner
applications through the canonical-application memo); (c) an argument
is pushed as a thunk, or found through `cdm`, a direct-mapped memo of
neutral applications keyed by (term, level substitution) and validated
by comparing only the environment entries the term reads
(`same_used_entries`), not by an exact key; (d) a Pi codomain stays a
(term, environment) pair and is evaluated only when it is not a Pi.
We evaluate every domain, every argument a codomain reads, and every
codomain, and `eval_at` has no memo at all.

Bounded by porting (b) into a scratch copy (`dom_match`: an
application domain whose evaluation would be exactly the inferred
type, decided by reading variables and closed terms and matching the
spine, so false says nothing): it decides 1.98 M of 2.65 M application
domains, `eval_at` calls fall 57.7 -> 48.7 M and spine interns 15.3 ->
13.1 M, Init checks with 0 errors. Interleaved against the same build
without it: 5 runs, cycles min 11.51 -> 11.49 G, median 11.58 ->
11.74 G; 7 runs, min 11.28 -> 11.43 G, median 11.63 -> 11.57 G;
instructions 31.97 -> 31.75 G (-0.7%). No change in cycles. Like the
`eval_at` caches above, this says a re-evaluation that finds an
existing value is cheap: the value's record and spine are in the cache
because something just touched them. The count gap is not where the
time is; (a), (c) and (d) remove more of the same kind of work, and
lazy arguments were measured slower before.

What the time is: per operation, on memory. The hottest instructions
in `eval_at` and `eval` are the first read of a term's node (stores'
`nodes`, five 32-bit words a term, read at random as bodies are
walked), then the front table's compare (a 393 KB direct-mapped table);
in `intern_join` they are the read of the `vtab` slot and of the value
record it names (the samples land on the instructions just after
those loads). Gruszka pays the same reads per call (`sp.find` reads
its table, the value, the spine); its call costs about 35 ns against
our 44 ns (`neu_spine` 0.32 s for 9.09 M, `intern_join` 0.67 s for
15.28 M). Its table keeps a 32-bit hash tag beside each id, so a
colliding slot is passed without reading the value; we pass 0.13
colliding slots a call, so tags would save at most 2 M record reads
(about 0.05 s). Bound for interning by table design: matching
Gruszka's cost per call, 9 ns x 15.3 M = 0.14 s (3%); the count gap,
measured above, about nothing.

### 2. Decoding proofs (+0.18 s)

We read 7.84 M block terms (45.8 K blocks, 222 MB by `pread`, 0.07
s) and relocate each (0.22 s): a memo probe per object (the page
table that shares terms between proofs of a session; 24% are found
there), a rewrite of its ids, and six words written. That is 37 ns a
term made. A block repeats every subterm it shares with other proofs
of the module (7.8 M block terms for 5.8 M distinct), which is why the
memo probe is needed. Gruszka's blocks (`decode_block`, `push_expr` in
src/kernel/env.rs) refer to a shared term by its id in the main store
(`Ref::Main`) and to their own terms by position (`Ref::Block`), so
decoding is one linear pass over a compact stream (Init.susz is 36 MB
in all, against our 267 MB cache), with no memo to probe; ranges and
used masks are computed from the children as each node is pushed.
Bound: 0.18 s (4% of Init on one worker) to reach Gruszka's cost,
0.29 s (6.7%) if decoding were free. The same change shrinks the cache
file and the cold run's write, since shared terms are written once.
Built: see "Proof blocks that own only their proof" below.

### 3. Environments (+0.11 s) and comparison (+0.10 s)

Environments are now Gruszka's layout and count; what is left is
`frame_at` hashing a frame's values where Gruszka's `prune` first
probes a direct-mapped table keyed by (environment, used mask), and
`bind1` for binders. Comparison is `alike` (0.10 s), which Gruszka's
`same_term` matches. Each is under 3% and has no single cause.

### Recommendation

The evaluator holds nearly all of the gap, but no structural change
in what it computes is left to bound: fewer environments (done),
lazy arguments, `eval_at` caches and now Gruszka's domain check each
remove evaluations that turn out to be cheap. What remains is the cost
of the reads each operation makes (term nodes, the front table, the
value table and records), which needs a cache-miss profile by
instruction, not counts, before anything is built. The one structural
change with a measured bound is the proof blocks: blocks that refer to
the module's shared terms by store id and to their own by position,
decoded in one pass with no memo (Gruszka's Main/Block references).
Worth up to 0.18-0.29 s on Init with one worker (4-7%), in the
workers (so at every thread count), and a smaller cache file.

## Proof blocks that own only their proof (branch compact-blocks)

Gap 2 above, built. Measured first: on Init, the 45,588 blocks held
7.84 M terms for 5.78 M distinct objects; 0.68 M objects are reached by
two or more proofs of their module (12% of the distinct), and they
made 2.74 M of the block terms, four blocks each on average. Three
ways to stop repeating them: repeat them anyway with no memo (fresh
copies per proof, so the arena would differ from the file's and the
kernel's caches would see different ids for the same term), a shared
block per module decoded once per worker session (whole, needed or
not, and again in every session), or what Gruszka's pack does, MAIN
holding every term not reached by exactly one theorem. The last is
taken: the load's walk, which already visits every object of a
module's proofs once, decodes an object into the module's segment
when a second proof meets it (the `again` hook of the decoder; owner
of each object word kept beside the walk's memo), and records it like
the terms the proofs share with types and values. Then no two proofs
of a module make a term of the same object, a proof decodes to the
same terms whatever its session decoded before, and a block needs no
memo: one linear pass, references to the store or to earlier terms of
the block. The file decoder is unchanged (it still probes, for a
proof's own sharing and for constants) and `cache_compare` holds
exactly (Init 45,588 proofs, 5.10 M arena terms, sessions of 1, 64 and
all; Lean 89,752 proofs, 8.44 M). Store terms: Init 1.60 -> 2.28 M,
Lean 7.20 -> 8.37 M; they are decoded once per process, mapped from
the cache, and shared by every domain and session.

Two block formats, interleaved against the base (67dfe8e), warm, each
with its own cache, M1 Max at load average 6-10; min / median of 5
(cold: 3) runs, wall seconds:

| | base | stored (6 words) | recompute (kind + operands) |
| --- | --: | --: | --: |
| Init -j 1 | 4.03 / 4.16 | 3.89 / 3.95 | 3.93 / 4.01 |
| Init -j 1 cycles, instructions | 10.76 / 11.11 G, 31.95 G | 10.38 / 10.55 G, 31.16 G | 10.49 / 10.72 G, 31.78 G |
| Init -j 8 | 0.67 / 0.68 | 0.62 / 0.63 | 0.63 / 0.64 |
| Lean -j 1 | 9.07 / 9.49 | 8.72 / 9.10 | 8.61 / 9.19 |
| Lean -j 8 | 1.59 / 1.69 | 1.51 / 1.62 | 1.49 / 1.75 |
| Init cold -j 8 | 1.38 / 1.45 | 1.28 / 1.29 | 1.27 / 1.32 |
| Lean cold -j 8 | 3.39 / 3.46 | 3.29 / 3.32 | 3.26 / 3.41 |
| Init cache file | 267 MB | 185 MB | 124 MB |
| Lean cache file | 570 MB | 431 MB | 330 MB |
| peak RSS Init -j 1 / -j 8 warm | 175 / 406 MB | 185 / 392 MB | 188 / 389 MB |
| peak RSS Lean -j 1 / -j 8 warm | 382 / 714 MB | 396 / 700 MB | 397 / 681 MB |

- Stored: a block term is head, operands, support and `latest` (the
  object word goes: nothing reads it now). Recompute (branch
  compact-blocks-recompute, one commit on top): a term is its kind and
  one to three operands, and relocation makes the head's flags and
  range, an application's spine length, the support and `latest` from
  its operands as the decoder does (`Olean_store.late` shared by both;
  the head and support rules are written a second time, beside the
  decoder's). It is 2.3 words a term against 6, a third smaller file,
  and more work per term (+0.6 G instructions on Init -j 1). Repeated
  on Init -j 1 alone, 7 runs (load average up to 16): stored 3.98 /
  4.15 s, cycles 10.61 / 11.08 G; recompute 4.13 / 4.24 s, 11.03 /
  11.20 G: recompute about 2-4% slower than stored, still no slower
  than the base median. Lean -j 8 repeated: base 1.79 / 2.11, stored
  1.63 / 1.79, recompute 1.55 / 1.79.
- Without the cache (`LEANOX_CACHE=off`, -j 8) the load decodes the
  shared terms: Init load 0.268 -> 0.302 s, Lean 0.885 -> 0.947 s,
  repaid in the kernel (total Init 1.00 -> 1.01 s, Lean 2.55 -> 2.53
  s); peak RSS Init 582 -> 612 MB, Lean 1175 -> 1330 MB.
- A malformed level or literal inside a shared proof term now fails
  the module's load (the segment decoder reads them; the walk does
  not) instead of that theorem's check. Both reject.

## Loader and proof relocation, 2026-12-15

The loader now uses its segment object memo to remember which proof
first visited each expression. There is no second ownership array.
A fresh arena is already a log of its chunks in allocation order. The
cache writer can read that log directly. The reader reserves a span of
term ids for the whole block, so one offset per chunk replaces one
entry per term. The same code translates operands for assembly, writing
and reading. The format is unchanged.

M1 Max, Lean 4.36.0, interleaved AB/BA against a379731. Each binary
had its own cache directory because a build replaces an older build's
cache for the same root. Cold means rebuilding the store, with no OS
page cache flush. Times are LeanOx load plus kernel, minimum / median
seconds. RSS is median peak resident MB measured with /usr/bin/time -l.

| Root | Jobs | Cache | Pairs | Before | After | RSS before → after |
| --- | ---: | --- | ---: | --- | --- | --- |
| Init | 8 | warm | 15 | .620 / .631 | .618 / .637 | 403 → 407 |
| Lean | 8 | warm | 9 | 1.479 / 1.497 | 1.465 / 1.493 | 726 → 717 |
| Init | 1 | warm | 5 | 3.959 / 3.995 | 3.894 / 3.939 | 190 → 192 |
| Init | 8 | cold | 5 | 1.199 / 1.214 | 1.164 / 1.254 | 822 → 829 |
| Lean | 8 | cold | 5 | 3.016 / 3.061 | 3.043 / 3.096 | 1884 → 1887 |
| Init | 8 | off | 5 | .922 / .952 | .949 / .978 | 632 → 606 |
| Lean | 8 | off | 5 | 2.424 / 2.486 | 2.379 / 2.414 | 1399 → 1326 |

Wall times are mixed. Median instructions fell in all seven samples,
including 34.09 → 33.81 billion for warm Init with eight workers.
The clearest improvement is less live memory during direct decoding.
Recheck Init after the next kernel change.

## Rust review and worker lifetime, 2026-12-15

Reviewed slean cde3f9a7f → 1066636f3 and Gruszka 5f61b5d → 3e395ad.
The timings here compare LeanOx builds on this M1 Max, with Lean 4.36.
The older Rust comparison table above still belongs to its original
builds.

- **Proofs.** Gruszka's shared terms and private proof blocks are now
  in format 2. slean 4236da688 defers proof bodies in the source files,
  which LeanOx already does on a direct load.
- **Soundness and coverage.** The slean 2f720ea98 audit exposed a
  same-block visibility gap in LeanOx. The two codebases arrived at the
  bad verdict differently. LeanOx opened the entire line too early even
  on a cold check. The fix in 220453f also covers a primed inference
  cache. That commit adapts 19200fe30 for compiler-generated partial
  definitions. The Lean module in test/data/PartialBlock.lean exercises
  the actual object layout.
- **Wide frames.** slean 6a52857ee and 17c1f344c intern just the values
  read by a wide closure. LeanOx already trims up to 60 slots and keeps
  larger environments whole. In an instrumented eight-worker run, 2,791
  of 1,531,144 trims on Init and 86,522 of 4,548,335 on Lean exceeded
  60. These are frequencies, not costs. Measure retained slots and time
  on a large recursive match before adding a second frame layout.
- **Memory.** slean e461361e7 releases tables grown by a large proof,
  while feb7a02c1 and 939c3d9b7 bound concurrent heavy proofs and defer
  some checks. Only one session on each of Init and Lean crossed four
  times the target value count in the instrumented runs. Check this
  again on larger libraries. LeanOx did have a more immediate retention
  problem. A process-wide list for statistics held every past store
  worker, even without statistics enabled. The new scheduler scopes
  evaluators and bridges to one invocation. A weak-reference test
  checks that keeping counts does not retain the store.

### Size of a worker session

Gruszka 074c031 budgets twice a core's share of L2. The performance
cores here share 12 MiB across four cores. slean 92d3b2722 divides
a budget across workers. LeanOx measures sessions in values, whose
spines, environments and side tables vary in size. A byte budget
cannot be converted to values by counting the value record alone.

A temporary instrumented build tried five sizes from 32,768 through
131,072. The three smaller sizes were repeated in rotating order,
nine warm runs each at eight workers. Cells are minimum / median total
seconds, followed by median peak MB.

| Root | 32,768 values | 49,152 values | 65,536 values |
| --- | --- | --- | --- |
| Init | .625 / .669, 351 | .632 / .664, 370 | .632 / .678, 399 |
| Std | 1.076 / 1.135, 491 | 1.056 / 1.100, 514 | 1.056 / 1.106, 540 |
| Lean | 1.474 / 1.591, 674 | 1.493 / 1.587, 708 | 1.470 / 1.549, 727 |

The smaller sessions save memory but cost extra work and lose time on
Lean. Keep the current 65,536 values with more than two store workers.
The experimental switches and counters are absent from release code.

### Select the first 512 jobs without sorting the closure

A run with no matching declaration under LEANOX_ONLY spent 116–136 ms
in the Lean kernel phase, including planning, scheduling and primitive
setup. Only the first 512 jobs need ranking. A min-priority queue keeps
those jobs while scanning weights once. Its lightest entry is a cutoff
for the rest of the scan. Earlier positions win ties, and all remaining
jobs keep their order. One inverse permutation marks the winners and
restores the output order. No weight or position has to fit a bit field.

Against 220453f, isolated warm caches, interleaved AB/BA. Seconds are
minimum / median. The last column is median peak MB.

| Root | Jobs | Pairs | Total before | Total after | Kernel before | Kernel after | RSS |
| --- | ---: | ---: | --- | --- | --- | --- | --- |
| Init | 8 | 9 | .652 / .665 | .609 / .644 | .606 / .621 | .564 / .599 | 400 → 403 |
| Std | 8 | 9 | 1.075 / 1.101 | 1.012 / 1.039 | 1.006 / 1.032 | .943 / .967 | 540 → 540 |
| Lean | 8 | 9 | 1.488 / 1.579 | 1.395 / 1.434 | 1.353 / 1.438 | 1.259 / 1.296 | 719 → 720 |
| Init | 1 | 3 | 3.950 / 3.993 | 3.883 / 3.929 | 3.880 / 3.924 | 3.813 / 3.858 | 191 → 191 |

Reproduce on macOS with `tools/ab.sh Lean 9 BEFORE AFTER 8`. The helper
warms each build separately, checks exit status and error counts, and
reports elapsed times, cycles, instructions and peak memory. Use
`LEANOX_CACHE=off` for direct decoding.

### Two ideas for the front end

slean 1066636f3 restores initializer effects from an import image
when it can replay the stored state. LeanOx's Ir_eval.initialize_module
runs imports before the current module and runs each module once per
program. Some initializers set values, others perform IO. Measure how
much time a second process spends in initializers first. An image
experiment would have to preserve reference identity, registrations
and side effects, and rerun initialization on unsupported inputs. Keep
this strictly separate from the kernel's proof cache.

slean 0cc15d061 retains expensive closed reductions across declarations.
The relevant LeanOx workload is repeated front-end Kernel.check_decl
calls. The bulk evaluator already reuses values in a session, and
SHARED.md bounds the benefit of additional sharing across domains.
Count repeated expensive closed reductions in the bridge separately
before changing the evaluator. IR execution stays disabled for proofs.

## Complete check after separating direct loading from cache creation

The first combined test against 538ab34 showed a regression with the
cache disabled. Median peak RSS on Lean went from 1,221 to 1,300 MB.
Promotion was preparing relocatable proof blocks even on a path that
would never write one. Olean_walk now uses the session memo for
on-demand checking. Only the cache builder asks for independent blocks.
Both paths use the same expression decoder, dependency walk and kernel.

Final comparison against 538ab34 on the M1 Max with eight workers.
Warm and direct used `tools/ab.sh` with seven pairs and eight loading
domains. Cold used five interleaved pairs with a separate directory per
build, deleting each root's store before its run. The OS file cache
was left alone. Each pair checked the same Lean 4.36 closure with zero
errors. Times are minimum / median load plus kernel seconds. The last
two columns give median instructions in billions and median peak MB.

| Root | Cache | Before | After | Instructions | Peak RSS |
| --- | --- | --- | --- | --- | --- |
| Init | warm | .6602 / .6864 | .6152 / .6512 | 34.96 → 33.80 | 424 → 406 |
| Std | warm | 1.1388 / 1.1632 | 1.0149 / 1.0485 | 62.04 → 59.74 | 554 → 540 |
| Lean | warm | 1.5440 / 1.5853 | 1.4090 / 1.4515 | 78.20 → 75.70 | 742 → 724 |
| Init | cold | 1.2484 / 1.2767 | 1.1487 / 1.1963 | 57.65 → 54.21 | 879 → 831 |
| Lean | cold | 3.1880 / 3.2109 | 2.9871 / 3.0659 | 128.49 → 123.68 | 1892 → 1854 |
| Init | off | .9099 / .9162 | .8856 / .9048 | 44.87 → 44.90 | 593 → 591 |
| Std | off | 1.5344 / 1.6804 | 1.4854 / 1.5561 | 78.05 → 78.24 | 834 → 829 |
| Lean | off | 2.3789 / 2.4404 | 2.3375 / 2.4128 | 105.24 → 105.33 | 1209 → 1214 |

Warm medians fell by 5.1%, 9.9% and 8.4% respectively. The direct path
had slightly higher instruction counts, within 0.3%, and a 5 MB rise
in median peak memory on Lean. Its small changes in elapsed time on
Init and Lean are within the noise of this machine.

## Fresh Rust builds, 2026-12-15

M1 Max, native arm64 release builds of LeanOx 79985fc, slean 1066636f3
(`slean-kcheck`) and Gruszka 3e395ad. Lean 4.36.0. Each entry is the
minimum / median elapsed seconds from process launch through exit.
The timer includes import and checking. A warm-up precedes each series.
There were seven interleaved runs per tool at eight workers, three on
one. This section measures different workflows. The kernel-only tables
above have a different timing boundary.

### Reading the installed modules

| Module | Workers | LeanOx warm | slean default | LeanOx direct | slean deferred proofs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Init | 8 | .624 / .641 | 1.326 / 1.395 | .905 / .916 | 1.366 / 1.414 |
| Std | 8 | 1.055 / 1.085 | 2.184 / 2.241 | 1.486 / 1.623 | 2.220 / 2.402 |
| Lean | 8 | 1.457 / 1.470 | 3.159 / 3.194 | 2.311 / 2.358 | 3.269 / 3.337 |
| Init | 1 | 3.983 / 4.007 | 4.468 / 4.674 | | |

LeanOx ran `check -j N LIB/ROOT.olean`, slean ran
`check --olean --roots=ROOT -j N LIB`. The first pair uses LeanOx's
existing mapped store and slean's default loader. For the last two
columns we ran a separate alternating series with `LEANOX_CACHE=off`
and slean's `--cold-proofs`. Both defer proofs in the original modules.
OS file caches were warm throughout. Tools report different totals.
LeanOx reported 66,150 / 111,901 / 212,552 declarations and zero errors.
slean accepted 64,714 / 109,203 / 204,450 declarations respectively.
The same module root need not give the same unit of work.

### Reading Kernel Arena exports

| Module | Workers | Gruszka on Susz | slean on NDJSON |
| --- | ---: | ---: | ---: |
| Init | 8 | .506 / .529 | .744 / .750 |
| Std | 8 | .857 / .887 | 1.175 / 1.250 |
| Init | 1 | 2.904 / 2.909 | 4.203 / 4.481 |

Arena b26c629, `_build/tests/{init,std}.ndjson`, 58,547 and 101,146
declarations. Gruszka read the same exports after `susz pack` with
Susz 0.7.1. Packing was outside the timer. Both accepted both exports.
These files have fewer declarations than the corresponding module
closures. LeanOx's export reader also has a substantial cost. In a
single diagnostic run with `LEANOX_STORE=1` on Init, it spent 4.48 s
loading and 2.19 s checking. That observation warrants a separate
profile before generalizing the module results to export processing.

### What to carry over from Gruszka

Gruszka 3da9209 resumes a checked application prefix at the next Pi
binder. Its saved state is a term, environment and level substitution.
LeanOx walks the same chain with the arguments on the worker's stack.
Saving a prefix in our ordinary inference cache materializes a closure
and its environment. The stack cannot escape the current call.

Instrumented the spines of application inference misses at eight
workers. A temporary 8,192-entry table remembered the last environment
by prefix, inference key and visibility limit. The estimate allows
prefixes even when no syntactic Pi follows. It measures a potential
saving in arguments, with no estimate of the cost of saving them.

| Root | Arguments | In a reusable prefix | In identical environments | Already in exact inference cache |
| --- | ---: | ---: | ---: | ---: |
| Init | 11.27 M | 2.77 M | 2.09 M | .37 M |
| Lean | 23.28 M | 5.20 M | 3.83 M | .47 M |

Two trials used the existing inference cache to check the longest
candidate prefix. One chose recently seen prefixes and one marked
shared nodes in the decoder. Five rotating runs each, warm load plus
kernel, eight workers, minimum / median seconds against 15a939f.

| Root | Baseline | Recently seen | Shared |
| --- | ---: | ---: | ---: |
| Init | .618 / .623 | .619 / .680 | .584 / .652 |
| Lean | 1.425 / 1.468 | 1.437 / 1.453 | 1.443 / 1.461 |

The shared version cut Lean's median instruction count from 75.70 G
to 73.49 G. A separate counted run showed 125 M evaluations against
136 M, but 15.78 M values against 15.38 M and 6.26 M environments
against 6.00 M. Neither trial gave a dependable improvement. Both
were dropped. A future experiment should bound the cost of keeping
Gruszka's continuation directly before changing the store.

Gruszka c6d3c56 also reuses inference in environments agreeing on
the variables a term reads. LeanOx had this test, with two caches
indexed in lockstep. One four-word entry now holds the term, the
inference key, the previous environment and its type. OxCaml returns
both results in an unboxed pair. This saves 128 KiB per worker and
removes the requirement that two caches have identical indices and
eviction histories. Collisions and session clears evict both results.

Nine alternating warm pairs at eight workers against 15a939f, before
sealing the cache interface. The columns give minimum / median total
seconds and median cycles in billions.

| Root | Before | Paired | Cycles |
| --- | ---: | ---: | ---: |
| Init | .599 / .636 | .596 / .606 | 12.12 → 11.66 |
| Std | 1.042 / 1.123 | 1.020 / 1.108 | 20.98 → 20.51 |
| Lean | 1.407 / 1.439 | 1.377 / 1.419 | 27.03 → 26.30 |

Seven more pairs in reverse order with the final module interface
gave .605 / .618 → .597 / .601 on Init and 1.414 / 1.440 → 1.387 /
1.398 on Lean. Median cycles fell 11.83 → 11.63 G and 27.07 → 26.30 G.
Median RSS moved 400 → 400 MB and 723 → 728 MB. The fixed saving in
table storage is smaller than the run-to-run variation in process RSS.

### Keeping constructor syntax when it matters

In Gruszka 3e395ad, `src/kernel/induct.rs` keeps a syntactic closure for
the nested occurrence test. LeanOx already has an unreduced term view
in Store_bridge. We tried three ways of using it. The goal was to match
Lean's recursive flag and distinct nested families without giving up
the flat checker for ordinary inductive types. Every build still
checks rule types and positivity.

- Generating recursors for every block fixed the two Arena examples
  but increased the Lean median from 1.468 to 1.526 s, 75.70 to
  79.18 G instructions and 722 to 783 MB in the rotating measurement
  series above (five runs per build).
- Using syntax for any lambda, let or projection still sent ordinary
  functions to the generator. On Lean, seven pairs against 33d7a7b
  went from 1.426 to 1.506 s and 724 to 750 MB.
- Looking for an actual beta redex, let or projection in constructor
  types keeps ordinary binders on the evaluator path. Seven pairs on
  Lean in reverse order gave 1.387 / 1.397 → 1.414 / 1.436 s, 75.77 →
  75.80 G median instructions and 722 → 722 MB median RSS.

The last comparison had a small elapsed-time increase. Nine pairs of
the combined changes against 79985fc gave mixed results. Times are
minimum / median warm load plus kernel seconds at eight workers.

| Root | Before | After | Instructions G | Peak RSS MB |
| --- | ---: | ---: | ---: | ---: |
| Init | .610 / .675 | .619 / .658 | 33.73 → 33.81 | 402 → 402 |
| Std | 1.032 / 1.087 | 1.055 / 1.105 | 59.87 → 59.91 | 531 → 540 |
| Lean | 1.406 / 1.498 | 1.413 / 1.516 | 75.77 → 75.86 | 725 → 726 |

A reversed 11-pair repeat on the larger two modules gave 1.021 / 1.035
→ 1.041 / 1.062 on Std and 1.407 / 1.462 → 1.440 / 1.490 on Lean.
After adding metadata support, seven further pairs against 79985fc
gave .984 / .989 → .956 / .977 on Std and 1.334 / 1.370 → 1.323 /
1.335 on Lean. Median RSS was 542 → 541 and 721 → 730 MB. The direction
of the small timing differences varies with the run and build.
There is no clear overall speedup. With `LEANOX_KERNEL=subst` on
Arena's Init.Prelude export, the path that uses Term.rewrite, 13 pairs
at eight workers gave .0779 / .0822 → .0753 / .0821 s and 2.360 →
2.357 G median instructions.

### Second Rust sync

slean fe9fbfbba includes f96b766dd and dd9b67df7. Its query bridge
preserves the original metadata objects behind markers. The LeanOx
query oracle now exercises annotations on local types, nested binders
and beta reduction. The new slean binary also accepted all three
module closures. The timing table above remains pinned to 1066636f3.
Gruszka remained at 3e395ad.

slean 345e101a4 counts big-number digits against the heavy declaration
budget. c1de0a461 returns free C heap pages after a heavy session.
LeanOx uses Zarith, garbage-collected values and separate off-heap
arrays. Measure live digits and peak memory on a large arithmetic
workload before adopting any per-session budget changes. A C allocator
trim would also be platform-specific.

slean f6ed97254 uses a saved digest to revalidate copied archives
whose inode or change time differs. In LeanOx the store's own location
is already independent of its validation. The file stamps belong to
the executable and the original module parts. Copying only a store
does not change those stamps. Moving the toolchain would change
resolution paths as well. Retain the current checks unless profiling
copied toolchains gives a reason to change them.

slean e2d5732d2 records initializers that must run again because their
results contain external objects. This matters for any future LeanOx
import image. A mutex and its aliases must all refer to the new mutex
after a restore. The existing front-end initializer and promise tests
should run on both a fresh import and a restored one in that experiment.

### Direct loads after the second sync

Final build including the timer fix, slean fe9fbfbba, same M1 Max,
seven alternating pairs after a warm-up. Elapsed time from launch
through exit, eight workers, `LEANOX_CACHE=off` and `--cold-proofs`.
All processes succeeded. The test suites finished before this series.

| Root | LeanOx minimum / median s | slean minimum / median s | LeanOx / slean declarations |
| --- | ---: | ---: | ---: |
| Init | .8758 / .8956 | 1.2983 / 1.3216 | 66,150 / 64,714 |
| Std | 1.4744 / 1.5174 | 2.1382 / 2.1864 | 111,901 / 109,203 |
| Lean | 2.2426 / 2.3055 | 3.1433 / 3.2135 | 212,552 / 204,450 |

These are whole commands on the same installed module roots. Different
reported declaration counts and loader costs limit what we can infer
about the relative speed of the kernels in isolation.

## Rust review through slean a134b94ae, 2026-12-15

Gruszka stayed at 3e395ad. The slean pull included 16 commits since
fe9fbfbba. Rebuilt `slean-kcheck` in release mode. Three findings
affected the work here.

### Solver ownership

slean-cadical 4bdc95963 binds the incremental solver directly.
70f3d17c2 compensates for options missing from a quiet build. LeanOx
uses the archive shipped with the pinned toolchain, so option handling
comes from the same solver as Lean. c14a95130 adds a Lean 4.37
terminator. Our 4.36 front end runs the solver in one task and asks
it to terminate from another. The worker polls a native flag. No
guest call or OCaml allocation occurs inside that callback. See
`lib/cadical` and `test/data/ir/Probe/Cadical.lean`.

### Bounds on rolling back evaluation

slean 23f9e3f0f can undo the temporary values created in a closed
weak-head reduction, including writes to older memo tables. This is
opt-in. Its measurements show a benefit for large ground arithmetic
certificates and a heavy recomputation cost when ordinary checks
cross the threshold. An undo log would also need an argument about
every surviving reference to an id we were about to reuse.

To measure the opportunity here, an instrumented copy of Kernel.run_store
recorded the session value count after each successful evaluator call
in the declaration's own result slot. Values grow monotonically within
a session. Nbe.start resets a crowded worker between declarations above
65,536 values. Three eight-worker direct checks of Lean 4.36 completed
all 212,552 declarations. Exactly two slots in each run reached 131,072
values, one reached 262,144 and none reached 524,288. All three peaks
were 309,562 in `String.fromUTF8Lossy_surrogate_append._proof_1_10`.
The 2^20 and 2^22 thresholds slean measured for certificates would
never fire here. Revisit on a workload that actually holds millions
of values during one declaration. The instrumentation stayed out of
the release build.

### Read-only cache misses

slean 36773e605 tests whether the fill lock can be created before
decoding a missing cache entry. LeanOx has no such lock. It can open
the actual temporary output before it decides whether the reader needs
independent proof blocks. A valid store takes the usual read path even
in a read-only directory. Failure after decoding still leaves a usable
store. An exception during decoding cleans up the temporary file and
propagates unchanged.

M1 Max, eight workers and eight loaders. The interleaved harness from
`tools/ab.sh` used an empty mode-0555 directory for both builds and
required a cache warning on every check. A warm-up preceded each
series. The initial bound compared fcbd0c5 against the same binary
with caching disabled. Median instructions on Init fell from 46.48 G
to 44.95 G in five pairs. The first implementation gave the following
minimum / median total seconds against fcbd0c5. The last columns show
median retired instructions in billions and peak RSS in MB.

| Root | Pairs | Before | After | Instructions | Peak RSS |
| --- | ---: | --- | --- | --- | --- |
| Init | 9 | .9164 / .9870 | .9158 / 1.0491 | 46.55 → 45.12 | 625 → 591 |
| Init, order reversed | 11 | .8814 / .9122 | .8618 / .8969 | 46.40 → 44.96 | 629 → 589 |
| Lean | 9 | 2.3538 / 2.5818 | 2.2419 / 2.5128 | 108.51 → 105.56 | 1287 → 1210 |

Elapsed time on Init was noisy in both directions. The reduced work
and smaller working set were consistent. The change also closes each
descriptor just once if publishing the completed file fails.

After restoring the two-store interface used by `tools/cache_compare`,
seven more pairs on Lean with the final build gave 2.3838 / 2.4762 s
before and 2.3198 / 2.4498 s after. Median instructions fell from
108.75 G to 105.96 G and peak RSS from 1289 MB to 1211 MB. Median
kernel time alone went from 1.4565 to 1.5312 s. More decoding happens
during checking when proof expressions stay in the source file. The
repeatable benefit is lower memory and total work on misses. This
comparison says nothing about speed on a writable cache hit.

### Direct loading against the rebuilt Rust checker

Seven alternating pairs after a warm-up on the same M1 Max, eight
workers, installed Lean 4.36.0 `Lean` root. Timed process launch to
exit, including imports. LeanOx used `LEANOX_CACHE=off` and
`LEANOX_LOAD_JOBS=8`. The release build of slean-kcheck a134b94ae
used `check --olean --roots=Lean "$L" --cold-proofs -j 8` with
`L=$(lean --print-libdir)`. All checks succeeded.

| Checker | Minimum / median seconds | Maximum seconds | Declarations reported |
| --- | ---: | ---: | ---: |
| LeanOx | 2.4223 / 2.4974 | 3.8060 | 212,552 |
| slean | 3.2919 / 3.5860 | 4.4486 | 204,450 |

These measurements include visible machine load variation. They compare
whole commands with different declaration totals. The Gruszka packed
export numbers above have a different input format and timing boundary.

## Fixed-width arithmetic in the IR runtime, 2026-12-15

slean a134b94ae uses machine words in `lean-obj/src/lean_h.rs`. Lean's
header defines shifts modulo the width, truncating division and casts
directly to float or double. The LeanOx interpreter rebuilt a Zarith mask
on every operation. Ir_word now chooses a native mask and the operand
interpretation once per operation. Hashing, projections and expression
metadata all use the same Ir_value conversions at the boundary.

The old conversion of a UInt64 to double kept only 30 significant bits
plus a sticky bit. For 2^63 + 2^30 + 7 the interpreter returned bits
4890909195328552960. Lean returned 4890909195324882944. Probe.Words
tests the repair, signed division overflow, oversized shift counts,
wide integer truncation and Float32 midpoints on either side of a tie.

M1 Max, release builds, b023f14 and the word change, eight domains,
five alternating pairs after warm-up. The two loops are in
`test/data/ir/Probe/WordBench.lean`. The runner linked their stand-alone
module, Front and the installed library. Each batch ran one call per
domain via `--calls`, using the listed n through n + 7. Times are minimum
/ median seconds for evaluation alone. Instructions and peak RSS are
process medians, including linking. Each pair produced identical output.

| Function | n | Before | Native words | Instructions G | Peak MB |
| --- | ---: | --- | --- | --- | --- |
| scramble | 400000 | .458 / .470 | .335 / .341 | 58.46 → 45.97 | 750 → 751 |
| mapBench | 40000 | .458 / .515 | .374 / .388 | 41.87 → 34.65 | 884 → 883 |

The first loop combines 32- and 64-bit shifts, multiplications and xor.
The second constructs Lean names, inserts them into a Std.HashMap and
looks them up. The second includes allocation and persistent arrays.
Neither time is a prediction of whole-file elaboration speed.

## Direct calls to runtime primitives, 2026-12-15

slean d24e2f070 replaced 17 calls through its registry with direct
calls to Rust functions. The analogous cost in LeanOx was two lists
and an option per primitive call. A resolved IR instruction now reads
one to three operands out of the frame. slean 9a09861b6 also records
an incorrect solver result after inlining signed arithmetic. Our direct
and indirect paths call one implementation. Probe.Primitive exercises
both at the 32-bit and immediate-integer boundaries and beyond 2^64.

Against the native word change alone (08f52d7), five pairs on eight
domains gave .338 / .392 → .266 / .327 s on scramble and .339 / .363
→ .294 / .318 s on mapBench. Median retired instructions fell from
46.06 to 38.00 G and 34.29 to 29.63 G respectively.

The table compares **both changes together** with b023f14 on the M1
Max. Release builds, alternating pairs after one warm-up, matching
output. Minimum / median evaluation seconds exclude linking and
initializers. Process instructions and peak RSS include them.

| Work | Domains | Pairs | Before | After | Median G instructions | Median MB |
| --- | ---: | ---: | --- | --- | --- | --- |
| scramble | 1 | 5 | .428 / .434 | .254 / .258 | 16.50 → 13.85 | 684 → 684 |
| mapBench | 1 | 5 | .295 / .298 | .192 / .200 | 14.33 → 12.71 | 697 → 696 |
| scramble | 8 | 7 | .465 / .519 | .257 / .275 | 59.26 → 37.68 | 751 → 750 |
| mapBench | 8 | 7 | .409 / .473 | .315 / .371 | 41.86 → 29.96 | 882 → 878 |
| Std.Data.HashMap.Basic | 8 | 3 | 6.221 / 6.404 | 5.257 / 5.382 | 117.01 → 95.02 | 1205 → 1191 |

The one-domain runner read `Gc.quick_stat` after `Ir_main.main`.
Median minor words including startup fell from 226.74 M to 141.39 M
and 182.36 M to 131.44 M. On the last row one `Front.compile` call
elaborated the installed 4.36.0 source and wrote its module against
prebuilt dependencies. Process elapsed time including link and startup
was 7.36 / 7.65 → 6.41 / 6.43 s. These are interpreter measurements.
The proof checker runs without IR. Five warm Init pairs at eight workers
gave .582 / .659 → .567 / .672 s, within normal variation.

### Recheck with signed integers in Lean's representation

Taking the address of `-1 : Int` and reducing it modulo two raised
`Z.Overflow`. The new Integer boundary preserves both the unsigned
scalar word and the distinction between a scalar and a heap integer.
The first attempt called Zarith for conversions on small operands.
That raised median instructions from 22.71 to 24.91 G in five pairs
on a signed loop. Native sign extension restored the instruction count.

The loop starts at −20. For i from zero through n − 1 it adds i − 4
if the accumulator is negative, otherwise subtracts i − 4. One call
per domain, n = 500000 through 500007. Seven alternating rounds with
three binaries gave these minimum / median evaluation seconds and
median process instructions. Small times varied widely on this host.

| Build | Seconds | G instructions |
| --- | --- | ---: |
| b023f14 | .158 / .178 | 27.96 |
| 7155dbf | .119 / .174 | 23.26 |
| Signed representation | .114 / .120 | 22.87 |

Final release comparisons against b023f14, eight domains. Five pairs
per IR test, nine on warm Init. The first two rows time evaluation.
The third includes startup, the last measures the checker total.

| Work | Before min / median s | After min / median s | Median G instructions | Median MB |
| --- | --- | --- | --- | --- |
| scramble | .479 / .514 | .273 / .329 | 59.42 → 37.90 | 750 → 752 |
| mapBench | .420 / .433 | .317 / .330 | 41.19 → 29.79 | 883 → 876 |
| Std.Data.HashMap.Basic | 7.56 / 7.88 | 6.54 / 6.85 | 116.60 → 95.25 | 1197 → 1190 |
| Warm Init check | .595 / .627 | .582 / .626 | 33.82 → 33.77 | 396 → 399 |

The HashMap evaluation alone took 6.310 / 6.523 → 5.369 / 5.585 s.
The kernel timings are effectively unchanged.

## Profiling the slowest declarations, 2026-12-15

Reviewed the next 19 slean commits through b7da773b9. Gruszka stayed
at 3e395ad. slean 8765ae7c5 moved more tactic calls to direct dispatch.
047f3b0da avoids recording initializer state on unsaved cache misses.
LeanOx already checks whether it can create the store before preparing
proof blocks. 97200eec9 avoids duplicate visits in slean's transition
to shared reference counts. OxCaml's collector owns that transition.

slean 28c4a3c6d counts the kinds of values left by heavy declarations.
LeanOx can scan its flat session after a replay, with no change to the
checker. Use a timing run to select declarations, then request a fresh
session for each. For example, after building the tool in release mode,

```sh
root="$(lean --print-libdir)/Lean.olean"
LEANOX_SLOWEST=16 _build/default/bin/main.exe check -j 8 "$root"
_build/default/tools/nbe_profile.exe -j 8 "$root" \
  Std.Tactic.BVDecide.BVExpr.bitblast.goCache_Inv_of_Inv._mutual \
  Std.Tactic.BVDecide.BVExpr.bitblast.blastUdiv.denote_blastDivSubtractShift_q
```

In an eight-domain replay of six declarations from Lean 4.36.0, the
first had about 242,000 distinct values, including 63,000 lambdas,
29,000 function types and 24,000 PSigma applications. The second had
3,397 values and used 4,067 steps. Both appeared near the top by time
on a busy host. The second needs a separate look at decoding, scheduling
and time outside the counted steps before drawing conclusions about
kernel costs. Cache collisions can change counts slightly between
replays. Workers use smaller tables above two domains.

## Checking environment extensions, 2026-12-15

slean fd5508989 identified different visibility rules for standalone
partial definitions and mutual blocks. The LeanOx bridge had skipped
body checks for both. The fix shares the checker's signature and value
checks, with presentation data reconstructed on a mismatch. Evaluating
the changed code on invalid or formerly unchecked bodies measures extra
checking work. Use valid safe declarations to isolate overhead.

Interleaved release runs against 1c1f749 on the M1 Max. Each worker added
fresh definitions of the form `def dᵢ : Type := Prop` to its own empty
environment. One call added 65,000 definitions, eight calls added
12,000 through 12,007 each. Times are minimum / median seconds over
seven pairs (five for HashMap). The batch times exclude linking. The
last two columns are process medians including linking.

| Workload | Before | Checked | Instructions, B | Peak RSS, MB |
| --- | ---: | ---: | ---: | ---: |
| Definitions, 1 domain | .639 / .653 | .625 / .632 | 17.73 → 17.85 | 741 → 741 |
| Definitions, 8 domains | .211 / .220 | .214 / .222 | 21.11 → 21.08 | 819 → 819 |
| Std.Data.HashMap.Basic, 8 domains | 6.42 / 6.51 | 6.09 / 6.34 | 94.91 → 95.04 | 1191 → 1190 |
| Warm Init check, 8 domains | .574 / .615 | .565 / .630 | 33.74 → 33.79 | 402 → 396 |

These differences are within normal variation. The warm check uses a
separate evaluation kernel. It serves as a control.

## Parallel checks of dependent declarations, 2026-12-15

slean's audit of reuse across environments motivates a second question.
Which decoded values actually need to cross domains? The Lean objects
can be shared. Decoded terms stay in the checker and can live beside
its name and constant tables on the same domain. This removes both
cache mutexes and the fixed stride in the arena's term ids. Only the
first load of the shared immutable primitive reference takes a lock.

Interleaved release runs against eaef0b7 on the M1 Max. Same jobs and
counts as above. In the chain each body after the first names its
predecessor. The [probe](test/data/ir/Probe/KernelBench.lean) can run
as independent calls with `ir_run -j 8 --calls` and one line per
worker from `kernelChain 12000` to `kernelChain 12007`. Compare the
reported run times, excluding linking. HashMap includes linking.

| Workload | Shared, min / median s | Local, min / median s | Instructions, B | Peak RSS, MB |
| --- | ---: | ---: | ---: | ---: |
| Chain, 1 domain | 1.011 / 1.027 | .969 / .985 | 21.35 → 21.10 | 772 → 772 |
| Chains, 8 domains | .415 / .455 | .265 / .273 | 26.85 → 25.49 | 868 → 871 |
| Independent definitions, 8 domains | .211 / .227 | .194 / .196 | 21.16 → 20.94 | 821 → 824 |
| Std.Data.HashMap.Basic, 8 domains | 6.17 / 6.34 | 6.24 / 6.56 | 94.91 → 95.01 | 1191 → 1190 |

The eight chains finish 40% sooner, including a 5% drop in retired
instructions. Their end-to-end median changes from 1.00 to .83 s.
The five-pair frontend median went up 3.5%, within normal variation.
These chains have distinct constants per environment. A module whose
workers read the same large imports can duplicate their decoding.

## Rust review through slean 5143adf36, 2026-12-15

Five commits since b7da773b9. The useful transfer was 3a4fbcec8.
The error returned by a kernel check includes its terms, environment
and local context. LeanOx reuses its substitution checker with a syntax
table on rejection. The diagnostics alone open the binders on the
failing path as Lean local declarations. This preserves shadowed names,
let values and the visibility of recursive definitions. A failed check
stays failed even if the diagnostic cannot reconstruct the exception.

The other four changes address slean's module summary and version
caches (53bd8214f), Lake shared library traces (8487a788a), initializer
names on image hits (a29e486a7) and pre-4.36 binder compatibility
(5143adf36). LeanOx has no corresponding caches or image loader and
targets 4.36.0. Gruszka remained at 3e395ad. The earlier measurements
of session size and application prefixes still apply.

Rebuilt both Rust checkers. Eight workers on the M1 Max. Times cover
launch through exit after one warm-up, with OS file caches warm.
The LeanOx release build includes 037b2c8 and the new kernel checks.
This series precedes the separate change to kernel metadata decoding.

| Input | Checker | Minimum / median s | Median peak MB | Median instructions, B |
| --- | --- | ---: | ---: | ---: |
| Installed Lean | LeanOx | 2.226 / 2.275 | 1213 | 105.66 |
| Installed Lean | slean | 3.094 / 3.179 | 1929 | 96.78 |
| Init NDJSON | LeanOx | 6.509 / 6.635 | 1833 | 127.11 |
| Init NDJSON | slean | .702 / .739 | 727 | 21.71 |
| Init Susz | Gruszka | .482 / .538 | 327 | 22.35 |

Seven alternating pairs on the installed Lean root used the direct
commands above, with eight loading jobs and deferred proofs. The
tools reported 212,552 and 204,450 declarations respectively. Six
rotating rounds used Arena b26c629's `_build/tests/init.ndjson` and
its Susz 0.7.1 packing. Both files have the same kernel digest over
58,547 declarations. Packing was outside the timer. LeanOx used the
default export reader and spent 2.199 s median in the kernel alone.
The large cost before checking makes the export reader worth isolating.

### Dependent binders

`kernelBinders` in [KernelBench](test/data/ir/Probe/KernelBench.lean)
checks a chain of identity functions. Each new function calls its
predecessor under two dependent binders. The reference for this table
is 1c1f749, before the stricter declaration checks and the change to
domain-local caches. Same call counts and timing boundaries as the
chain above. Seven alternating pairs, five for the frontend.

| Workload | Before, min / median s | After, min / median s | Instructions, B | Peak RSS, MB |
| --- | ---: | ---: | ---: | ---: |
| Binders, 1 domain | 1.599 / 1.613 | 1.631 / 1.639 | 27.80 → 27.89 | 812 → 809 |
| Binders, 8 domains | .501 / .533 | .407 / .422 | 36.61 → 35.36 | 943 → 941 |
| Std.Data.HashMap.Basic, 8 domains | 6.17 / 6.18 | 6.29 / 6.56 | 94.66 → 94.69 | 1191 → 1194 |

The parallel binder batch finished 21% sooner. Including linking,
its median fell from 1.10 to 1.01 s. One domain took 1.6% longer.
Before dropping unnecessary elaborator metadata on constant lookups,
eleven pairs gave 1.589 / 1.614 → 1.631 / 1.652 s at one domain.
The frontend results changed direction between runs. Seven pairs
before the metadata change gave 6.21 / 6.65 → 6.21 / 6.46 s.
Against the domain-local build alone, another seven pairs on one
domain gave 1.619 / 1.645 → 1.583 / 1.619 s on the binder test.
Median instructions fell from 27.86 to 27.31 B and peak RSS from
812 to 809 MB.
Seven more pairs against 1c1f749 with the new export reader linked
gave 6.24 / 6.58 → 6.25 / 6.51 s on the frontend. Instructions were
94.87 → 95.05 B. There is no clear frontend speedup.

## Overlap decoding and resolution of exports, 2026-12-15

In slean 5143adf36, `slean-ndjson/src/read.rs` parses later chunks
while assembling earlier ones. LeanOx can overlap the same two steps
without assuming dense expression ids. The coordinator owns every
lookup and insertion. Workers read a fixed batch of lines and return
immutable blocks of decoded records. A block occupies one scheduler
slot. The coordinator resolves the preceding batch before helping the
workers. A single worker runs inline. Reusing the line buffer also
removes two lists per batch.

Compared release builds of `Reader.file` on the Arena Init export in
one process per run. Each constructed 59,979 LeanOx declarations.
The two readers used the same term representation. Times are minimum
and median seconds on the M1 Max, excluding proof checking. The last
two columns are process medians.

| Domains | Pairs | Before | Overlapped | Instructions, B | Peak RSS, MB |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 5 | 6.832 / 6.889 | 6.674 / 6.691 | 73.87 → 71.36 | 903 → 899 |
| 8 | 7 | 4.314 / 4.385 | 3.334 / 3.368 | 78.22 → 63.79 | 1042 → 889 |

At one domain, allocated bytes fell from 4,350 to 3,986 MB. With
multiple domains the coordinator's allocation counter omits worker
allocations. Use process peak memory for that comparison.

Five alternating pairs of complete `check -j 8` commands against
aab0f90 on the same export. Both accepted 59,979 declarations with
zero errors, including constructors and recursors. Total time is
the wall time from `/usr/bin/time -l`. The component timers run
inside LeanOx.

| Build | Load, min / median s | Kernel, min / median s | Total, min / median s | Median instructions, B | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Before | 4.372 / 4.420 | 2.136 / 2.153 | 6.59 / 6.62 | 127.24 | 1833 |
| Overlapped | 3.273 / 3.367 | 2.069 / 2.168 | 5.48 / 5.55 | 113.32 | 1787 |

The end-to-end median fell 16%. Most of the remaining gap with
slean is still in the loader. To compare two binaries using LeanOx's
internal timers, including the load time, run

```sh
tools/ab.sh _ref/arena/_build/tests/init.ndjson 5 "$before" "$after" 8
```

## Rust review through slean f639ef078, 2026-12-15

Twelve more commits since 5143adf36. Gruszka remained at 3e395ad.
The timings in the preceding tables retain their original revisions.

- 61440f731 and 0fd564164 extend the query cases to missing locals
  and metadata from loaded constants. The existing syntax table gives
  back the metadata from `Nat.add` in both a successful query and an
  application error. The new slean cases passed without a query change.
- 61440f731 also handles a pending cancellation. A direct comparison
  with Lean 4.36.0 established the error order. A duplicate name or an
  open signature wins over interruption. A missing constant in a closed
  type loses to interruption. The block checks in 44dc9e115 prompted
  a further test of quotient initialization in an empty environment.
- a910b4625 avoids repeated hashing and discarded copies in
  `ShareCommon.shareCommon'`. The LeanOx runtime currently returns
  the original immutable object. There is no corresponding hash or
  copy to remove. Measure how much duplicate structure survives before
  adding an interning pass.
- 7a1c43204 skips two expression walks in the unused section variable
  linter. That code runs from Lean's own IR here. A native override
  would duplicate the linter. The other changes concern compatibility,
  image restoration, Lake, profiling and release builds.

Rebuilt slean-kcheck at f639ef078. It accepted the same 204,450
declarations in the installed Lean closure and 58,547 in the Init
export. The updated query fixture and the new section variable linter
fixture both produced the same output on LeanOx and Lean 4.36.0.

The pending-token check runs after the initial structural checks.
On `kernelBinders` without a token, seven pairs against 77b7e6f
at eight domains gave .400 / .408 → .406 / .410 s, 35.26 → 35.12 B
instructions and 942 → 942 MB. Five pairs at one domain gave
1.630 / 1.635 → 1.645 / 1.657 s, 27.31 → 27.32 B instructions
and 809 → 809 MB. The time changes are small and in the slower
direction. These comparisons do not establish zero overhead.

## Freeze exports directly into the store, 2026-12-15

slean f639ef078's `slean-ndjson/src/read.rs` writes common expression
records into their final slots. LeanOx also checks environments built
by the elaborator. They can have holes, scratch ids and unreachable
terms. Keep the children-first walk and use its packed term count as
the write position. A zero-filled reservation replaces hashing for
positive arena ids. Other ids retain the same lookup semantics.
No worker starts until the store is frozen.

`tools/bench_export.exe JOBS EXPORT [SNAPSHOT]` separates reading
from packing. The optional snapshot records the used words, side
tables, declarations and proof references. Snapshots from before and
after matched byte for byte on the Arena exports. Heap allocations
during packing exclude the reserved arrays, which count toward process
RSS as their pages are written.

| Export | Declarations | Packed terms | Heap MB before | Heap MB after |
| --- | ---: | ---: | ---: | ---: |
| Init | 59,979 | 6,137,092 | 460.8 | 30.5 |
| Std | 103,885 | 9,928,514 | 807.2 | 58.5 |

Complete checks against 4df2dbe on the M1 Max, release builds,
`LEANOX_CACHE=off`, warm-up followed by alternating pairs with
`tools/ab.sh`. Times are minimum / median seconds from LeanOx. The
kernel timer includes packing for NDJSON. The installed Lean check
exercises the shared visibility calculation on the other input path.

| Input | Domains | Pairs | Total before | Total after | Median instructions, B | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Init NDJSON | 1 | 3 | 12.174 / 12.285 | 11.096 / 11.243 | 117.29 → 107.70 | 1512 → 1182 |
| Init NDJSON | 8 | 5 | 5.462 / 5.569 | 4.395 / 4.448 | 113.63 → 103.63 | 1781 → 1440 |
| Lean .olean | 8 | 7 | 2.227 / 2.387 | 2.193 / 2.374 | 105.82 → 105.51 | 1213 → 1213 |

The first abstraction added a partial application in the inner loop.
Passing all operands together lets OxCaml inline the rule into each
loader. The compiled .olean function has the same instruction count
as before. The seven pairs show no clear change in its end-to-end
time. For the Init export at eight domains the median kernel phase
fell from 2.170 to 1.084 s, leaving 3.362 s in the reader.

## Decode binders and page the export tables, 2026-12-15

slean's `slean-ndjson/src/fast.rs` reads the fields of a binder once
for lambda and forall. The Arena Init export has 5,228,615 applications,
531,743 lambdas and 302,481 foralls. Together they account for over
90% of the input. LeanOx now decodes these into typed records. The
coordinator still resolves each reference, including discarded names.
Both decoding paths call the same function to create a binder and
record its implicit arguments.

Resizing the arrays for consecutive ids still copied millions of
references. A table now grows by a page of 4,096 entries, initialized
by the first element it contains. Only the directory of pages moves.
This trades a small fixed first-page cost per populated table for
less copying on large exports. Out-of-order ids stay in the sparse
table. The installed .olean path uses neither of these changes.

Three rounds of Reader.file on the M1 Max, rotating the order of
the three release builds. Time is minimum / median in seconds.
Instructions and peak RSS are medians. Allocation is from the
coordinator only and is comparable across builds at one domain.

| Domains | Reader | Time | Instructions, B | Peak MB | Heap MB |
| ---: | --- | ---: | ---: | ---: | ---: |
| 1 | 90617fb | 6.722 / 6.736 | 71.37 | 900 | 3986 |
| 1 | Binder decoder | 4.860 / 4.864 | 53.01 | 871 | 3574 |
| 1 | Plus pages | 4.854 / 4.863 | 51.73 | 792 | 3431 |
| 8 | 90617fb | 3.389 / 3.440 | 63.87 | 898 | |
| 8 | Binder decoder | 3.026 / 3.094 | 51.05 | 882 | |
| 8 | Plus pages | 2.951 / 2.952 | 49.21 | 815 | |

Complete Init checks with both reader changes and direct packing
against 4df2dbe. The inputs, warm-up and paired protocol are the
same as above. Each check accepted 59,979 declarations. The Init
and Std snapshots still matched byte for byte.

| Domains | Pairs | Total before | Total after | Median instructions, B | Median peak MB |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 3 | 12.101 / 12.329 | 9.076 / 9.119 | 117.29 → 87.22 | 1512 → 1118 |
| 8 | 5 | 5.487 / 5.582 | 3.994 / 4.053 | 113.57 → 88.70 | 1801 → 1391 |

## Rust review through slean 77ec0492d, 2026-12-15

Reviewed 24 commits after f639ef078. Gruszka remained at 3e395ad.
Rebuilt slean-kcheck in release mode. It accepted 58,547 declarations
in the Arena Init export (digest ea07620ec9855f13) and 204,450 in the
installed Lean closure with cold proofs.

- 77ec0492d meters the fallback checker used to report kernel errors.
  LeanOx had discarded the heartbeat argument at both checked entry
  points. The same fixture reproduced a type mismatch for fib 10000
  where Lean stopped at its limit. Both already reported a type
  mismatch for fib 10.
- 15c3b358b distinguishes a constant named Name.anonymous from an
  internal placeholder. The upstream recovery fixture also caught
  a LeanOx error resolving that constant. The name of a single empty
  component is different again.
- e3aaac436 omits erased arguments when constants call externs.
  Ir_eval already filters Erased and Void on direct and dynamic calls.
  4f61f3153 measures Meta reduction under a second checker. LeanOx
  executes Lean's compiled Meta code and has no matching second
  implementation. The other changes mainly affect import images,
  Lake, crate organization, releases and compatibility with versions
  other than our pinned Lean 4.36.

### Declaration budgets

Lean supplies 500,000 units for the upstream test's maxHeartbeats 500.
An instrumented LeanOx run found 220,065 checker steps and 630,220
fresh scratch terms for the large declaration, 285 steps and 864
terms for the small one. Raw steps alone miss the timeout. The bridge
charges the larger count for each checker. This uses the existing
fuel and arena counters. No allocation hook or timer runs in the
reduction loop. The resulting thresholds can differ from Lean's.
In particular, freshly allocated terms count when a checker exits.
The step budget still applies throughout the check.

A one-heartbeat axiom check succeeded once and timed out on the next
call in the same task in Lean. Each new top-level #eval started fresh.
LeanOx now records the counter across calls and restores it with a
task's continuation. A regression test holds more jobs than workers
at a barrier, then checks each resumed job's counter.

The first timing against 4df2dbe showed a slower unlimited control
at eight domains (.402 to .419 s median). Repeated against 6f02c5d
with the plain and inlined versions in rotation. Each run checks
96,028 definitions in eight independent kernelBinders calls. The
metered control uses an explicit allowance of one billion. Times
are minimum / median run seconds after linking. The last two
columns compare the original and retained inlined builds.

| Domains | Limit | Rounds | Before | Plain | Inlined | Median instructions, B | Median peak MB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | Unlimited | 9 | .400 / .410 | .393 / .411 | .400 / .409 | 35.61 → 35.20 | 943 → 945 |
| 8 | One billion | 6 | .399 / .421 | .402 / .427 | .394 / .410 | 35.50 → 35.26 | 945 → 942 |
| 1 | Unlimited | 6 | 2.132 / 2.143 | 2.127 / 2.149 | 2.115 / 2.132 | 34.32 → 34.70 | 852 → 852 |

The unlimited control is effectively level in elapsed time. The
one-domain median instruction count increased about 1.1%. Inlining
both higher-order functions added 17 KB to the release executable.

### Wide integers and anonymous constants

The slean writer in `slean-olean/src/writer.rs` reserves the full
GMP object and writes its byte count as a u16. The previous LeanOx
reader treated that count as a bound on the limbs. Its writer stopped
at 65,535 bytes. A stock Lean module with seven integer sizes through
2,097,153 bits reproduced the read error. The slean big_numeral
fixture reproduced the write error. The new reader checks both full
counts, the data pointer and the low 16 bits of the allocated size.
It accepted all 212,561 declarations in the generated module's
closure. Increasing the two counts past the end of a region while
preserving the short size still produces an error.

The anonymous_name fixture previously reported an extra unknown
constant after the parser error. The two runtimes now agree about
both declaring and using this constant, even in an environment with
a separate empty string component and a component containing a NUL.
The test compares the complete output on ten accepted files and six
expected diagnostics at 77ec0492d. It excludes slean's unsafe cast of
a negative Int to Nat. That fixture relies on behavior outside the
kernel's representation of natural numbers.

The following control uses the installed modules with the cache
disabled. The baseline includes task budgets before final inlining.
The second build includes both inlining and the two compatibility
fixes. Total seconds are LeanOx's minimum / median in alternating
pairs, with a warm-up for each executable.

| Library | Domains | Pairs | Before | After | Median instructions, B | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Init | 1 | 3 | 4.974 / 5.058 | 4.889 / 4.893 | 42.09 → 42.09 | 308 → 308 |
| Lean | 8 | 7 | 2.206 / 2.301 | 2.208 / 2.346 | 105.28 → 105.61 | 1216 → 1214 |
| Lean, reversed run order | 8 | 11 | 2.186 / 2.253 | 2.187 / 2.242 | 105.67 → 105.38 | 1207 → 1212 |

The first series showed a 1.9% increase in median Lean time. Reversing
which build ran first and extending the series reversed the small
difference in both elapsed time and instructions. Neither series
establishes a speed change for installed modules.

### Eight-worker comparison after the compatibility fixes

M1 Max, release builds, Lean 4.36.0. One warm-up per command.
The timer here is wall time from launch to exit with `/usr/bin/time -l`.
The installed root used seven alternating pairs with deferred
proofs, eight loading jobs for LeanOx and its store cache off.
LeanOx counted 212,552 declarations and slean 204,450. The different
counts limit what the installed comparison establishes.

| Input | Checker | Minimum / median s | Median peak MB | Median instructions, B |
| --- | --- | ---: | ---: | ---: |
| Installed Lean | LeanOx | 2.270 / 2.410 | 1200 | 105.59 |
| Installed Lean | slean 77ec0492d | 3.140 / 3.380 | 1944 | 96.94 |
| Init NDJSON | LeanOx | 4.000 / 4.010 | 1380 | 88.68 |
| Init NDJSON | slean 77ec0492d | .710 / .710 | 731 | 21.67 |
| Init Susz | Gruszka 3e395ad | .480 / .500 | 327 | 22.31 |

Six rounds rotated the order of the three export checkers. The same
Arena b26c629 Init input and its Susz 0.7.1 packing shared kernel
digest 22a9511d01032ff70e5ccb247e3ed22a3e2689bee058a8482b3c6fab13f22787
over 58,547 source declarations. LeanOx reports 59,979 including
constructors and recursors. Conversion to Susz was outside the timer.
The export gap remains substantial, especially in the reader.

## Let workers find the export lines, 2026-12-15

The parallel chunk reader in slean 77ec0492d assigns byte ranges to
workers. In LeanOx a coordinator still called input_line 6,495,296
times on the Arena Init export. An input-only probe counted 528 MB
of allocations just to read and discard those lines. Reading 1 MiB
at a time and counting newlines took under half as long in three
trials on a busy machine. The probe measures an opportunity in input
handling and does not model parsing or resolution.

Tried two rounds of three readers, rotating the order within each
round. Six runs per variant on eight domains, three on one. Every
reader produced 59,979 declarations. The copied-block version ran in
both rounds as a control. Times are minimum / median read seconds.
Peak MB is the eight-domain median RSS. Heap MB counts allocated
bytes at one domain, where the counter sees all allocation.

| Reader | Eight domains | Peak MB | One domain | Heap MB |
| --- | ---: | ---: | ---: | ---: |
| Coordinator reads lines | 2.895 / 2.950 | 799 | 4.856 / 4.881 | 3431 |
| Copy each block | 2.209 / 2.311 | 878 | 4.369 / 4.373 | 3782 |
| Decode by offsets in each copy | 2.325 / 2.382 | 875 | 4.511 / 4.527 | 3699 |
| Copy each block, repeated | 2.298 / 2.311 | 878 | 4.400 / 4.410 | 3782 |
| Reuse buffers, lists of records | 1.998 / 2.029 | 764 | 4.421 / 4.424 | 3436 |
| Reuse buffers, arrays of records | 1.872 / 1.928 | 789 | 4.358 / 4.373 | 3408 |

Kept the last version. The coordinator reads each 16 KiB block
through the end of its last record. Workers find the lines and
decode them into private arrays. Reuse waits for the entire batch
to finish, including on a consumer error. The parser itself stays
unchanged. The packed Init and Std snapshots matched byte for byte.

Complete checks against 2794220 with tools/ab.sh, release builds
and alternating pairs. Times are the internal minimum / median totals.
Packing remains in the kernel phase.

| Export | Domains | Pairs | Before | After | Median load s | Median instructions, B | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Init | 1 | 3 | 8.990 / 9.034 | 8.585 / 8.702 | 4.812 → 4.458 | 87.20 → 84.29 | 1119 → 1069 |
| Init | 8 | 7 | 3.982 / 4.080 | 2.873 / 3.010 | 2.988 → 1.868 | 88.96 → 88.12 | 1373 → 1361 |
| Std | 8 | 4 | 6.807 / 6.965 | 5.275 / 5.322 | 4.870 → 3.230 | 161.87 → 162.53 | 2207 → 2174 |

Std used about 0.4% more instructions. The gain comes from moving
the scan off the coordinator. One domain also benefits from fewer
channel operations. The 16 KiB target bounds the normal read size.
A long record stays intact, even if it spans many times that size.

## One compacted Nat decoder, 2026-12-15

Following slean 77ec0492d's negative_literal fixture, changed the
signed limb count of the value of `huge` in a throwaway build of
test/data/Imported.lean. The flat checker rejected it. Checking only
`huge` accepted all ten declarations, and the exporter produced a
negative natVal. Both paths now call the same Compact.nat_field.
The region reader still supports signed Int. The oracle test first
checks the original values, then flips the sign and requires a
negative Nat diagnostic for all three commands.

Alternating pairs against cd91713 after a warm-up. The named check
selected huge, topScalar and balancedResidue in a clean copy. Lean
used direct loading with deferred proofs. Minimum / median seconds
are from the internal timer.

| Input | Domains | Pairs | Before | After | Median instructions, B | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Named | 1 | 9 | .1806 / .1819 | .1809 / .1819 | 1.540 → 1.541 | 327 → 327 |
| Named | 8 | 9 | .0875 / .0897 | .0888 / .0907 | 1.494 → 1.497 | 330 → 329 |
| Lean | 8 | 7 | 2.197 / 2.270 | 2.213 / 2.248 | 105.38 → 105.49 | 1209 → 1217 |

The eight-domain named check took a millisecond longer at the median.
The installed workload moved in the other direction.

### Cumulative export change

Five alternating pairs of Init NDJSON checks against 4df2dbe at
eight domains. Median time fell 45.7% and median RSS fell 25.1%.
Both measurements include all phases of a direct check.

| Release | Total minimum / median s | Median load s | Median kernel s | Median instructions, B | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4df2dbe | 5.439 / 5.622 | 3.360 | 2.259 | 113.28 | 1822 |
| Through the shared Nat decoder | 2.874 / 3.051 | 1.873 | 1.174 | 88.32 | 1365 |

Repeated the external wall-time comparison with the same Rust builds,
inputs, warm-ups and run order as above. The installed Lean commands
still report different declaration totals. Gruszka reads packed data.

| Input | Checker | Minimum / median s | Median peak MB | Median instructions, B |
| --- | --- | ---: | ---: | ---: |
| Installed Lean | LeanOx | 2.200 / 2.260 | 1212 | 105.70 |
| Installed Lean | slean 77ec0492d | 3.120 / 3.210 | 1934 | 96.76 |
| Init NDJSON | LeanOx | 2.970 / 3.045 | 1365 | 88.32 |
| Init NDJSON | slean 77ec0492d | .700 / .715 | 733 | 21.65 |
| Init Susz | Gruszka 3e395ad | .480 / .495 | 323 | 22.31 |

## Host exceptions in IR tasks, 2026-12-15

slean's negative_literal fixture casts a negative Int to Nat. The
OxCaml worker raised in a conversion to a machine word before the
declaration reached the kernel. The frontend waited on a promise the
worker could no longer resolve. Sampling the original process showed
the caller sleeping in Ir_task.get and all workers idle. The revised
runner exits with the conversion diagnostic. This test is separate
from the sixteen source comparisons. Matching acceptance of the
malformed value is outside the supported input contract.

`Ir_task_call` shares one condition among the tasks of a top-level
call. Host exceptions wake that call's blocking waiter. Lean errors
still travel as values. A regression in the IR oracle trips a runtime
guard in a worker between two independent successful calls and checks
the complete output at one and eight callers.

The first version decremented the global count of waiters on return
from a blocking wait. This left a window after the signal in which
an idle pool appeared to have a dropped promise. The eight-caller
median on 80 calls to the `tasks` probe rose from .104 to .153 s. The revised
filler decrements the count before signaling, with a shared flag
so that failure can retire the same wait exactly once. With 400
probes, nine alternating pairs at eight callers took .415 / .433 s
before and .406 / .432 s after the change. Neither version needed
a collection for dropped promises in those nine pairs. The probe
covers nested waits, IO errors, cancellation, locks and map and
bind chains. Each probe uses the same worker pool, regardless of
the number of concurrent top-level callers.

The first short pure-call control was noisy. Allocating the condition
lazily and sharing one condition across a domain's calls both added
complexity without a consistent time saving. In a longer rotation on
eight callers, 12,000 sumTo calls took .332 / .378 s originally and
.329 / .371 s with one condition per invocation. On 1,200 calls to
tasks the corresponding times were 1.235 / 1.262 and 1.232 / 1.295 s.
The other designs reached medians of 1.352 and 1.297 s for tasks in
their respective comparisons. Kept one condition per invocation.

The pool was waking every worker even when enqueueing one new job.
The destination type now records whether any worker can take a job
or a particular worker must resume a fiber. Only the latter requires
a broadcast. Repeated the comparison in rotating order with the
original f32f1b4 runner, the supervised runner before changing the
wakeup and the retained version. All three produced identical output.
Run time excludes linking and initialization. The last two columns
are process medians for the original and retained runners.

| Callers | Probes | Rounds | Original min / median s | Supervised | With targeted wakeups | Instructions, B | Peak MB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 1200 | 9 | 1.241 / 1.318 | 1.274 / 1.310 | 1.257 / 1.303 | 29.88 → 29.87 | 984 → 1010 |
| 1 | 48 | 6 | .457 / .470 | .439 / .504 | .392 / .450 | 46.87 → 49.53 | 699 → 699 |

The eight-caller elapsed difference is within run-to-run variation.
Peak RSS rose 26 MB at eight callers. One-caller instruction counts
vary with the garbage collector and increased in this comparison.
The data do not establish a general task speedup.

## Compare recursors before reducing them, 2026-12-15

The combined source build produced less shared expressions than the
stock build. In the generated Init.Grind.Ring.CommSolver, the proof
of Mon.degree_k_eq_degree compared two Nat.rec applications with
separately allocated step closures. The trace repeated the same
sequence of Nat.rec, Mon.rec, lambdas and Nat.add as it counted down
from hugeFuel (1,000,000). Stopped the full Init check after six
minutes. The same compiled proof from stock Lean took 20 conversion
misses. With --fuel 200 the generated proof ran out at 1,813 misses.

Gruszka 3e395ad tries congruence as one strategy under a common
head (kernel/tc.rs, strategy K). LeanOx already probes arguments of
definitions under a budget. Letting the same test cover recursors
took the generated proof to 34 misses, with no change to the budget.
The full generated Init, HashSet and TreeSet roots passed directly
on eight domains in 1.080, 1.134 and .806 s in a verification run.
These timings are for checking already built modules. The frontend
used to produce them was 4df2dbe.

Interleaved direct checks of the installed modules against 7f0f6bd.
Times include loading. The first five pairs on one domain moved
from 4.901 / 5.148 to 4.933 / 5.316 s despite nearly identical
instruction counts. The longer repeat below did not reproduce it.

| Root | Domains | Pairs | Before min / median s | After min / median s | Median instructions, B | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Init | 1 | 7 | 4.866 / 5.102 | 4.920 / 5.086 | 42.20 → 42.10 | 307 → 307 |
| Init | 8 | 5 | .956 / .967 | .935 / .966 | 45.03 → 44.97 | 586 → 594 |
| Lean | 8 | 5 | 2.228 / 2.247 | 2.164 / 2.264 | 105.19 → 105.37 | 1213 → 1207 |

## Rust review through slean f4c93788d, 2026-12-15

Another 64 commits after 77ec0492d. Gruszka stayed at 3e395ad.
Rebuilt slean-kcheck in release mode. Earlier timings keep their
original revisions.

- 4b291ca6a and 18119ef03 handle wide projection indices. The LeanOx
  runtime and Lean agreed on both the kernel and Meta fixtures. But
  the export checker accepted eta-struct-major-and after replacing
  field zero by 4294967296. Both loaders now check the representation
  before storing either an index or a bound variable's range.
- e93ab0af3 extends the heartbeat fixture with an inductive timeout.
  The existing task counter gave the same output as Lean. The newer
  depth, diagnostics and exception_env probes found differences.
  LeanOx accepted both depths, omitted kernel reduction statistics
  and reported an expected sort in place of the bad argument to
  Nat.succ inside the two malformed constructor types.
- ed75ec5af enables rollback of temporary values in very large
  sessions. Its threshold is 1,048,576 values. LeanOx normally resets
  between declarations after 65,536 values with eight store workers.
  Profile individual proofs that cross the larger threshold before
  introducing undo logs for updates to earlier values.
- 08c0a5680 avoids clearing empty replacement tables. LeanOx already
  checks the used count in Term.recycle and Int_table.clear.
  317f03631 and a8e195854 target simplification and omega. Their
  new source fixtures matched, including expected failures. Both
  tactics run from Lean's own IR here. Replicating those Rust passes
  would require another implementation of each tactic.

Index checks against d35ce77, eight domains, direct checks. The
second export series reversed the initial order. The export medians
were higher both times, by 3.2% and 1.7%. In the repeat median cycles
fell from 30.20 to 29.67 billion, with kernel times within .2 ms.
The checks prevent a false acceptance and apply only at the leaves.

| Input | Pairs | Before min / median s | After min / median s | Median instructions, B | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Lean | 5 | 2.236 / 2.281 | 2.190 / 2.225 | 105.36 → 105.45 | 1212 → 1201 |
| Init NDJSON | 5 | 2.961 / 2.999 | 2.939 / 3.094 | 87.54 → 88.37 | 1361 → 1376 |
| Init NDJSON | 7 | 2.925 / 2.982 | 2.947 / 3.034 | 88.03 → 88.34 | 1366 → 1352 |

### Numeral limits and refreshed comparison

slean 8311e848f checks the size of computed naturals in whole limbs.
Under LEAN_NAT_MAX_SIZE=16, stock Lean accepts the product 2^32 × 2^32
and refuses 2^64 × 2^64. It also refuses the power 2^100 because
its estimate multiplies the base's storage by the exponent. LeanOx
now agrees on all five results in fast_kernel_nat_size, including
the exponent that exceeds 32 bits. The regression also checks that
ordinary runtime multiplication can still produce a third limb.

Against 14a5796 on installed Lean, five direct pairs at eight
domains took 2.174 / 2.217 s before and 2.170 / 2.277 s after.
The kernel medians moved from 1.389 to 1.368 s. Median retired
instructions fell from 105.29 to 104.86 billion and median peak RSS
from 1217 to 1215 MB. The full-check median was 2.7% higher, within
the spread of the installed runs.

Repeated the external comparison at eight workers on the same M1 Max,
with one warm-up per binary, seven alternating pairs on installed
Lean and six rotating rounds on the Init export. The two installed
commands reported 212,552 and 204,450 declarations. On Init the two
NDJSON readers reported 59,979 and 58,547. Gruszka reads the packed
Susz form of the same export. The table excludes packing time.

| Input | Checker | Wall min / median s | Median peak MB | Median instructions, B |
| --- | --- | ---: | ---: | ---: |
| Installed Lean | LeanOx | 2.220 / 2.310 | 1208 | 104.72 |
| Installed Lean | slean f4c93788d | 3.130 / 3.230 | 1932 | 96.79 |
| Init NDJSON | LeanOx | 2.980 / 3.055 | 1363 | 88.14 |
| Init NDJSON | slean f4c93788d | .700 / .745 | 724 | 21.56 |
| Init Susz | Gruszka 3e395ad | .480 / .515 | 326 | 22.35 |

Five fresh interleaved pairs against 4df2dbe on Init NDJSON with
eight domains, including all changes through the numeral limits.
The internal median fell 45.6% and peak RSS fell 25.0%. Reading
and packing the export now take 63% of the median total time.

| Build | Total min / median s | Median load s | Median kernel s | Median instructions, B | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4df2dbe | 5.498 / 5.539 | 3.351 | 2.237 | 113.54 | 1805 |
| With kernel numeral limits | 2.961 / 3.014 | 1.905 | 1.111 | 88.13 | 1355 |

### Kernel recursion limits from the slean review

slean f8e4e82e5 supplied the test. With 8,000 nested applications,
Lean rejects depth 256 and accepts 100,000. LeanOx had discarded
both limits. The two environment APIs now pass the limit to the
substitution checker. Testing with stock Lean also located the exact
boundary at 15 nested arguments for a limit of one.

Eight independent calls added 96,028 definitions in all. Alternated
the 21fa522 runner and the change after warming each. Run time excludes
linking. Instructions and peak RSS cover the whole process. The finite
limit added about 0.4% in instructions and 1.6–1.7% in median run time.
The unlimited path's median fell slightly. The separate frozen-store
evaluator does not perform this accounting.

| Domains | Limit | Pairs | Before min / median s | After min / median s | Median instructions, B | Median peak MB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 1024 | 7 | .403 / .406 | .405 / .413 | 35.10 → 35.22 | 943 → 942 |
| 8 | 0 | 5 | .430 / .434 | .394 / .429 | 35.02 → 35.10 | 940 → 943 |
| 1 | 1024 | 5 | 2.141 / 2.160 | 2.154 / 2.194 | 34.26 → 34.40 | 849 → 850 |

### Follow-up through slean 313a2b657, 2026-12-15

The first depth change passed the focused test but regressed the
heartbeat fixture. It charged a level even for continuing the same
weak-head reduction, so both Fibonacci checks reached the recursion
limit before timing out. A chain of 32 type aliases reproduced it at
depth one. Following a head now keeps its level. Reducing a subterm
still borrows a level, and every reduction still consumes fuel.

slean 3b8bcfa9e showed why an exception's environment matters. An
invalid constructor involving `Nat.succ` was reported as an expected
sort. Replaying the signatures with the family names in scope gives
Lean's application mismatch, including the shortened names inside a
namespace. A direct comparison checks both mutual names, the absence
of all three constructors, free variable IDs, binder annotations and
the unchanged caller for checked and unchecked additions.

The 18:15 pull brought 16 commits after f4c93788d. Gruszka stayed
at 3e395ad. All twenty selected source fixtures agreed at f4c93788d.
The only fixture changed at 313a2b657 was `exceptions`. Reran it and
matched the new invalid projection from bf77f8986. This checks
the reported error. It does not establish identity of all auxiliary
constants in the exception's environment. Rebuilt slean-kcheck in
release mode and verified 204,450 declarations on installed Lean.

- f72a16d20 disables the region optimization from ed75ec5af. Its
  rollbacks discarded reusable evaluation results. The upstream
  single-worker example went from .25 s without regions to over
  90 s with them. Keep each worker's memo entries for the duration
  of a proof. Revisit only with evidence of memory pressure there.
- deaea012d and 561e3cfbb control and report memory reserved by
  heavyweight proofs. LeanOx has no such reservation gate. Profile
  concurrent large proofs before adding one.
- 3d67f8aa7 decodes only the requested character of a string slice.
  LeanOx already uses `String.get_utf_8_uchar` at the byte offset.

### Contiguous parameter slots in the interpreter

Sampled two long modules from the Std comparison, the implementation
and lemmas for BVExpr.Circuit.Expr. Both spent substantial time in
Ir_eval.body and Ir_eval.expr. The earlier review of slean d24e2f070
led to direct primitive calls. For interpreted functions the analogous
opportunity is to use the lexical numbering already assigned to every
parameter. The old resolver built a separate array containing 0 through
arity minus one. The caller made a list and the callee traversed it
while looking up each index. Now resolved calls copy the operands
straight into the new frame. Joins only store a base and count. This
retains frame allocation, unlike the earlier experiment in HANDOFF.md.

Release runner at 835c11d versus the new layout on the M1 Max. Warmed
each binary once and alternated orders. The repeated binder and
inductive comparisons rotated a third runner, 21fa522, to measure the
cumulative cost of the kernel changes too. Execution times exclude
linking and initialization. Instructions and maximum RSS cover the
whole process. Output was compared on every run.

| Work | Domains | Runs each | Before min / median s | After min / median s | Median instructions, B | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| mapBench 100000 | 1 | 5 | .566 / .567 | .563 / .564 | 17.30 → 17.21 | 734 → 733 |
| mapBench 24000 per worker | 8 | 5 | .200 / .241 | .194 / .211 | 22.10 → 21.61 | 818 → 817 |
| scramble 190000 per worker | 8 | 5 | .124 / .141 | .123 / .125 | 23.39 → 23.21 | 750 → 750 |
| Binders with depth limit | 1 | 5 | 2.147 / 2.164 | 2.112 / 2.149 | 35.12 → 34.01 | 838 → 838 |
| Binders with depth limit | 8 | 6 | .401 / .441 | .397 / .402 | 35.48 → 34.97 | 941 → 941 |
| Binders without depth limit | 8 | 8 | .397 / .407 | .394 / .400 | 35.25 → 34.99 | 942 → 942 |
| Inductive blocks | 8 | 6 | .598 / .663 | .567 / .646 | 50.54 → 49.66 | 1095 → 1086 |
| Std.Data.HashMap.Basic | 8 | 5 | 4.956 / 4.971 | 4.885 / 4.919 | 93.32 → 91.78 | 1191 → 1184 |

The first five unlimited binder pairs had a slower median (.428
to .445 s) and a faster minimum (.424 to .405 s). The repeat above
gave a small improvement on both measures. Against 21fa522, the
eight-domain medians were .429 to .402 s with a depth limit, .440
to .400 s without one and .633 to .646 s for inductives. The last
increase was 2%, with the minimum falling from .604 to .567 s and
median instructions from 49.96 to 49.66 billion. Treat the small
timing differences as noise. HashMap.Basic took 6.060 to 6.010 s
including link and startup.

Separate one-domain Gc.quick_stat measurements include linking.
Minor words fell from 210.48 to 199.33 million for mapBench 100000,
158.95 to 154.07 million for 12,000 checked binders, and 191.35 to
186.31 million for 80 batches of nine successful inductive blocks.
For 500,000 tail calls rotating arguments the saving was 6.00 million
words, consistent with removing four list cells per call.

### Nested fields exposed by substituting a function

Lean.Data.PrefixTree and Lean.Data.Json.Basic both failed the exact
recursor check. In the dependent map's `inner` constructor LeanOx
built the hypotheses for both subtrees but missed the one for the
value field. Its type was an application of the substituted lambda.
Exposing that head restored the hypothesis. The field itself retains
its original type. The traversal uses the runtime's existing beta
reduction with let expansion disabled. The checker is unchanged.

The same nine-block benchmark as above, alternating release runners
after a warm-up against 2215fdb. Eight calls with counts 80 through
87 on eight domains and 20 through 27 on one. These runs overlapped
source dependency discovery. The instruction differences were under
1% either way. The measurements show no clear cost on the earlier
cases. The new case had no successful baseline.

| Domains | Pairs | Before min / median s | After min / median s | Median instructions, B | Median peak MB |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 7 | .671 / .710 | .631 / .675 | 51.42 → 51.68 | 1092 → 1090 |
| 1 | 5 | .975 / 1.181 | .968 / 1.110 | 21.59 → 21.44 | 811 → 811 |

### Final comparison after the 18:15 reference update

M1 Max, eight workers, release builds after the nested-field fix.
Warmed each command once. Alternated seven pairs for the installed
Lean closure and rotated six rounds for the Init export. Wall times
include startup and exit. LeanOx used eight load workers with the store
cache off. slean used `--cold-proofs` for installed Lean. No source
builds ran during this comparison.

| Input | Checker | Declarations reported | Wall min / median s | Median peak MB | Median instructions, B |
| --- | --- | ---: | ---: | ---: | ---: |
| Lean modules | LeanOx | 212,552 | 2.290 / 2.390 | 1206 | 104.86 |
| Lean modules | slean 313a2b657 | 204,450 | 3.140 / 3.380 | 1930 | 96.91 |
| Init NDJSON | LeanOx | 59,979 | 2.950 / 3.030 | 1358 | 87.65 |
| Init NDJSON | slean 313a2b657 | 58,547 | .700 / .710 | 728 | 21.57 |
| Init Susz | Gruszka 3e395ad | — | .470 / .495 | 326 | 22.36 |

The installed-module result favors LeanOx. The export remains the
larger performance opportunity. LeanOx retired about four times as
many instructions as slean there. The two NDJSON checks read the
same file. Gruszka read the packed form, excluding packing time.

## 2026-12-15 · Compact export links and slean d76565a21

Same machine, files, warm-up and rotation as the previous table.
The 19:00 pull advanced slean by eleven commits. Rebuilt slean-kcheck
with the locked dependencies. Gruszka remained at 3e395ad.

| Input | Checker | Declarations reported | Wall min / median s | Median peak MB | Median instructions, B |
| --- | --- | ---: | ---: | ---: | ---: |
| Lean modules | LeanOx | 212,552 | 2.250 / 2.280 | 1211 | 104.61 |
| Lean modules | slean d76565a21 | 204,450 | 3.140 / 3.290 | 1924 | 96.84 |
| Init NDJSON | LeanOx | 59,979 | 1.880 / 1.925 | 995 | 76.61 |
| Init NDJSON | slean d76565a21 | 58,547 | .700 / .725 | 728 | 21.56 |
| Init Susz | Gruszka 3e395ad | — | .480 / .480 | 321 | 22.32 |

Gruszka starts with the packed file. LeanOx's export now uses the
integer links seen in slean-ndjson. Most records take three words
inline on a page. Only reachable terms get frozen. Retaining the
compact graph lets the checker report even unresolved names.
The gap on raw NDJSON is still 2.66×. In five separate paired runs
against 4bb23d0, Init load including packing took 1.183 s median.
That alone exceeds slean's total. A useful next experiment is to
measure time and allocation by record class and the interval workers
spend waiting for resolution.

The upstream image lookup in f664522df skips import discovery on
a hit. LeanOx already consults its validated manifest first in
`Store_cache.load`. The import-image change concerns the front end.
Avoid using a checker cache as an executable environment.

In 1fc68eae1 slean fixed copying the whole array on repeated list
appends. LeanOx's `Varray.push` extends the backing array in place
between growths while preserving old versions. On one domain,
`repeatedAppend` in the IR probe ran 10.33 billion instructions at
zero iterations including startup. At 10k, 20k, 40k and 80k iterations
the totals were 10.57, 10.77, 11.16 and 11.96 billion. Doubling the
input roughly doubled the additional work. The original seed, final
size, last element and length after `flatMapM` agreed with Lean.
Keep the general array operation.

## 2026-12-15 · Read canonical records in place and verify direct ids

slean-ndjson reads common records directly from the input window
(9aaf1859a, 63b230903). Gruszka 3e395ad uses Susz expression ids
directly, adding a base for block references in kernel/env.rs.
NDJSON allows aliases and sparse ids, so the corresponding property
has to be established while reading each export.

On Arena Init, 5,228,615 applications and 834,224 binders left
432,457 lines for JSON. The first prototype removed line scans and
copies for those two common forms. The parser accepts only a complete
match ending in a newline or at the end of the block. Other layouts
use the original JSON decoder with a scratch buffer per block.

A probe around each decode still counted 176 allocated bytes per
application and 264 per binder. A recursive function closing over
the buffer and start offset cost 48 bytes per number. Passing them
as arguments brought the counts to 32 and 72 bytes. Summing allocation
inside worker tasks over all batches gave 2,180 MB originally, 1,657 MB
after the line and scratch changes and 744 MB with explicit arguments.
Using a byte array and its valid length also cut the single-domain
decode phase from 1.91 to 1.53 s in a trial. The coordinator still
spent most of its time resolving ids.

The compact graph assigns ids starting at one. Its table now remembers
the length of the verified prefix for which external id i maps to i+1.
The first mismatch starts an ordinary page. Entries beyond gaps stay
in the sparse table and still participate in duplicate checks. Two
alternating pairs measuring only the build up to the graph went from
.703 and .709 s to .576 and .598 s at eight domains, with peak RSS
down from 480–487 to 396–405 MB. The ordinary environment reader
retains explicit values throughout.

Release checks against a6483cf on the M1 Max, alternating the order
in each successive pair. Times are internal minimum / median seconds
including packing and checking. Load includes packing. Instructions
and peak RSS are medians for the whole process.

| Export | Domains | Pairs | Before | After | Load median s | Instructions B | Peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Init | 1 | 3 | 8.003 / 8.003 | 6.878 / 6.905 | 3.512 → 2.406 | 73.10 → 63.20 | 700 → 603 |
| Init | 8 | 6 | 1.968 / 1.982 | 1.727 / 1.742 | 1.227 → .993 | 76.65 → 66.68 | 991 → 901 |
| Std | 8 | 6 | 3.601 / 3.698 | 3.173 / 3.248 | 2.108 → 1.683 | 143.05 → 126.66 | 1491 → 1363 |

The one-domain graph reader and packer allocated 1,171,932,496 bytes
on Init, down from 2,657,498,064. The frozen 151,690,374-byte Init
and 246,380,325-byte Std snapshots were identical across builds and
domain counts. All 232 diagnostic and exit-code comparisons agreed.

After removing the duplicate batch length, repeated six eight-domain
pairs per export in two groups with opposite starting orders. This
series was noisier. Init kernel medians alone moved from .804 to
.862 s, versus .750 to .743 s above. Load medians still fell from
1.302 to 1.051 s and from 2.187 to 1.739 s. The end-to-end results
below include that variance.

| Export | Before s | After s | Instructions B | Peak MB |
| --- | ---: | ---: | ---: | ---: |
| Init | 1.972 / 2.159 | 1.730 / 1.949 | 77.02 → 66.83 | 992 → 902 |
| Std | 3.617 / 3.987 | 3.184 / 3.405 | 143.53 → 126.72 | 1484 → 1363 |

The ordinary environment reader also improved. In three Init pairs,
read time on one domain went from 4.501 / 4.502 to 3.570 / 3.592 s.
At eight domains it went from 1.864 / 1.890 to 1.813 / 1.824 s.
Median peak RSS fell from 928 to 900 MB and from 978 to 951 MB.

## 2026-12-15 · Refresh through slean d82f94223

The 19:34 pull brought nine more slean commits. Rebuilt slean-kcheck
from its lockfile. Gruszka stayed at 3e395ad. Same machine, eight
workers, one warm-up, then seven rotations on the installed Lean
closure with cold proofs and six on Init. No LeanOx store cache.
Both NDJSON readers saw the same file. The Susz result excludes packing.
These are whole-command times with different declaration counts.

| Input | Checker | Declarations | Wall min / median s | Median peak MB | Median instructions B |
| --- | --- | ---: | ---: | ---: | ---: |
| Lean modules | LeanOx | 212,552 | 2.360 / 2.520 | 1192 | 104.51 |
| Lean modules | slean d82f94223 | 204,450 | 3.350 / 3.550 | 1938 | 96.91 |
| Init NDJSON | LeanOx | 59,979 | 1.750 / 1.755 | 907 | 66.78 |
| Init NDJSON | slean d82f94223 | 58,547 | .750 / .760 | 728 | 21.59 |
| Init Susz | Gruszka 3e395ad | — | .520 / .545 | 325 | 22.36 |

slean cfb2b548a reuses validated content digests for import images
across copies of a source tree. Our checker manifest stores resolved
module paths and stamps. Copied files can have a different search
order or shadow a dependency. A shared digest cache would still need
to resolve every import before reuse. Measure copied-tree workloads
and account for the first hash before adopting this change.

The isDefEq comparison in a59ca8ace found that two objects with
the same free variable id must denote the same local. LeanOx already
keys the query table by the decoded name. The Queries fixture now
reconstructs that id, compares with a different local bearing the
same user name and assigns an expression metavariable. The Sat
fixture covers a745d39c1's DIMACS boundary by printing literals
numbered from one for atoms 2^64−1 and 2^100. Both fixtures agree
with Lean. Std.Time arithmetic from d82f94223 already runs through
Lean's IR. The generated Std client covers leap days, invalid dates
and epoch conversion.

## 2026-12-15 · Reuse decoded export batches

The coordinator resolves batch N while workers decode batch N+1.
Only two sets of decoded arrays can be live. Each block now owns
its growable array and JSON scratch until the join. The coordinator
delivers the records in order and clears references before the next
swap. An oversized JSON token releases its scratch storage on reset.
Both targets keep the original record type and validation path.

On Init, four interleaved pairs of a standalone reader and packer
at eight domains took .997 s median before and .846 s with reusable
arrays. Inlining both the decoder and coordinator without reuse took
.996 s. A separate three-pair comparison of reusable representations
gave .830 s with Dynarray, .834 s with a manually grown array and
.828 s with flat application and binder records. Keep Dynarray.

Release `tools/ab.sh` on the M1 Max against d406c1f, alternating the
order after a warmup of both programs. Each time is the minimum / median
in seconds from the checker, including loading, packing and checking.
Load, retired instructions in billions and peak RSS in decimal MB are
medians. The second Init series started with the new binary.

| Export | Domains | Pairs | Before | After | Load s | Instructions B | Peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Init | 8 | 6 | 1.789 / 1.850 | 1.679 / 1.803 | 1.038 → .890 | 66.88 → 62.43 | 892 → 848 |
| Init, reversed | 8 | 6 | 1.686 / 1.730 | 1.544 / 1.590 | .985 → .839 | 66.68 → 61.99 | 898 → 852 |
| Std | 8 | 6 | 3.103 / 3.243 | 2.891 / 2.935 | 1.700 → 1.430 | 126.65 → 118.92 | 1351 → 1259 |
| Init | 1 | 3 | 6.798 / 6.809 | 6.497 / 6.541 | 2.400 → 2.138 | 63.19 → 60.37 | 603 → 574 |

The first Init series had kernel medians of .856 and .906 s. Reversing
the order gave .745 and .748 s. Both measured about .15 s saved in
load. Single-domain allocation for the compact reader and packer fell
from 1,171,932,496 to 1,037,308,096 bytes. Three Init pairs through the
ordinary environment reader gave read times of 1.812 / 1.814 s then
1.538 / 1.555 s at eight domains and 3.626 / 3.689 s then 3.399 / 3.431 s
at one. Single-domain packing medians there were .367 and .398 s, with
unchanged allocation. Median wall time including packing fell from
4.075 to 3.853 s.

The old one-domain and new eight-domain store snapshots were identical
on Init (151,690,374 bytes) and Std (246,380,325 bytes). All 232 small
exports kept their diagnostics and exit codes. A streaming test retains
values across several reuses of each batch with oversized strings,
malformed records and a final short batch.

### What can run concurrently during packing

In a separate experiment, passing a visitor to the graph avoided
constructing a temporary `Term.shape` for each application and binder.
Allocation during packing fell from 176.1 to 30.6 MB on Init. In four
alternating pairs the median packing time moved from .396 to .404 s.
Dropped the extra abstraction.

slean's `bulk_build_exprs_ready` in `slean-term/src/bulk.rs` can
compute summaries in parallel for terms whose children are ready.
To estimate the available work on our graph, group consecutive blocks
into waves of eight. A link to a previous wave is ready. A link to
another block of the same wave must wait, as must any ancestor of a
deferred term in that block. This assumes no publication during a wave.

| Terms per block | Init deferred | Std deferred |
| ---: | ---: | ---: |
| 1,024 | 25.85% | 24.20% |
| 4,096 | 19.54% | 19.39% |
| 16,384 | 15.43% | 17.45% |
| 65,536 | 21.27% | 20.04% |

These are dependency counts. They exclude scheduling, reachability,
relocation, table construction and the cost of revisiting deferred
terms. Source order agreed with reachable postorder for 6,136,717 of
6,137,092 Init terms and 9,928,149 of 9,928,514 Std terms. Even those
exports contain reordered nodes. Arbitrary input can have aliases,
holes and unreachable operands too large to encode. Any parallel pass
must leave the order of errors and the treatment of dead terms intact.

## 2026-12-15 · Compare all three checkers on the same export

Eleven slean commits through 56015c282 since d82f94223 moved the do,
grind and linter frontends into their callers' crates, converted more
calls to direct Rust calls and corrected the version gate for the
Deprecated initializer. The kernel, term, export and kcheck crates
were unchanged. LeanOx resolves named calls to machine-local function
references once in `Ir_eval.resolve`. The corresponding OCaml call
already transfers arguments into the target frame. All 20 slean
kernel fixtures matched Lean, including the expected failures.

Gruszka 3e395ad also accepts NDJSON directly. Its `kernel/mod.rs`
packs that input in memory on the requested number of workers. The
new benchmark includes that cost and times prepacked input separately.
On the development Mac with the Arena export available, run

```sh
make bench-references MODULE=_ref/arena/_build/tests/init.ndjson JOBS=8 ROUNDS=8 PACKED=1
make bench-references MODULE=Lean JOBS=8 ROUNDS=6
```

Release builds on the M1 Max. One warmup each, then rotate the first
checker each round. Installed Lean uses the direct LeanOx loader with
caching off and slean's `--cold-proofs`. Wall seconds include launch
and exit. RSS in decimal MB and instructions in billions are medians.
Counts are reported by each checker. Gruszka prints only a verdict.

| Workload | Checker | Declarations | Min / median s | Peak MB | Instructions B |
| --- | --- | ---: | ---: | ---: | ---: |
| Lean modules | LeanOx 2a3a024 | 212,552 | 2.470 / 2.540 | 1209 | 104.61 |
| Lean modules | slean 56015c282 | 204,450 | 3.350 / 3.430 | 1939 | 96.92 |
| Init NDJSON | LeanOx 2a3a024 | 59,979 | 1.570 / 1.615 | 850 | 62.16 |
| Init NDJSON | slean 56015c282 | 58,547 | .730 / .780 | 728 | 21.62 |
| Init NDJSON | Gruszka 3e395ad | — | .620 / .635 | 473 | 24.75 |
| Init Susz | Gruszka 3e395ad | — | .520 / .530 | 324 | 22.33 |

The three NDJSON runs read the very same file. The last row starts
from the output of `susz pack` 0.7.1. Packing alone cannot explain
the remaining export gap. LeanOx retires about 2.5 times as many
instructions as Gruszka even with packing included.

## 2026-12-15 · Interpreter sample during the declaration build

Sampled the release IR runner during the staged source build with
macOS `sample` for 12 s at 2 ms intervals per module. Counts give
the number of samples with that function at the top of the stack.
Array creation includes all call sites.

| Module | `Ir_eval.body` | `Ir_eval.expr` | `Ir_frame.transfer` | `uniform_array_make` |
| --- | ---: | ---: | ---: | ---: |
| Lean.Meta.WrapInstance | 845 | 614 | 126 | 225 |
| Lean.Elab.MutualDef | 1,048 | 777 | 152 | 306 |

Both samples point to the interpreter loop as the next place to
measure. They cannot predict an end-to-end speedup. Keep the current
direct argument transfer while comparing dispatch changes on whole
modules.

## 2026-12-15 · Dispatch and building constructors in their final storage

Release runner f442bc5 on the M1 Max. Its ARM64 function entry for
`Ir_eval.run` reserves 144 bytes for closures capturing the frame.
Passing the frame explicitly removed 9.00 million minor words in
500,000 rotating tail calls. That alone reduced the HashMap.Basic
median by only 2% and left a one-domain map benchmark essentially flat.
Asking OxCaml to loop over instructions and gathering operands in a
single buffer still lost 5% on the latter (.595 to .628 s). Both
experiments still copied fields into a second array or block and
constructed a temporary zeroed scalar area.

The final version has the resolver compute the scalar layout once.
The interpreter reads operands directly into the constructor and
the allocator already zeroes its scalar words. The measurements include
the new representation for wide constructors. Each release runner ran
one warmup and six alternating pairs per row. Execution excludes link
and startup. Instructions and peak RSS cover the whole process. The
probe rows name the first input, with successive workers adding one.

| Work | Domains | Before min / median s | After min / median s | Median instructions B | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| mapBench 100000 | 1 | .557 / .566 | .546 / .562 | 17.22 → 17.23 | 741 → 740 |
| mapBench 100000, reverse order | 1 | .559 / .569 | .545 / .550 | 17.22 → 16.81 | 741 → 740 |
| frameCalls 2000000 | 1 | .185 / .186 | .186 / .186 | 13.21 → 13.26 | 687 → 687 |
| mapBench 64000 | 8 | .469 / .524 | .451 / .472 | 42.73 → 41.01 | 987 → 985 |
| frameCalls 2000000 | 8 | .196 / .218 | .192 / .201 | 32.68 → 31.42 | 753 → 753 |
| scramble 500000 | 8 | .321 / .358 | .304 / .323 | 44.14 → 41.83 | 753 → 754 |
| kernelBinders 7000 | 8 | .258 / .272 | .246 / .253 | 25.36 → 24.24 | 867 → 867 |
| Std.Data.HashMap.Basic | 8 | 4.861 / 4.915 | 4.543 / 4.568 | 91.11 → 85.79 | 1184 → 1170 |

All deterministic probe outputs and step counts agreed. The main
machine's step count during a parallel frontend run varies even
across repeats of the same binary. For HashMap.Basic every run
matched stock Lean on messages and all 94 declarations including
proofs. Wall time including startup was 5.980 to 5.630 s median.
One-domain map wall time moved from 1.860 to 1.905 s and from 1.870
to 1.845 s on the repeat. Treat one-domain timing as near parity.

Separate one-domain runs with `Gc.quick_stat` at exit include linking.
Minor words fell from 199.50 to 167.13 million on mapBench 100000,
154.19 to 137.79 million on kernelBinders 12000, 149.16 to 137.65
million on scramble 500000 and 108.91 to 99.90 million on frameCalls
500000.

## 2026-12-15 · Meeting an earlier abbreviation during conversion

Pulled and rebuilt slean 425d51c3d. Gruszka stayed at 3e395ad.
Of 30 new slean commits, 7319dd97f changed the kernel's lazy delta
comparison. Its reported motivating example was a CFSG certificate.
We tested the mechanism independently on a small typed environment.
The same review found two changes that need no parallel change here.
LeanOx already closes a module descriptor after mapping (5cffc3c74)
and its compact writer emits GMP objects without interning them by
numeric value (8ff5d1a20).

In [delta_test.ml](test/delta_test.ml), one side starts at an
abbreviation application and the other unfolds to it one step later.
The underlying definitions have equal heights. Against 7258ad5,
checking either direction with a fresh worker fell from 12 to 8 steps
at depth 4 and 264 to 8 at depth 256. A change of argument still
fails with a type mismatch. The whole store test runs on one and
eight domains. The old one-domain checker and new eight-domain checker
agreed on status and diagnostics for all 223 small non-performance
Arena exports and the nine repository exports.

Inspired by slean ac7096c4b, `tools/ab.sh` now also prints the total
time and instruction ratios for each matched pair and their medians.
A/B above one favors B. The ordinary minimum and median columns
remain. On the M1 Max with the store cache disabled, warmed both
release binaries once, then alternated order. Times in seconds and
peak RSS in decimal MB. Instructions in billions.

| Root | Domains | Pairs | Before min / median | After min / median | Paired time A/B | Median instructions | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Lean | 8 | 6 | 2.225 / 2.303 | 2.194 / 2.285 | 1.011 | 104.64 → 104.63 | 1206 → 1201 |
| Std | 1 | 5 | 8.714 / 8.991 | 8.919 / 9.006 | .997 | 74.12 → 73.91 | 468 → 468 |
| Init | 8 | 6 | .859 / .944 | .835 / .903 | 1.027 | 44.52 → 44.37 | 598 → 590 |

Timings on whole libraries are within normal variation. The reason
to keep this change is the constant work on the constructed chain.

## 2026-12-15 · Eight workers after the slean update

Ran `make bench-references JOBS=8 ROUNDS=6` with `MODULE=Lean` and
then `MODULE=_ref/arena/_build/tests/init.ndjson` on the M1 Max.
Each release binary ran once to warm up. The starting checker
rotated each round. Times include launch and exit. The module
check used Lean 4.36.0 with `LEANOX_CACHE=off` and slean's
`--cold-proofs`. All three export checks started from raw NDJSON.

| Input | Checker | Reported declarations | Min / median seconds | Median peak MB | Median instructions (billions) |
| --- | --- | ---: | ---: | ---: | ---: |
| Lean modules | LeanOx 281ee2d | 212,552 | 2.210 / 2.315 | 1211 | 104.62 |
| Lean modules | slean 425d51c3d | 204,450 | 3.140 / 3.340 | 1937 | 96.83 |
| Init NDJSON | LeanOx 281ee2d | 59,979 | 1.500 / 1.530 | 856 | 61.83 |
| Init NDJSON | slean 425d51c3d | 58,547 | .700 / .700 | 721 | 21.49 |
| Init NDJSON | Gruszka 3e395ad | — | .580 / .580 | 473 | 24.70 |

Each accepted the input. The checkers report different declaration
counts, so compare time to check the input as a whole. On raw Init,
LeanOx retired 2.5 times as many instructions as Gruszka. This
remains the larger performance gap.

## 2026-12-15 · Batch bootstrap headers

Compared the previous `lean --deps` loop at ad35ea2 with
`lean --deps-json --stdin` on each newly discovered group of files.
Both use the pinned 4.36.0 toolchain. All 2,419 ordered lists and
10,523 import entries agreed in every round, including repeated names.
Four alternating pairs during the BVDecide source build took
92.694 / 94.380 s minimum / median for the original planner and
.820 / .882 s for the new one. This measures discovery only. A separate
run per version used 54 / 57 MB peak RSS. With Init external, six
alternating pairs on the 20-module collection example took .809 / .833
and .317 / .327 s respectively.

Checking the planned edges against the reference headers passed on
all 1,728 earlier module pairs. Sampled every fifteenth module for
six alternating pairs after warmup (116 modules, 10,978 declarations).
The same source build was running, so the timing spread is substantial.
The new comparison adds a check without a measurable instruction penalty.

| Domains | Old min / median s | With headers min / median s | Median billion instructions | Median peak MB |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2.87 / 3.725 | 2.64 / 3.145 | 13.502 → 13.508 | 90 → 91 |
| 8 | 1.20 / 1.455 | 1.25 / 1.370 | 19.112 → 19.045 | 339 → 331 |

## 2026-12-15 · Resume IR tasks on their owning domains

A deep continuation carries the handler captured at suspension.
Resuming it directly removes a redundant handler. Only one worker
can resume that continuation, so wake just that worker. The original
ad35ea2 runner crashed twice on the nested workload. For that row the
baseline resumes directly and still broadcasts. It passed twelve
stress runs. The final pool passed 48, each in a new process.

Used release builds of `ir_run --calls` on the same Probe files,
`LEANOX_MAX_DOMAINS=8` (seven pool workers), one warmup each and
six alternating pairs. The caller count is the runner's `-j`.
Mixed calls cycle through `tasks 0` to `tasks 47`. Each nested batch
calls `nestedSum 8` 21 times, spawning 206,640 tasks. All outputs
agreed. The run timer excludes linking and initialization. Wall time,
retired instructions and peak RSS cover the whole process.

| Work | Callers | Run min / median s | Median wall s | Median billion instructions | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1,000 mixed | 8 | 1.441 / 1.472 → 1.313 / 1.438 | 2.130 → 2.070 | 28.53 → 27.54 | 986 → 985 |
| 360 mixed | 1 | 1.372 / 1.461 → 1.316 / 1.376 | 2.895 → 2.780 | 47.08 → 46.44 | 755 → 756 |
| Nested, direct baseline | 8 | .792 / .801 → .733 / .755 | 1.455 → 1.395 | 18.47 → 18.14 | 892 → 891 |

The eight-caller mixed timings overlap. On the nested workload
all six pairs favored the new pool and the median involuntary context
switch count fell from 146,542 to 136,017.

### Inductive declarations after restoring family order

Compared ad35ea2 with 71915e0 using the same setup and four
alternating pairs of `inductiveAdds 8` batches. This exercises the
whole bridge, including pretty-printing the results. The change in
888ecfc corrects declaration order. Here the timings are near parity.

| Calls | Callers | Run min / median s | Median billion instructions | Median peak MB |
| ---: | ---: | ---: | ---: | ---: |
| 300 | 8 | .749 / .780 → .754 / .773 | 65.30 → 65.17 | 1106 → 1090 |
| 100 | 1 | 1.569 / 1.593 → 1.547 / 1.577 | 28.32 → 28.28 | 841 → 841 |

## 2026-12-15 · Read each public part once and share the IR index

Linking accounted for over half a second even with no calls. The old
loader mapped and decoded the same public root separately for exports
and initializers. It also hashed every declaration name into two tables
and put a third table behind a program-wide mutex for decoded bodies.
Reading the public root once alone reduced the eight-domain instruction
median from 10.44 to 8.65 billion. The final version stores the owning
module and its decoder once per image. An entry stores its address
and an atomic reference to the first successful decode.

Compared release f0cae08 with the final loader. Each row has one
warmup per build and six alternating pairs. For linking, ran
`ir_run -j N -I PROBE -I LIB --calls EMPTY` on the same built Probe
tree and installed Lean 4.36 library with an empty file. For the
frontend, used Front.compile on the installed HashMap.Basic source
with installed imports. Every run matched Lean's messages and all
94 declarations including proofs. Times below are link time for
the empty batch and whole-process wall time for HashMap. Instructions
and peak resident memory cover the whole process in both cases.

| Work | Domains | Before min / median s | After min / median s | Median billion instructions | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Link | 8 | .526 / .543 | .402 / .411 | 10.43 → 7.85 | 751 → 721 |
| Link | 1 | 1.256 / 1.267 | .968 / .982 | 10.47 → 7.86 | 686 → 642 |
| Std.Data.HashMap.Basic | 8 | 5.570 / 5.775 | 5.340 / 5.530 | 84.82 → 82.52 | 1169 → 1124 |

All six pairs favored the new loader in each row. Median paired
before/after ratios for time were 1.317, 1.296 and 1.032 respectively,
and 1.330, 1.331 and 1.028 for instructions. The median paired ratio
for HashMap execution alone was 1.001. Separate one-domain empty
batches with `OCAMLRUNPARAM=v=0x1000` reported 97.75 → 73.27 million
allocated words, including 93.45 → 69.86 million minor words.

The inspector now resolves references into earlier parts through the
same checked reader. Tested the reader on ordinary kernel workloads
with `LEANOX_CACHE=off tools/ab.sh`. Five pairs checking Lean on eight
domains took 2.259 / 2.318 → 2.271 / 2.289 s. Three pairs checking Init
on one took 4.912 / 4.941 → 4.808 / 4.829 s. Median paired ratios for
time and instructions were 1.008 and .998 for Lean and 1.023 and
1.000 for Init. Treat kernel performance as unchanged.

Also tried representing frame operands as `int or_null` directly.
Eight-caller timings changed direction between runs during the Grind
build. Single-caller instruction counts were flat on both mapBench
and frameCalls. Dropped that change.

## 2026-12-15 · Publish task results once and combine lock retries

On 200 calls to `contended 8` with eight callers the old monitor woke
64,026 sleepers. Of those, 48,044 woke behind another waiter on the
same release. Selecting just one on *each* unlock still queued work
faster than workers could resume. In six alternating pairs on the
larger contention workload that version took 1.317 / 1.373 s against
1.229 / 1.267 s before. Dropped it.

The exclusive lock now keeps a retry pending until a waiter retests
under the guard. This alone helped contention, but on the mixed task
test it took 1.277 s median against 1.244 s. Ten longer pairs with
1,550 calls gave 1.986 against 1.954 s. The final version also replaces
the mutex, callback list, status and outcome of each task cell with
one atomic state. A callback receives the published result directly.

Compared release 2597df1 with the combined change. Used
`LEANOX_MAX_DOMAINS=8` (seven pool workers), `OCAMLRUNPARAM=v=0x1000`,
the same compiled probes and library, one warmup and six alternating
pairs per row. Repeated the eight-caller mixed row with eight pairs
because a Dune build overlapped its first run. The table uses the
quiet repeat. All outputs matched. The caller count is `ir_run -j`.
Run time excludes linking and initialization. Wall, retired instructions,
peak resident memory and sampled GC allocation include them.

| Calls | Callers | Run min / median s | Median wall s | Billion instructions | Peak MB | Million allocated words |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,080 contended | 8 | 1.283 / 1.308 → .561 / .572 | 1.765 → 1.035 | 29.14 → 22.87 | 844 → 795 | 171.5 → 149.9 |
| 360 contended | 1 | .841 / .947 → .487 / .501 | 2.015 → 1.590 | 17.27 → 13.32 | 707 → 693 | 138.4 → 121.9 |
| 1,000 mixed | 8 | 1.259 / 1.377 → 1.134 / 1.177 | 1.845 → 1.665 | 25.26 → 23.91 | 945 → 944 | 153.0 → 152.6 |
| 360 mixed | 1 | 1.296 / 1.311 → 1.120 / 1.188 | 2.410 → 2.260 | 34.77 → 33.08 | 719 → 717 | 148.1 → 147.7 |
| 21 nested | 8 | .701 / .748 → .704 / .755 | 1.230 → 1.210 | 15.17 → 15.00 | 855 → 839 | 86.5 → 88.3 |

For `--calls`, repeat `contended 8` (96 tasks adding their index eight
times, total 36,480), cycle through `tasks 0` to `tasks 47`, or repeat
`nestedSum 8`. The contention and mixed rows improved in every pair.
The nested case split three pairs each way, with a median paired
before/after ratio of 1.0005. Its allocation samples overlap. These
measure the IR runtime. They say nothing about kernel throughput.

With the 303a2f4 release runner used for the Lean.Elab bootstrap,
repeated the nested test at twice the batch size after the build
finished. Six alternating pairs of 42 calls gave 1.421 / 1.484 →
1.373 / 1.454 s of execution and 1.995 → 1.950 s median wall time.
Median peak RSS was 969 → 926 MB, estimated allocation 138.0 → 138.7
million words and retired instructions 22.80 → 22.11 billion.
The time ranges still overlap.

## Delaying closed arithmetic during conversion

For a closed addition and its wrapper, unfolding the wrapper first
lets conversion compare the shared arguments directly. At a5acc01,
chains of 4 and 256 additions allocated 5 and 257 extra evaluator
values. Both now need zero. The wrapper proofs in Wrapped.lean also
pass when the power is too large to evaluate under the test limit.

Uncached interleaved runs against a5acc01, minimum and median seconds
and median peak MB, with old results first.

| Root | Domains | Pairs | Old s | New s | Old MB | New MB |
|---|---:|---:|---:|---:|---:|---:|
| Lean | 8 | 6 | 2.4949 / 2.5774 | 2.5164 / 2.5995 | 1203.3 | 1200.8 |
| Init | 1 | 4 | 5.2981 / 5.3933 | 5.3240 / 5.3652 | 306.1 | 306.3 |

Median paired old/new wall ratios were 0.998 and 1.004 respectively.
Instruction ratios were 0.998 and 0.997. These runs show no clear
overall speedup. The benefit is avoiding unnecessary evaluation.

## 2026-12-15 · Resolve simultaneous assignments once

On one domain the instrumented interpreter ran 13,593,675 jumps with
21,325,272 arguments in 207,730,273 steps while compiling
`Std.Data.HashMap.Basic` (including work on task machines). The previous
interpreter allocated an array at every nonempty jump. The new resolver
orders the copies and turns cycles into swaps. The execution loop has
no operand buffer. An initial polymorphic plan left float array checks
in the hot loop. The final plan accepts only an IR frame and jumps
directly to the shared body.

Compared release d6c6830 with the final interpreter on the development
Mac. Paused new source-build submissions and let running jobs finish.
One warmup per build and six alternating pairs. The map workload uses
`Probe.mapBench` at 100000 on one domain and 64000 through 64007 on
eight. Map times are execution only. The frontend row runs Front.compile
with installed imports, excluding link and initialization. Instructions
and peak resident MB cover the process. Each map run reproduced the
result and step count. All frontend runs matched the 94 declarations
from stock Lean, including proofs.

| Work | Domains | Before min / median s | After min / median s | Median billion instructions | Median peak MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Map | 1 | .577 / .583 | .545 / .550 | 14.44 → 14.00 | 702.5 → 702.8 |
| Map | 8 | .480 / .504 | .458 / .506 | 38.27 → 36.20 | 925.7 → 928.2 |
| HashMap.Basic | 8 | 4.396 / 4.464 | 4.225 / 4.294 | 82.09 → 78.54 | 1123.9 → 1129.7 |

Whole-process min / median seconds were 1.630 / 1.640 → 1.600 / 1.620,
.940 / .975 → .890 / .970 and 5.330 / 5.410 → 5.150 / 5.270
respectively. The many-domain map time is within noise. The frontend
gained 3.8% during execution, with a 0.5% increase in median peak RSS.

Separate one-domain builds printed Gc.quick_stat at exit. The map
benchmark used 143.138 → 139.661 million minor words. Two frontend
runs used 996.97–998.82 → 964.56–969.13 million, including startup.
The frontend may schedule slightly different work across runs.

### 2026-12-15 · Keep the typed IR dispatch loop

Of 207.7 million interpreter steps on Std.Data.HashMap.Basic, 138.6
million were bindings and 44.2 million were branches. Two experiments
compiled instructions to tail-calling OCaml closures during resolution.
The first added 58 MB peak RSS on an eight-domain frontend pilot.
Fusing expression evaluation with its destination also increased memory.
Two alternating pairs after warmup gave 1124 / 1126 → 1195 / 1195 MB
minimum / median peak RSS and 963 / 966 → 981 / 981 million minor words.
All 94 declarations matched including proofs. Concurrent source builds
made timing inconclusive (5.50 / 10.08 → 8.66 / 13.61 seconds).
Discard both designs. A future experiment should first reduce storage
per resolved instruction.

### 2026-12-16 · Sharing domains across compiler processes

slean 3e5a66683 bounds concurrent Lake jobs using LEAN_NUM_THREADS.
Our bootstrap already bounds processes, but each process can run its
own parallel linker and task pool. Test whether dividing the ten hardware
threads across four concurrent jobs helps. Compile Init.System.Promise,
Lean.CompactedRegion, Lean.InternalExceptionId and Init.Data.Char.Order
against installed dependencies, with LEANOX_MAX_DOMAINS set per process.
All 88 declarations matched the stock source build after each batch.

Three alternating pairs after warmup on the M1 Max. Minimum / median
time covers a whole batch. Instructions and peak RSS sum per-process
measurements, so the RSS sum is an upper bound on simultaneous use.

| Cap per job | Seconds | Billion instructions | Sum of peak MB |
| ---: | ---: | ---: | ---: |
| 10 | 8.267 / 10.466 | 117.597 / 129.164 | 3760 / 3797 |
| 2 | 10.308 / 11.792 | 92.713 / 92.993 | 3408 / 3408 |

The two-domain cap saved work and memory but lost elapsed time.
The clean bootstrap and toolchain checks ran concurrently. These timings
support keeping the current default until a quieter comparison includes
heavy modules. Sharing immutable compiler state across jobs would also
avoid repeating link work, which a cap alone cannot do.

## 2026-12-16 · Discarded saved compiler index

Compared the 37706b7 runtime with a temporary 51 MB serialized index of
IR names, declaration addresses and assembled tables. Each launch checked
the file stamps and reopened the compiler images in parallel. On Lean
4.36.0 at eight domains with one warmup and alternating pairs, including
initialization and execution, excluding index creation, min/median seconds
and median peak RSS in decimal MB were

| Work | Pairs | Direct | Saved | Direct MB | Saved MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Empty calls | 4 | 0.46/0.48 | 0.22/0.24 | 718 | 294 |
| Init.System.Promise | 5 | 1.81/1.83 | 1.75/1.78 | 967 | 816 |
| Std.Data.HashMap.Basic | 3 | 5.07/5.15 | 5.10/5.16 | 1128 | 995 |

All 28 and 94 declarations respectively matched stock Lean on every run.
For HashMap the median link fell from 446 to 243 ms but initialization
rose from 448 to 581 ms and execution from 4.252 to 4.319 s. A smaller
index rebuilding the tables on launch took 5.27 s versus 5.18 s.
The memory reduction is interesting, but the elapsed times do not
justify a second loading path and a new trusted file format.

## 2026-12-16 · Split due alarms from the timer queue

Compared 72f0a3f with Ir_loop and Ir_timer on macOS, Lean 4.36.0 and
release OxCaml. A call starts N one-shot 600,000 ms timers, calls next
on each, resets all, then stops all. The wait variant also schedules and
waits for a zero-delay timer between reset and stop. All calls in a batch
share one loop. The private probe and logs are in _build/bench/ir-timers.
The release runners loaded Init and Std/Internal/UV. One warmup preceded
nine alternating pairs, or 25 pairs for the small wait case. New source
build submissions were suspended during the comparison and resumed after.

Execution times below are minimum/median milliseconds excluding link and
initialization. Ratios are medians of the paired candidate/baseline runs.
Instructions cover the whole process.

| Domains | Calls × N | Wait | Before | After | Time ratio | Instruction ratio |
| ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 1 | 2 × 1024 | yes | 21/36 | 8/8 | .222 | .802 |
| 8 | 8 × 512 | yes | 313/363 | 46/58 | .174 | .472 |
| 8 | 48 × 1 | yes | 34/71 | 7/55 | .758 | .783 |
| 8 | 8 × 1024 | no | 646/695 | 45/48 | .069 | .152 |
| 8 | 200 × 1 | no | 13/15 | 12/13 | .867 | .993 |

For 8 × 1024, median whole-process wall time fell from 770 to 110 ms
and peak RSS from 145.5 to 142.5 MB. Removing the repeated scans under
the event-loop lock is the main change. The effect is workload specific.
Short waits sometimes cause the dropped-promise collector to run. The
small wait timings moved in both directions in early runs, so treat
the final 25 pairs as a check for regressions, not a stable speedup.

A separate OCaml harness armed, reset and stopped 1024 timers on each
domain. It sampled Gc.quick_stat across a full collection with the
worker pool still alive, counting minor plus major minus promoted words.
In seven alternating pairs, minimum/median allocation in decimal MB went
from 14.36/19.99 to 2.62/2.62 at one domain and from 2491/2933 to
27.65/27.79 at eight. The old loop rebuilt its map on every wakeup,
so actual allocations depended heavily on the number of wakeups.

TCP control on eight domains. Five pairs of eight concurrent socket
probes gave 143/247 to 222/234 ms, paired time and instruction ratios
1.021 and 1.036. After submissions resumed, using only Init and Std,
15 pairs gave 16/61 to 36/67 ms. Increasing the batch to 128 calls
gave 80/115 to 80/107 ms over ten pairs. A further 36 alternating
pairs of 128 calls with LEANOX_GC_TRACE=1 gave 79/119 to 68/120 ms,
paired ratios .987 and 1.023. Each run triggered one full collection
for dropped promises. There is no clear TCP timing change.

## 2026-12-16 · Observe a result before monitoring its promise

Release runner against c580a85, cache off, bootstrap submissions paused,
one warmup per binary then nine alternating pairs unless stated. Both
runners traced drop detection. TCP uses the sockets probe on loopback.
Timer waits are 5 to 9 ms. Both workloads run 16 calls per domain and
compare stdout and IR steps. Times below are minimum/median execution
milliseconds. Ratios are medians of paired new/old values. RSS is
median peak decimal MB for the whole process.

| workload | domains | before | after | run ratio | instruction ratio | RSS before → after |
|---|---:|---:|---:|---:|---:|---:|
| TCP | 1 | 35/37 | 15/16 | .432 | .739 | 109 → 110 |
| TCP | 8 | 117/164 | 26/29 | .179 | .225 | 192 → 194 |
| timer waits | 8 | 143/149 | 124/124 | .844 | .509 | 188 → 192 |
| 4096 timers plus waits | 8 | 27/87 | 24/28 | .322 | .179 | 148 → 145 |
| 8192 timers without waits | 8 | 46/49 | 43/48 | .980 | .984 | 149 → 150 |
| 48 timers plus waits | 8 | 6/68 | 5/9 | .101 | .183 | 149 → 144 |
| ordinary dropped promises | 8 | 204/707 | 267/454 | .642 | .513 | 192 → 190 |

Each batch arms, resets and stops long timers. The wait variant also
waits for an immediate timer before stopping each group. The 4096 case
uses eight groups of 512 and 21 pairs. Watching every cancellation in
the first version cost 83 → 111 ms median over nine pairs. Requiring
an observed result removes that work. These timer and TCP workloads
requested zero collections in the final version. TCP wall time on eight
domains went from 290 to 140 ms median. In the first comparison against
the same baseline it was 200 to 140 ms, execution 88 to 28 ms. The
baseline varies with collection cost.

Ordinary drops remain noisy. One batch with three full collections took
6.073 s on the new runner. At one domain 16 calls took 9 → 10 ms
median with unchanged paired instruction count. No speedup claimed.
Five alternating pairs with Gc.quick_stat at exit on one domain gave
minimum/median allocated decimal MB (minor plus major minus promoted)
of 152.047/152.059 → 150.279/150.281 for TCP, 143.139/143.141 →
141.862/141.862 for timer waits and 145.828/145.839 → 145.842/145.843
for ordinary drops. These include loading the runner's inputs.

## 2026-12-16 · DNS control after sharing IP conversion

The new interface query uses the same IP constructor as DNS. Checked
blockingQueries against 88b6d71, four calls per domain with identical
results and step counts. Seven alternating pairs alongside the bootstrap
and other builds gave paired execution ratios 1.375 and 1.048 on one
and eight domains. Repeated with new bootstrap submissions paused and
existing jobs drained, one warmup then 21 alternating pairs.

| domains | execution ms min/median | paired time | paired instructions | peak RSS MB min/median |
|---|---:|---:|---:|---:|
| 1 | 38/43 → 36/44 | 1.000 | 1.001 | 106.5/106.6 → 106.7/106.8 |
| 8 | 75/95 → 68/87 | .937 | 1.000 | 179.0/188.9 → 172.3/187.2 |

The timing regression did not repeat. The new bindings add about
0.2 MB to the runner. No DNS speedup claimed.

## 2026-12-16 · Frontend control for process roots

Compared the release runner with 6132df4 on Init.System.Promise.
The frontend explicitly retains snapshots. The new runner honors
that request and keeps a list entry per retained root. New bootstrap
submissions were paused and existing jobs drained. One warmup per
binary, five alternating pairs, cache off. Each output matched all
28 declarations. Times and peak decimal MB are minima and medians.

| domains | execution s | wall s | RSS MB | paired time | paired instructions |
|---|---:|---:|---:|---:|---:|
| 1 | .908/.930 → .906/.921 | 2.45/2.48 → 2.42/2.47 | 946/962 → 944/953 | 1.003 | .991 |
| 8 | .904/.929 → .911/.933 | 1.84/1.85 → 1.84/1.86 | 952/967 → 963/969 | 1.012 | .995 |

No clear timing change. This measures one compilation per process.
Graphs explicitly retained across multiple compilations will accumulate.

## 2026-12-16 · Initialization with plugin support

Compiled Init.System.Promise with the release runner against d3c7dcf.
No plugins configured. New bootstrap submissions paused, existing jobs
drained, cache off, one warmup and five alternating pairs per domain
count. All 28 declarations matched on every run. Times and peak
decimal MB are minima and medians.

| domains | execution s | wall s | RSS MB | paired time | paired instructions |
|---|---:|---:|---:|---:|---:|
| 1 | .909/.927 → .910/.932 | 2.44/2.44 → 2.42/2.46 | 954/957 → 953/962 | 1.007 | .995 |
| 8 | .910/.924 → .925/.932 | 1.81/1.82 → 1.82/1.85 | 956/965 → 966/975 | 1.013 | 1.006 |

The eight-domain paired wall and RSS ratios were 1.006 and 1.010.
The small increases are within the variation of earlier runs of the
same module. The measurement cannot exclude a small regression.

## 2026-12-16 · Longest remaining import chain first

The clean d6c6830 build took 8353 s on eight workers, including pauses
for benchmarking. Replayed the exact 33-root graph in import discovery
order with the recorded times for both compilers. Each job has a fixed
duration, rounded to tenths. Simultaneous completions release their
dependents together. The old executor took ready jobs in FIFO order.
The new priority uses source bytes plus the mean size of the pending
sources (11813 bytes here) for startup. The observed times enter only
the simulation clock. They are unavailable to the scheduler.

| workers | FIFO seconds | priority seconds |
|---:|---:|---:|
| 1 | 55652.7 | 55652.7 |
| 4 | 14339.4 | 14108.9 |
| 8 | 8282.1 | 7416.4 |
| 12 | 6775.6 | 5969.3 |
| 16 | 6257.8 | 5917.6 |
| 24 | 5982.2 | 5914.8 |

The eight-worker estimate is 10.5%. With only the LeanOx timings it
is 10.3%. Simulating the complete queue took 7.2/7.6 → 16.1/16.8 ms
minimum/median over ten runs. Real contention and pauses depend on order,
so a second full build is needed to measure the actual effect.

Live control on 3d7121d with installed Init and eight workers. Used
Std.Do.Internal and eight independent roots from Std.Data, Std.Http
and Std.Internal.UV. All 12 modules and 150 declarations matched on
each run. Four alternating pairs in fresh directories alongside the
first-stage verification gave 10.74/11.03 → 10.16/10.34 s wall time
minimum/median. The median paired ratio was .945. One pair was slower
(11.12 → 12.52 s). The driver instruction ratio was .995 and peak RSS
ratio 1.003. These counters do not sum the compiler subprocesses.

## 2026-12-16 · Keep linear IR case selection

Across the pinned IR, 386,466 of 411,027 cases have explicit tags
0 and 1 in order. On Std.Data.HashMap.Basic the 44.2 million branches
took 71.9 million tag comparisons. Tested compiling consecutive arms
to a base and a direct table, with an integer map for sparse tags.

Six alternating pairs after warmup against 6ec44e8 with the bootstrap
queues drained. Times are minimum / median run seconds. Ratios are
medians of the paired candidate / baseline measurements.

| Work | Domains | Linear | Indexed | Run ratio | Instructions ratio | Peak RSS ratio |
|---|---:|---:|---:|---:|---:|---:|
| mapBench 100000 | 1 | .529 / .546 | .533 / .544 | .995 | .998 | 1.000 |
| mapBench 64000–64007 | 8 | .466 / .526 | .472 / .504 | .960 | 1.002 | 1.001 |
| Std.Data.HashMap.Basic | 8 | 4.213 / 4.282 | 4.245 / 4.310 | .992 | 1.007 | .999 |

Map outputs and steps matched. Every module matched all 94 declarations
including proofs. In two separate single-domain pairs, sampled allocation
(minor plus major minus promoted) stayed at 143.855 million words for
mapBench and fell from 975.133 to 972.928 million for the frontend.
Instrumented frontend time rose from 4.256 / 4.262 to 4.570 / 4.623 s.
The small allocation saving and mixed timings do not justify maintaining
two representations. Removed the experiment and kept the branch tests.

## 2026-12-16 · IR binding profile

A temporary build counted resolved expressions by kind and successor
with atomic counters on entry to Let and Tail. Ran Front.compile with
one domain on Std.Data.HashMap.Basic including initialization and nested
calls. All 94 declarations matched Lean. Instrumentation and concurrent
bootstrap work make this a frequency profile only.

Of 143,773,249 bindings, 78,757,240 (54.8%) led directly to another
binding, 13,969,996 led to a dead slot clear and 51,046,013 to other
instructions. There were also 13,703,219 tail expressions. Field reads
accounted for 33,888,741 bindings, binary primitives 29,156,655 and
literals 25,558,476. A loop over consecutive bindings could avoid at
most 78.8 million trips through general instruction dispatch. Preserve
the exact fuel check at each instruction, exceptions and slot lifetimes.
No individual expression kind covers a majority of bindings.

## 2026-12-16 · Consecutive IR bindings

Tried a tail loop over Let and Clear, returning the next instruction
to the main dispatcher. Passed the machine and frame explicitly after
the first local version reserved 40 bytes per entry for its closure.
The explicit version still called the loop at every dispatch, including
when no binding followed. On ARM64 the compiler emitted another jump
table for the loop. Removed the experiment.

Six alternating pairs against 6acf8d8 with a warmup and both bootstrap
queues drained. Times are minimum / median execution seconds. Ratios
are median pairwise candidate / baseline readings for the whole process
except the run column.

| Work | Domains | Original | Separate loop | Run | Instructions | Peak RSS |
|---|---:|---:|---:|---:|---:|---:|
| mapBench 100000 | 1 | .534 / .538 | .538 / .548 | 1.012 | 1.006 | 1.000 |
| mapBench 64000–64007 | 8 | .457 / .490 | .451 / .474 | 1.026 | 1.009 | 1.003 |
| Std.Data.HashMap.Basic | 8 | 4.187 / 4.247 | 4.310 / 4.404 | 1.025 | 1.020 | 1.000 |

Map outputs and step counts matched. Every frontend run matched all 94
declarations and proofs. In two separate one-domain pairs the median
allocation sample in millions of words (minor + major − promoted) was
143.855 → 143.855 for mapBench and 973.918 → 974.920 for the frontend.

## 2026-12-16 · Event loop configuration on Unix

Measured the default path against the 6acf8d8 release runner (unchanged
in 0f7ccd9). Each caller repeatedly creates a zero-delay one-shot timer
and waits on its promise before creating the next one. All calls observed
every timer. The first implementation built a six-word callback on every
wait. Building it only for configured waits still moved a temporary
descriptor list from local storage to the heap, costing three words per
poll. Giving the callback and descriptor lists local mode restored local
allocation, also visible in the generated ARM64 code.

Seven alternating pairs after warmup with both bootstrap queues drained.
Minimum / median execution seconds. Ratios are medians of paired new /
old readings. Wall, instructions and RSS cover the entire process.

| Callers | Timers per caller | Original | Configurable | Run | Wall | Instructions | Peak RSS |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 12000 | .089 / .094 | .089 / .091 | .969 | 1.000 | 1.003 | .999 |
| 8 | 3000 | .085 / .088 | .083 / .086 | .988 | 1.000 | 1.000 | 1.043 |

Three separate pairs sampled allocation at exit. Median millions of
words (minor + major − promoted) were 11.753 → 11.753 with one caller
and 4.500 → 4.485 with eight. The latter samples omit retired workers.
Eight-caller peak RSS varied substantially. The paired ratio was .966
in those instrumented pairs and .939 over sixteen more uninstrumented
pairs alongside the builds. Neither a consistent memory change nor a
wall-time speedup is established. Enabling either option explicitly
adds the corresponding clock or signal-mask operations.

## 2026-12-16 · Tail calls and parallel assignment

A one-domain counter build on Std.Data.HashMap.Basic recorded frame
transfers for already resolved direct calls during initialization and
execution. All 94 declarations and proofs matched. Words include the
array header for each nonempty frame. These are allocation counts,
not live memory or a prediction of time saved.

| Direct calls | Transfers | Frame words |
|---|---:|---:|
| Ordinary | 16,627,197 | 177,434,350 |
| Tail to the same function | 4,896,509 | 58,400,670 |
| Tail to another function with equal frame size | 394,188 | 2,402,355 |
| Tail to a smaller frame | 1,042,707 | 9,052,360 |
| Tail to a larger frame | 3,067,427 | 41,290,500 |

104 of the direct self calls read a source below its destination.
Writing the arguments in order can destroy a value that a later
argument needs. Both variants used the join move planner for self calls.
The old frame has exactly the required size. For other tail calls
the target layout can be unresolved, and keeping a larger frame
would change retention.

Release comparison against 426782e after the bootstrap queue drained.
One warmup and six alternating pairs per workload. Each domain uses
the listed input plus its zero-based index. Time columns give minimum /
median execution seconds. Ratios are medians of candidate / baseline
within each pair. Instructions and RSS include link and initialization.

| Work | Domains | Fresh | Reused | Run ratio | Wall ratio | Instruction ratio | RSS ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| frameCalls 3000000 | 1 | .281 / .282 | .245 / .245 | .869 | .974 | .953 | .994 |
| frameCalls 3000000 | 8 | .348 / .366 | .308 / .322 | .879 | .941 | .895 | .997 |
| mapBench 100000 | 1 | .535 / .538 | .544 / .554 | 1.032 | .997 | 1.003 | 1.000 |
| mapBench 64000 | 8 | .448 / .483 | .465 / .503 | 1.042 | 1.005 | 1.006 | .991 |
| Std.Data.HashMap.Basic | 8 | 4.195 / 4.250 | 4.165 / 4.216 | .997 | .988 | .982 | .999 |

Always reusing the frame reduced single-domain allocation samples from
143.855 to 132.825 million words on mapBench, and from 975.645 to
916.027 million on the frontend. But updates slowed down. Eight pairs
starting in the opposite order confirmed the map regression. Execution
was .532 / .542 → .542 / .550 on one domain and .450 / .475 →
.472 / .495 on eight. A long-lived frame can survive collection and
subsequently incur the cost of recording writes into an older object.

A second variant copied the parameters to a fresh frame after promotion,
reusing only young frames. Same protocol, with a new baseline sample.

| Work | Domains | Fresh | Young only | Run ratio | Wall ratio | Instruction ratio | RSS ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| frameCalls 3000000 | 1 | .280 / .281 | .249 / .249 | .886 | .981 | .960 | .994 |
| frameCalls 3000000 | 8 | .320 / .327 | .287 / .294 | .893 | .961 | .901 | 1.002 |
| mapBench 100000 | 1 | .528 / .534 | .517 / .534 | .987 | 1.006 | 1.005 | 1.000 |
| mapBench 64000 | 8 | .453 / .476 | .434 / .489 | 1.006 | 1.016 | .994 | 1.015 |
| Std.Data.HashMap.Basic | 8 | 4.212 / 4.234 | 4.164 / 4.213 | .995 | 1.000 | .992 | .999 |

Single-domain allocation samples fell from 143.855 to 132.827 million
words on mapBench and 973.386 to 916.612 million on the frontend.
The last bootstrap worker finished near warmup. Removing the first
eight-domain map pair raised the paired execution ratio to 1.040.
Neither variant demonstrated a reliable frontend win while preserving
map performance. Keep fresh frames and the regression tests.

## 2026-12-16 · Ordinary direct calls by entry instruction

A one-domain counter build based on 0f7ccd9 classified already resolved
non-tail calls by the callee's first instruction. Two runs including
initialization matched all 94 declarations of Std.Data.HashMap.Basic.
Counts from the first run include array headers for nonempty frames.

| First instruction | Calls | Allocated frame words |
|---|---:|---:|
| Return | 222,098 | 456,701 |
| Tail call | 553,141 | 2,292,854 |
| Let immediately returning the new variable | 118,344 | 446,113 |
| Case | 4,797,511 | 57,372,566 |
| Other | 10,920,299 | 116,581,960 |

The first three rows together account for 1.80% of these words.
Even eliminating their frames entirely would save about 0.33% of
the frontend's total allocation. The second run differed by fewer
than 2,000 frame words overall. No entry shortcut was added. The
largest individual allocator was Lean.Name.quickCmpImpl at 9.11
million words.

A second scratch build walked each called body backwards. At a case
it took the union of live inputs, at a jump the arguments plus the
join's free variables. It counted every function and join parameter,
every destination even when unused, and kept values live through
explicit clears. For each ordinary direct call, the difference between
frame size and peak live slots estimates what perfect packing could
save. Two more runs matched all 94 declarations. The gaps were
79,769,657 and 79,762,473 words, about 45% of ordinary direct frames
or 8.2% of total allocation. This ignores constraints on consecutive
join parameters and the cost of analysis. A smaller frame may also
drop a reference sooner. Preserve observable finalizer and promise
behavior before measuring a candidate.

## 2026-12-16 · Reusing explicitly cleared slots

A release experiment based on 1407e00 recycled slots after Dec and Del
within each immutable branch scope. Parameter blocks stayed contiguous.
An enclosing join protected its captured slots. The experiment also
removed released variables from the scope, a stricter restriction than
the installed IR checker enforces. Two alternating pairs after warmup
ran alongside the second stage. Each frontend run matched all 94
declarations. Times give minimum / median execution seconds. Ratios are
paired medians, with RSS and instructions for the entire process.

| Work | Domains | Current | Reuse | Run ratio | Wall ratio | Instruction ratio | RSS ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| mapBench 100000 | 1 | .742 / 1.015 | .774 / 1.018 | 1.150 | 1.027 | .994 | 1.000 |
| mapBench 64000 | 8 | 1.631 / 1.643 | 1.922 / 2.123 | 1.292 | 1.165 | 1.307 | .996 |
| Std.Data.HashMap.Basic | 1 | 8.604 / 9.604 | 7.715 / 7.873 | .827 | .851 | .974 | 1.002 |

The busy machine makes these times inconclusive. Single-domain median
allocation dropped from 143.855 to 143.255 million words on the map
and from 970.872 to 964.017 million on the frontend. Explicit releases
alone recovered less than 1% of total allocation. Discard this version.
An analysis of implicit last uses would have to preserve observable
drop points, including values held through a jump.

## 2026-12-16 · Recursive verified bindings

Compared the pre-existing Access.lean and its eight contracts with the
1407e00 compiler and the recursive boundary, during the bootstrap.
Every run compared both generated files byte for byte. The policy
fixture and quota module also matched. Existing compiled clients
therefore run identical code. One warmup and twelve alternating pairs,
then forty pairs on eight domains with the first order reversed.
Times in milliseconds give minimum / median. Ratios are paired medians.
Instructions and peak RSS cover the whole compiler process.

| Domains | Pairs | Generation before | Generation after | Wall before | Wall after | Generation ratio | Wall ratio | Instruction ratio | RSS ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 12 | .4 / .4 | .4 / .4 | 40 / 40 | 40 / 40 | 1.000 | 1.000 | 1.001 | 1.000 |
| 8 | 12 | 2.1 / 5.6 | 1.7 / 3.95 | 50 / 60 | 40 / 60 | .895 | 1.000 | 1.267 | .977 |
| 8 | 40 | 1.8 / 6.45 | 3.2 / 7.0 | 40 / 50 | 40 / 50 | .880 | 1.000 | 1.051 | .992 |

Wall time was flat at the available resolution. The instruction increase
on eight domains shrank on repetition, but remains uncertain. These
short concurrent runs cannot establish a compiler speedup or rule out
a small regression. New recursive values require a traversal in each
direction, including repeated conversion of shared children.

## 2026-12-16 · Mutual families and shared entry schemas

Compared ad980bc with the mutual-family emitter on the five access
entries, including the recursive Rule. The initial family traversal
allocated 128,768 bytes per binding generation versus 122,976 before.
It rediscovered fields of the same named types through several entries.
A request-local table now shares the schema for each closed name,
including its siblings. The final version allocated 105,248 bytes
per generation, down 14.4%.

The isolated release probe compiled both versions of Entry_schema,
Boundary_types and Binding_codegen into one binary. Both used the same
already elaborated Access environment and a stand-in for global names.
Outputs agreed. Each parallel task ran 750 discoveries and emissions,
measuring its own allocated bytes. One warmup and 16 alternating pairs
ran alongside the bootstrap. Times are minimum / median seconds per
batch. Ratios are medians within pairs.

| Concurrent tasks | ad980bc | Shared families | Ratio |
|---|---:|---:|---:|
| 1 | .02750 / .02809 | .02137 / .02168 | .776 |
| 8 | .13837 / .19538 | .10906 / .16600 | .805 |

Separately ran the full compiler with the Access proof contracts
for 24 alternating pairs after warmup. Both generated files matched
byte for byte on every comparison. Times below are milliseconds.
Instructions and RSS cover the whole process.

| Domains | Generation before | Generation after | Wall before | Wall after | Generation ratio | Wall ratio | Instruction ratio | RSS ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | .6 / .6 | .5 / .6 | 40 / 50 | 40 / 50 | 1.000 | 1.000 | 1.000 | 1.003 |
| 8 | 3.6 / 8.6 | 4.1 / 7.95 | 40 / 60 | 40 / 60 | .837 | 1.000 | .942 | .978 |

The reduction applies to binding generation. End-to-end wall time
was unchanged at this resolution. Eight independent callers in the
probe exercise a different workload from parallel compilation of
one small file. No runtime speedup is claimed for generated code.

## 2026-12-16 · Type arguments and closed conversions

A first working generic emitter constructed conversions at each call.
The final one creates closed applications once in the generated module.
Both generated the same generic interface. The existing access client
uses 6c94dd4 as its baseline. Its interface stayed identical and only
the conversion for Option Nat moved out of the function.

OxCaml -O3 clients ran 12 alternating pairs after warmup alongside the
second stage. The generic iteration combined two Nat trees, annotated
a Bool tree, swapped the tagged fields and wrapped a group. The access
iteration checked an approved optional ticket. Times are minimum /
median seconds. Ratios are paired medians. Instruction counts and peak
RSS include process startup. Caller counts are domains, with the listed
number of iterations per caller.

| Work | Callers | Iterations | Before | Shared | Time ratio | Instruction ratio | RSS ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| Generic | 1 | 500,000 | .199 / .206 | .063 / .064 | .317 | .369 | .992 |
| Generic | 8 | 125,000 | .310 / .805 | .104 / .131 | .157 | .188 | .995 |
| Access | 1 | 2,500,000 | .090 / .091 | .090 / .091 | .999 | 1.000 | 1.003 |
| Access | 8 | 500,000 | .131 / .152 | .110 / .143 | .826 | .885 | 1.001 |

Generic allocation per four-call iteration fell from 2,856 to 992 bytes
on both runs. Access used 272 bytes per call either way. Parallel
timings were noisy on the busy host. The generic comparison measures
the cost of per-call setup in the prototype. The previous release did
not support these functions.

Repeating the isolated Access probe above, the initial extension
raised allocation from 105,248 to 108,728 bytes per generated module.
Sharing one checker within each closed entry batch reduced it to
93,864. In 16 alternating pairs, one-task time fell from .02125 / .02182
to .02082 / .02120 s (paired ratio .976), eight-task time from
.10633 / .16644 to .10774 / .14117 s (.784).

The full Access compile with generation and proof contracts took
40 / 50 ms on one domain for both versions and 40 / 60 to 50 / 60 ms
on eight over 24 alternating pairs. Paired wall ratios were 1.000 on
both. Paired instruction ratios were 1.000 and .957, RSS ratios .996
and 1.022. The existing interface matched on every comparison. No
end-to-end compiler speedup is established.

## 2026-12-16 · Polymorphic exports

The first prototype built an input and an output converter for the
same open tree. The final emitter builds one per invocation, in the
scope of that call's abstract type tags. An OxCaml -O3 client duplicated
a leaf containing a reference and checked physical identity on both
children. The existing Access ticket client compares 367303a to the
new runtime. The bootstrap remained active throughout. Each row gives
minimum / median seconds over 12 alternating pairs after warmup.
Ratios are paired medians. Instructions and peak RSS include startup.

| Client | Domains | Calls per domain | Before | After | Time ratio | Instruction ratio | RSS ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| Duplicate | 1 | 400,000 | .02675 / .02801 | .02027 / .02087 | .741 | .754 | .9966 |
| Duplicate | 8 | 80,000 | .01897 / .02693 | .01872 / .02457 | .906 | .663 | .9983 |
| Access | 1 | 2,500,000 | .09189 / .09299 | .09197 / .09351 | 1.011 | 1.000 | 1.000 |
| Access | 8 | 500,000 | .08333 / .15851 | .06337 / .16222 | .938 | .981 | 1.000 |

Allocation per duplicate fell from 568 to 440 bytes. Access remained
at 272 bytes per call with the same interface. These short runs
establish no clear change for Access. The previous release had no
polymorphic exports, so the first two rows compare prototypes.

The isolated Access binding probe initially allocated 97,112 bytes
against 93,864 before. Processing argument types once and reusing
constructor and record names brought it to 91,568 bytes. Over 16
alternating pairs of 750 generations per task, one task took
.02089 / .02244 → .01942 / .02032 seconds (paired ratio .907).
Eight took .11750 / .14214 → .12164 / .13633 (.983).

The initial 24 full compiler pairs had equal median wall times.
After generator cleanup, 40 pairs in reverse starting order gave
40 / 45 → 40 / 50 ms on one domain and 40 / 65 → 40 / 70 ms on
eight. The paired wall ratios were both 1.000. Instruction ratios
were 1.001 and .911 and RSS ratios 1.002 and .996. The Access output
was identical across cleanup. Wall time at this resolution is too
noisy for a compiler speedup claim.

## Function arguments and returned closures (2026-12-16)

Compared with da954d8 on Access during the second bootstrap.
Over 16 alternating pairs of 750 binding generations per task, the
generator still allocated 91,568 bytes per generation. Minimum and
median seconds on one task were .01954 / .02086 before and
.01953 / .02041 after (median paired ratio .985). On eight tasks
they were .08564 / .16104 and .09211 / .14895 (.933).

In 24 compiler pairs the interface was unchanged. Minimum and median
wall times in ms went from 40 / 45 to 40 / 50 on one domain and
40 / 60 to 40 / 50 on eight. Both paired wall ratios were 1.000.
Paired instruction ratios were 1.000 and 1.028, RSS 1.001 and .994.

The eight-domain Access ticket probe gave opposite paired time
ratios in 12 pairs (.936) and 32 reverse-start pairs (1.119).
The longer run gave these minimum and median seconds.

| Domains | Calls per domain | Before | After | Bytes per call, both |
| --- | --- | --- | --- | --- |
| 1 | 2,500,000 | .08982 / .09027 | .08994 / .09024 | 272 |
| 8 | 500,000 | .04041 / .05947 | .04012 / .06579 | 272 |

Paired RSS ratios were 1.000 on both. Checked the machine code to
investigate the variation. The entire linked probes' text sections
matched byte for byte (`otool -t` excluding the filename). OxCaml
eliminated the unused function converter. This comparison covers
existing clients. The previous compiler rejected callbacks.

## Initializer reachability (2026-12-16)

slean 891f5ee26 generates Rust initializers for 52 more Init modules,
including computed constants. The LeanOx evaluator runs explicit
initialization actions at startup and computes nullary bodies on first
use. To measure what eager compilation would include, run
`tools/ir_reach.exe --constants "$(lean --print-libdir)" 8 Init`
from the release build tree. Calls and partial applications both count.
Counts are distinct names in a static graph, not execution frequencies.

| Roots | Actions | Additional constants | Reached | Open |
| --- | ---: | ---: | ---: | ---: |
| Init | 1 | 0 | 56 | 0 |
| Init with constants | 1 | 20,440 | 22,862 | 0 |
| Lean | 5,173 | 0 | 181,458 | 0 |
| Lean and runFrontend | 5,173 | 0 | 185,716 | 1 |
| Lean and runFrontend with constants | 5,173 | 173,502 | 257,858 | 1 |

The eager graph includes unused private constants. Its size argues
for profiling which constants actually run before expanding AOT code.
The Rust change selected modules. These figures cover the entire import
closure and do not measure the size or speed of slean.

Four alternating pairs compared the default scan with 294f3e4 during
the second bootstrap. Times are minimum / median seconds. Ratios are
median paired new/old. The old substring heuristic found 39,775 roots
and 195,233 reachable names. The new scan starts at 5,174 roots, uses
the evaluator's lazy linker and counts callers in the same traversal.
Both found only Lean.Dynlib.Symbol.runAsInit open. The measurements
include the change of roots and precede the final missing-import guard.

| Domains | Before | After | Time | Instructions | Peak RSS |
| ---: | --- | --- | ---: | ---: | ---: |
| 1 | 8.40 / 10.395 | 3.70 / 4.725 | .449 | .350 | .820 |
| 8 | 6.53 / 7.595 | 2.60 / 2.805 | .404 | .398 | .829 |

Nine alternating pairs of `ir_run --init Lean --calls /dev/null`
checked the effect of sharing the traversal. Both initialized 2,419
modules and stored 618 values. At one domain the initialization phase
went from .603 / .659 to .518 / .709 s (paired .968). At eight it went
from .534 / .718 to .512 / .633 (.937). Whole-process instruction
ratios were .998 and .985, RSS 1.000 and .999. The machine was busy,
including some overlap between comparisons. No runtime speedup claim.

## Which lazy constants actually run (2026-12-16)

Instrumented a separate release build of 69832a7. Count each successful
nullary computation on a machine and deduplicate names across machines.
Measure fuel and elapsed time from before resolution through return,
charging nested computations only to their outermost constant on that
machine. Stored initializer values and cache hits do not count. Each
source ran in a fresh process with installed imports and eight domains.
The source rows exclude startup from steps, evaluations and time. The
unique column includes startup so it can be compared with eager roots.

| Phase | Unique through phase | Evaluations | Constant steps | All steps | Summed constant seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| Lean startup | 31,966 | 31,966 | 901,358 | 12,617,450 | .135 |
| Std.Data.HashMap.Basic | 43,537 | 23,277 | 241,252 | 219,622,501 | .130 |
| Lean.Elab.Tactic.Induction | 47,161 | 29,240 | 330,095 | 2,067,804,416 | .106 |

The timings include instrumentation, scheduling and GC. Worker intervals
can overlap. Both source builds matched all 94 and 235 reference
declarations respectively. Constant work is concentrated in startup.
After startup constants accounted for .110% and .016% of interpreter
steps. The numbers give little reason to generate every lazy constant
ahead of time. Counted names can include the driver and dynamic IR.

The startup machine also referenced 3,719 pending targets. Tried deferring
the first decode of direct calls with bodies until invocation or arity
lookup, keeping the extern signatures for resolution. Over five alternating
pairs on eight domains, initialization took .655 / .714 → .665 / .765 s
(minimum / median, paired ratio 1.168). Four pairs on one gave
.570 / .597 → .578 / .702 (1.135). Three HashMap pairs on eight gave
8.81 / 8.90 → 9.29 / 9.30 wall seconds (1.049). Instructions and RSS
fell only 1.8% and 1.5%. Dropped the experiment.

## Transfer saturated closures into frames (2026-12-16)

The old application path built a list of the new arguments, copied the
captured list onto it and then copied both into the parameter slots.
A resolved saturated application now fills those slots directly.
The first experiment made direct calls use the same general binder.
It added 2.1% more instructions to one-domain direct recursion. Kept
the direct arity check and shared the two copy operations instead.

Compared release 69832a7 against the revised transfer using the
`benchClosure` loop in Probe.Calls and a direct tail recursion rotating
three arguments. Built both probes in one small module linked with
Init.Prelude. Each process runs one call per domain with n plus the
domain index. Answers and step counts agreed. Times are the interpreter
phase, excluding linking and initialization. Process instructions and
peak RSS include both. One warmup and ten alternating pairs during
the second bootstrap gave these minimum / median seconds and median
paired ratios.

| Call | Domains | n | Before | After | Time | Instructions | RSS |
| --- | ---: | ---: | --- | --- | ---: | ---: | ---: |
| Direct | 1 | 1,800,000 | .168 / .171 | .161 / .167 | .977 | 1.000 | .999 |
| Closure | 1 | 900,000 | .244 / .258 | .228 / .238 | .961 | .988 | 1.000 |
| Direct | 8 | 350,000 | .066 / .076 | .058 / .077 | 1.048 | .998 | 1.017 |
| Closure | 8 | 350,000 | .201 / .337 | .199 / .248 | .859 | .866 | .999 |

With `OCAMLRUNPARAM=v=0x1000`, one-domain allocated words fell
from 34.336 to 24.270 million for the closure loop and stayed at
17.959 million for direct recursion. A reverse-start run of 15 pairs
with larger inputs gave eight-domain time ratios of 1.054 for direct
recursion and .704 for closures. These runs overlapped other tests.

Five alternating pairs compiling Std.Data.HashMap.Basic on eight
domains matched all 94 declarations every time. Minimum / median run
seconds went from 6.819 / 8.149 to 5.143 / 7.122. Paired ratios were
1.001 for run time, .992 for wall time, 1.032 for instructions and
1.002 for RSS. No full compiler speedup established.

A longer eight-domain repeat (32 alternating pairs) gave .162 / .227
→ .195 / .237 for direct calls (n=1,050,000, ratio 1.076) and
.245 / .411 → .186 / .317 for closures (n=400,000, ratio .786).
To investigate the apparent direct slowdown, randomized the order of
three runners in each of 40 rounds with n=650,000. The third was a
byte-for-byte copy of the baseline. Minimum / median times were
.110 / .155 for the baseline, .114 / .145 for the candidate and
.111 / .146 for the copy. Paired candidate/baseline and copy/baseline
ratios were .932 and .936. Pooling the 97 eight-domain direct pairs
across sizes gave 1.009 with the candidate faster in 48 pairs. The
57 closure pairs gave .768 with 47 faster. These are noisy concurrent
runs. There is no clear direct change. Only the closure test gives
evidence of a speedup.

Forcing the compiler to inline the direct transfer gave a paired
eight-domain direct time ratio of 1.070 in 12 pairs. Five HashMap
pairs gave 7.97 / 8.64 → 7.89 / 9.08 s wall time (paired .969).
There was no consistent gain to justify forcing inlining.

## Shell tokenization (2026-12-16)

Compared the Run.lean from e984c5a and the shared option table with
the same release IR runner. One warmup and six alternating pairs
during the second bootstrap. With `-q -Dpp.universes=true --root=.
--short-version` all outputs matched the pinned compiler. Minimum /
median wall time was 1.66 / 1.72 → 1.64 / 1.805 s on one domain
(paired 1.006) and 1.15 / 1.285 → 1.21 / 1.385 on eight (1.053).
These times include linking and executing all Lean startup actions.

To isolate parsing, a scratch entry repeated the same first three
options followed by `--run Test.lean λ`, checking the run bit and
remaining arguments each iteration. Run time excludes startup.
Instructions and RSS cover the process. Ratios are paired new/old.

| Domains | Parses per call | Before min / median s | After min / median s | Time | Instructions | RSS |
| ---: | ---: | --- | --- | ---: | ---: | ---: |
| 1 | 25,000 | 1.394 / 1.400 | 1.360 / 1.380 | .983 | .986 | 1.000 |
| 8 | 5,000 | .637 / .806 | .478 / .578 | .720 | .805 | .999 |

One-domain allocation fell from 346.52 to 344.26 million words.
Interpreter steps per parse fell from about 3,450 to 3,318 on both
workloads. Concurrent timings vary too much to infer a command-line
speedup from these measurements.

## Parallel comparison of executable IR (2026-12-16)

Compared the two trees in the isolated 2,591-module toolchain build
with `compare_modules --ir` during second-stage validation. All 420,772
decoded declarations across 2,588 IR companions matched. LeanChecker,
LeanExport and Leanc have no separate companion. The existing logical
comparison still runs on all modules.

Three alternating pairs took 4.40 / 4.46 s on one domain and
1.31 / 1.65 s on eight (minimum / median). Median peak RSS rose
from 44 MB to 312 MB. One-domain allocation was 570.60 million words.
Each worker reads both module images and releases their decoded
declarations when the pair is complete. This measures only the added
comparison, which runs outside kernel replay.

## 2026-12-16 · A read-only index of IR declarations

Compared release runners against e7c2f95. The linker knows the number
of entries up front. A slot can point straight to an entry containing
its own name. OxCaml's non_float bound lets the abstract entry type
appear in a nullable array. The builder keeps the first occurrence of
each name. The lookup and insertion paths share the same probe.

Linked the pinned Lean 4.36.0 library and Front with an empty calls
file. The compilation rows run Front.compile and include link, Lean
initialization and process exit. One warmup per binary, then alternating
pairs. Time is minimum / median seconds. Instructions and peak RSS are
whole-process medians in billions and decimal MB.

| Work | Domains | Pairs | Before | After | Instructions | Peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Link | 8 | 6 | .406 / .411 | .297 / .306 | 7.90 → 7.12 | 720 → 712 |
| Link | 1 | 4 | .996 / 1.002 | .922 / .931 | 7.87 → 7.47 | 641 → 637 |
| Init.System.Promise | 8 | 4 | 1.76 / 1.81 | 1.69 / 1.71 | 24.71 → 24.05 | 964 → 952 |
| Std.Data.HashMap.Basic | 8 | 3 | 5.12 / 5.15 | 5.09 / 5.16 | 78.06 → 77.77 | 1129 → 1119 |

Both modules matched stock Lean on every compilation (28 and 94
declarations). One-domain allocated words fell from 72.89 to 72.28
million. Initialization consumed part of the saving (.439 → .483 s
median for Promise and .448 → .482 s for HashMap). Treat the larger
module as even. A separate experiment skipping the logical constant
index when reading attributes saved instructions but moved median
eight-domain linking from .416 to .438 s over five pairs. Dropped it.

### Lake startup and configuration

Run `python3 -B tools/bench_lake.py 8 BEFORE AFTER` with release
ir_run executables, or give one path to compare one and eight domains.
Three alternating rounds check the version and setup-file output against
stock Lake. Each round clears the workspace cache, then repeats setup
and checks that the compiled configuration was reused. The module
has no imports requiring package builds. Each timing includes startup
and exit. Minimum / median seconds on eight link domains follow.

| Command | Stock | Before | After |
| --- | ---: | ---: | ---: |
| --version | .037 / .038 | .971 / .987 | .897 / .901 |
| Cached setup | .595 / .596 | 4.095 / 4.149 | 4.093 / 4.168 |
| Fresh setup | .666 / .669 | 4.810 / 4.836 | 4.748 / 4.761 |

Version and fresh setup improved in all three pairs.
The cached case is even. Both Lean configuration paths call
`Lake.importModulesUsingCache` with extension loading enabled.
That cache lives only for the duration of a single process.

A separate control replaced the Lean configuration with a TOML
package named demo and a Demo library. After one warmup, three
alternating runs of setup-file took .139 / .147 s stock,
1.056 / 1.062 s before and .992 / 1.009 s after. The roughly
three-second difference to cached Lean setup includes environment
loading, applying the compiled lakefile and reading its configuration.
Profile those operations separately before optimizing any one of them.

## 2026-12-16 · Keep compacted constructors mapped in primitive calls

An import of Init and Lake in a fresh interpreter reads 1,233 modules
and 124,130 constants. A two-second CPU sample during finalization
showed time in Ir_value.view, Lean_obj.is_host and allocation. Inlining
the host discriminator and splitting view moved median import time
from 3.070 to 3.038 s on eight link domains but from 1.259 to 1.302 s
without extensions on one. Dropped that experiment.

Instead, direct primitives use the existing leaf reader. A comparison
of two mapped names can now check identity and the stored hash before
reading either name's components. Inserting a constructor into an array
can retain the original object. No changes to kernel checking.

Release runners against 470d3a5, one warmup per binary followed by
alternating pairs. Times are minimum / median execution seconds,
excluding linking and initialization. Instructions (billions) and peak
RSS (decimal MB) are whole-process medians. The domain count for the
import rows refers to linking. The import itself is a single call.

| Work | Domains | Pairs | Before | After | Instructions | Peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Import with extensions | 8 | 4 | 3.012 / 3.029 | 2.846 / 2.867 | 47.65 → 45.61 | 1282 → 1261 |
| Import without extensions | 1 | 3 | 1.263 / 1.274 | 1.244 / 1.255 | 25.95 → 26.56 | 1023 → 1021 |
| mapBench 64000–64007 | 8 | 4 | .428 / .450 | .426 / .447 | 35.55 → 35.09 | 914 → 913 |
| mapBench 100000 | 1 | 4 | .519 / .525 | .511 / .516 | 13.44 → 13.41 | 693 → 693 |
| Std.Data.HashMap.Basic | 8 | 4 | 4.294 / 4.348 | 4.124 / 4.179 | 77.54 → 75.80 | 1120 → 1116 |

Import step counts stayed at 97,877,818 with extensions and 42,932,291
without. The eight-domain run with extensions improved in all four
pairs. Median read time was .465 → .464 s and finalization was
2.562 → 2.407 s. The smaller import and map workloads are near
parity. All 94 HashMap declarations matched on every run. Median
wall time including startup was 5.15 → 5.01 s.

A separate one-domain sample with extensions and
`OCAMLRUNPARAM=v=0x1000` reduced whole-process allocated words from
621.08 to 563.41 million. Three alternating Lake runs on eight link
domains, minimum / median seconds including startup, gave

| Command | Stock | Before | After |
| --- | ---: | ---: | ---: |
| --version | .036 / .038 | .906 / .906 | .893 / .906 |
| Cached setup | .596 / .604 | 4.079 / 4.102 | 3.933 / 3.944 |
| Fresh setup | .652 / .658 | 4.736 / 4.764 | 4.560 / 4.565 |

Both setup commands improved in all three pairs. One baseline fresh
setup took 5.904 s. The minima still differ by .175 s.

`make bench-lake-import JOBS=8` reads the actual imports of the
fixture's stock-compiled lakefile. Three alternating pairs using the
new interpreter gave the same module and constant counts as the
explicit Init and Lake probe. Minimum / median read and finalize times
were 459 / 462 and 777 / 802 ms without extension initialization,
457 / 468 and 2379 / 2394 ms with it. These phases exclude IR linking,
startup, application of the configuration's own declarations and
parsing the resulting package. The difference between the two
finalization medians estimates the cost of running the imported
extensions. It does not separate individual extension handlers.

In a separate process the same probe wrapped the 214 extension
callbacks already registered before import. It recorded elapsed time
around each original addImportedFn call, then printed the samples
after finalization. One run measured 473 ms for simpExtension,
346 ms for parserExtension and 341 ms for instanceExtension. All
three use Lean.ScopedEnvExtension.addImportedFn. Entries are processed
in order, and ofOLeanEntry receives the current accumulated state.
Measure the shared traversal and per-extension inserts separately
before attempting any parallelization.

## 2026-12-16 · Scoped import controls

One diagnostic profile on 308b7a8 with eight link domains measured
214 real callbacks and 71 controls using the same scoped traversal.
Times below are milliseconds. Controls run after finalization, with
warm code and data. They include a global counter, namespace grouping
and the upstream iteration, but omit the extension's own initial state,
entry conversions, global insertions and finalizer. Use them to choose
the next profiling target. Subtraction would give only an estimate.

| Extension | Global / total entries | Real | Control |
| --- | ---: | ---: | ---: |
| Simplifier | 13526 / 13527 | 470.42 | 10.60 |
| Parser | 44038 / 68697 | 377.36 | 104.45 |
| Instances | 7094 / 7165 | 296.35 | 6.67 |

The parser has 24,659 scoped entries. Its control still inserts those
into the scoped map. For simp and instances the shared traversal
accounts for little of the time. Both use discrimination trees.

A diagnostic replay of global insertions after import measured the
instance tree at 242/253/254 ms and the simp tree at 398/428/452 ms.
The respective name operations took 36/42/34 and 63/65/71 ms. These
three samples in one process isolate operations. They omit work such
as simp erasures and unfolding, so they cannot predict total savings.

## Frozen array extent and lock safety (2026-12-16)

Release binaries against 308b7a8, one warmup each, alternating order.
A nested lock helper made the compiled 100k case allocate 53.855M
words instead of 38.829M and raised the median from 338 to 359.5 ms.
One inlined buffer callback and unboxed results kept allocation at
38.829M. Eight pairs took 332/342 → 332/335.5 ms (minimum/median),
3.362 → 3.358B median instructions, 54.84 → 54.87 MB peak RSS.

Five pairs of interpreted mapBench 100k on one domain took 513/517 →
496/506 ms. Compiling Std.Data.HashMap.Basic on eight domains took
4170/4248 → 4096/4118 ms with 94 matching declarations. On eight
domains mapBench 64k varied more. Across 17 pairs the medians were
431 → 448 ms, median paired time +2.4%, 35.12 → 35.10B instructions
and 907 → 906 MB peak RSS.
Ten further pairs at 160k per domain took 882/954 → 915/962 ms
with 70.94 → 70.68B instructions. The smaller workload's slowdown
shrinks at scale. A small parallel timing cost remains possible.
Keep this for correctness and track the parallel case.

## Read the host discriminator from the block header (2026-12-16)

An eight-second CPU sample over repeated instance and simp tree
insertions put Lean_obj.is_host at the top of 369 stacks. Reading
field zero and inspecting its target was avoidable. The identity
word makes every small constructor a mixed block. The only ordinary
constructor blocks are wide, so the existing layout distinguishes
host values from constructors even at tag zero.

Compared to 5138a6e in release mode with one warmup per runner and
alternating order. Minimum/median seconds exclude linking and
initialization. Instruction counts in billions and peak RSS in
decimal MB are whole-process medians. Map runs use one call per
domain with consecutive inputs. The compiler compared all 94
declarations with stock Lean after every run.

| Work | Domains | Pairs | Before | After | Instructions | Peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| mapBench 100k | 1 | 5 | .497/.508 | .491/.497 | 13.39 → 13.09 | 693 → 693 |
| mapBench 64k | 8 | 5 | .407/.429 | .408/.410 | 34.99 → 33.94 | 926 → 909 |
| Std.Data.HashMap.Basic | 8 | 5 | 4.140/4.293 | 3.964/4.148 | 75.45 → 71.44 | 1115 → 1115 |
| Init + Lake, extensions | 8 | 4 | 2.812/2.826 | 2.665/2.682 | 45.83 → 42.93 | 1274 → 1264 |
| Init + Lake, core | 1 | 4 | 1.229/1.237 | 1.176/1.183 | 25.87 → 24.55 | 1025 → 1025 |

The import rows sum reading and finalization in each process. Only
linking uses the requested domain count. All runs reported 1,233
modules and 124,130 constants. With extensions the finalization
median alone dropped from 2369 to 2228 ms, without from 781 to
737 ms. Extension finalization was faster in all four pairs.

A separate single-domain import with extensions took 98,057,761 steps
on each runner and allocated 564.557 → 564.550 million words. An
instrumented runner counting the lengths plus headers of frame arrays
reported 131.98 million words (23.4%), including 126.71 million for
direct calls. Without extensions frames took 65.06 million words.
The largest increase by function was Array.insertIdx.loop at 8.76
million words. Each iteration except the last swaps neighbors. The
primitive currently takes the array family lock four times and
creates two versions. Measure a reversible swap under one lock.

## One reversible edit for Array.swap (2026-12-16)

Array.insertIdx pushes a value and moves it left with adjacent swaps.
Each swap used two reads, two writes and four lock acquisitions. The
inverse now records the two indices. In an early version each ordinary
store allocated callbacks before locking. On arm64 the initial nursery
reservation grew from 64 to 208 bytes. Moving the inlined edit inside
the buffer callback brought it down to 56 bytes. That version still
left one closure per store. In 24 compiled pairs the median went
from 338.5 to 340.5 ms. On mapBench 120k on eight domains the
median rose from .785 to .816 s. Dropped this version.

Inlining the two buffer callbacks removes those closures. The same
compiled 100k input returned 2729021. The eight pairs in the main
workspace took 331/338.5 → 328/332 ms, 3.359 → 3.289 billion median
instructions and 54.87 → 54.71 MB median peak RSS. Allocated words
fell from 38.829 to 33.283 million. The earlier compiled binary
predates the host check change. This benchmark uses Varray directly.

Release runners against 50ff1d1, alternating after one warmup apiece.
Minimum/median execution seconds, median whole-process instructions
in billions and peak RSS in decimal MB. The insertion probe keeps the
seed and the last two array versions and prints all three. The eight
calls start at 1400 and increment the input once per domain. Output
and step counts matched. Import timing covers reading and finalization
with only the link phase parallel, as above.

| Work | Domains | Pairs | Before | After | Instructions | Peak MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| insertions 2400 | 1 | 5 | .296/.297 | .244/.245 | 11.47 → 10.59 | 739 → 725 |
| insertions 1400 | 8 | 5 | .166/.206 | .159/.170 | 18.63 → 16.17 | 938 → 917 |
| mapBench 180k | 1 | 7 | .729/.737 | .722/.734 | 15.61 → 15.58 | 707 → 707 |
| mapBench 120k | 8 | 7 | .809/.822 | .786/.805 | 58.03 → 57.79 | 1058 → 1055 |
| Init + Lake, extensions | 8 | 4 | 2.683/2.715 | 2.565/2.593 | 43.08 → 41.39 | 1285 → 1242 |
| Init + Lake, core | 1 | 4 | 1.158/1.178 | 1.156/1.184 | 24.57 → 24.52 | 1029 → 1028 |
| Std.Data.HashMap.Basic | 8 | 4 | 4.050/4.245 | 3.936/3.943 | 71.33 → 71.26 | 1117 → 1116 |

Every compiler run matched all 94 declarations. The compiler's
instruction difference was small, so treat its wall time difference
with caution. Core import was within 6 ms at the median, faster
in three pairs and 29 ms slower in one. With extensions, import
improved in all four pairs. A single-domain run with extensions
used 520.25 million words, down from 564.55 million for the same
98,057,761 steps. The eight-domain insertion result is the median
of five pairs with overlapping ranges. Its median whole-process
instruction count fell 13%.

## Gather arguments in fresh IR frames (2026-12-16)

Used slean c6dc5e614's fast_kernel_own_terms source. Shorten both
lists to their first n elements and adjust each length claim. The
zero control keeps the options and omits both theorems. Run
Front.compile with eight domains, each time in a fresh process.
A separate diagnostic build timed Ir_kernel.add, including decoding
and insertion. These times can overlap other frontend work.

| n | Baseline run s | Allocated M words | Diagnostic run s | Two adds, ms |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 2.000 | 304.47 | | |
| 100 | 2.970 | 591.81 | 2.984 | 4.56 |
| 500 | 10.022 | 1698.04 | 10.097 | 9.38 |
| 1500 | 31.510 | 4458.64 | 28.505 | 20.34 |

Single runs, excluding linking and initialization. CPU sampling
overlapped the full baseline. Its time is unsuitable for a speedup
claim. The two kernel additions are small. The remaining time includes
parsing, elaboration, tasks and serialization. A separate build sampled
the executing function every 997 IR steps across machines. Subtracting
the empty control left 451,258 samples at n = 500. Name.quickCmpImpl
accounted for 4.3%, Expr.isAppOfArity 2.7% and a DiscrTree.getUnify
loop 2.5%. These are instruction frequencies, not CPU shares.

CPU samples showed array allocation, frame transfer and write
barriers. Resolved direct and saturated calls can gather arguments
during frame construction. Keep a fresh array even on tail calls
to preserve aliasing and the lifetime of captured values.

Release runners against c2f05d9 after one warmup each, alternating
order. Minimum/median execution seconds. Ratios are paired medians
for execution, whole-process retired instructions and peak RSS.
The compiler comparisons include declaration bodies.

| Work | Domains | Pairs | Before | After | Time | Instructions | RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| frameCalls 3M | 1 | 4 | .266/.266 | .239/.240 | .902 | .949 | 1.000 |
| mapBench 180k | 1 | 9 | .731/.742 | .694/.728 | .963 | .977 | 1.000 |
| mapBench 120k | 8 | 9 | .783/.833 | .734/.806 | .978 | .961 | 1.005 |
| Std.Data.HashMap.Basic | 8 | 4 | 3.963/3.977 | 3.714/3.781 | .951 | .934 | .998 |
| Two lists of 250 | 8 | 3 | 5.567/5.570 | 5.248/5.304 | .948 | .931 | 1.003 |
| mapBench 64k | 8 | 4 | .418/.424 | .379/.448 | 1.015 | .965 | 1.007 |
| Same, reverse starting order | 8 | 12 | .402/.4325 | .392/.4325 | .997 | .961 | .998 |

The shorter parallel map test gave mixed results. Across all sixteen
pairs, median wall time was .770 s on both builds. On one domain
mapBench 180k allocated 164.56 million words on both and frameCalls
110.90 million. All 94 HashMap.Basic declarations and both theorem
bodies matched stock Lean each time. The full 1,500-element case
also matched, taking 25.903 s in one new run with 4458.58 million
words allocated. The optimization reduces work per frame, leaving
the number and lifetime of frames unchanged.

## 2026-12-16 · Where the long list proofs spend time

Using the two 1,500-element theorems from slean c6dc5e614
(fast_kernel_own_terms), enable Lean.profiler in the Front.compile
options and display the totals after runFrontend. On eight domains
the first instrumented build ran in 26.794 s. Both bodies matched
stock Lean. The totals are exclusive of nested actions in one fiber.
They can overlap across workers and include time waiting for tasks.

| Category | Worker seconds |
| --- | ---: |
| Typeclass inference | 13.0 |
| Elaboration | 12.0 |
| Attribute application | 3.56 |
| Import | 1.19 |
| Parsing | .280 |
| .olean serialization | .201 |
| Type checking | .044 |

A loop summing 0 through 99,999 with each term wrapped in disabled
profileitIO used 4,300,020 interpreter steps with the old stub at
8a108d0, 5,600,020 with an option lookup per call, and 4,300,033
with one lookup per distinct run of identical options. The three
processes allocated 85.54, 88.85 and 85.55 million words. In a
one-domain frontend run on two lists of 100, allocations varied
from 588.62 to 591.95 million words on the same baseline. The
cached version allocated 592.02 million.

With profiling disabled, the two 250-element lists on eight domains
gave 5.243/5.647 s before and 5.291/5.436 s after (minimum/median,
four interleaved pairs after warmup). Median peak RSS was 1102/1100
MB and instructions 75.65/75.41 billion. Other tests were running
during the first two pairs. Both proofs matched every time. The
timings do not establish a speedup.

With the other tests finished, Std.Data.HashMap.Basic on eight
domains took 3.768/3.811 s before and 3.759/3.803 s after (three
interleaved pairs after warmup). Median instructions were 66.79/66.87
billion and peak RSS 1116/1118 MB. All 94 declarations matched stock
Lean on every run. Differences were within run-to-run variation.

## 2026-12-16 · Closure targets on the executing machine

On the 1,500-element list pair, setting profiler.threshold to zero
gave 24,004 individual typeclass reports, all OfNat. Their median
was .505 ms and the 95th percentile .706 ms. Stock Lean's
`-Dtrace.Meta.synthInstance.cache=true` showed 24,003 new searches
and just one hit, for OfNat Nat 1500. Of the queries, 21,004 still
had a metavariable in the type position. Repeated printed types
do not imply that the local context or assignments match. Both
theorems matched stock Lean with profiling enabled. On the final
build, passing the same trace option to runFrontend on eight domains
reproduced all 24,004 lines in order, including metavariable names.
Both theorem bodies matched in this run too.

The next experiment measured the general higher-order call path.
A last-target cache saved 12% of instructions with one repeated
closure but cost 2% on one domain when two targets alternated.
Two slots moved the problem to three targets. With three rotating
functions the eight-domain median rose from .132 to .165 s.
Specializing the machine table with Hashtbl.Make(String) alone took
.126 vs .128 s for one target on eight domains. Keep one reference
per site, initialized once, and use that table for every other name.

Release dbc711a vs this change. Seven alternating pairs after
warmup, minimum/median interpreter seconds, median whole-process
instructions in billions. The repeated loop uses benchClosure in
Probe.Calls. The two-target loop swaps step and scale on every
iteration. The three-target loop rotates step, scale and a function
adding the captured number and the index to the accumulator. Each
domain starts with n plus its index. Answers and step counts matched.

| Targets | Domains | n | Before | After | Instructions before / after |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1,600,000 | .351/.353 | .318/.319 | 5.219 / 4.587 |
| 1 | 8 | 550,000 | .139/.143 | .128/.133 | 14.311 / 12.580 |
| 2 | 8 | 450,000 | .103/.120 | .099/.110 | 11.200 / 10.196 |
| 3 | 1 | 1,300,000 | .289/.290 | .276/.277 | 4.009 / 3.696 |
| 3 | 8 | 450,000 | .104/.105 | .099/.100 | 11.053 / 10.187 |

At those one-domain sizes the repeated loop allocated 40.29 → 37.04
million words and the three-target loop 32.64 → 30.58 million.
Median peak RSS was within 0.1 MB across all five comparisons.
On eight domains, three pairs of two 250-element lists took
5.298/5.388 → 5.243/5.251 s with median RSS 1117 → 1110 MB and
74.33 → 73.71 billion instructions. Both theorem bodies matched
every time. The frontend effect is small relative to timing noise.

## 2026-12-16 · Dispatch expressions inside the binding loop

Sampled the two 1,500-element declarations with eight domains, no
tracing, starting four seconds into the run. In 16 seconds of macOS
sampling at 1 ms, Ir_eval.run and expr were the two busiest CPU
symbols with 3,186 and 2,314 top-of-stack samples. caml_modify had
742, caml_alloc_with_reserved 589 and leanox_gather 495. The two
theorems matched stock Lean.

A separate diagnostic runner counted instructions while each machine
was inside a typeclass inference action. Both proofs matched again.
These counts describe activity on those machines and can include
other work during a suspended action. No counters remain in the build.

| Work across 24,004 searches | Millions |
| --- | ---: |
| IR steps | 594.60 |
| Bindings | 358.80 |
| Tail expressions | 32.49 |
| Branches | 118.87 |
| Direct calls to resolved code | 68.70 |
| Slots in those fresh frames | 728.51 |
| Arguments transferred into them | 205.04 |
| Primitive calls, one to three operands | 100.34 |
| Object field reads | 84.96 |
| Literal values | 68.84 |

Inlining expr at Let keeps the typed interpreter and shares its source
with tail dispatch. Inlining the leaf reader as well increased retired
instructions on the eight-domain map workload by 4.8% and slowed
its median from .726 to .816 s. Dropped that experiment.

Release eb596f4 vs inlining at Let only. One warmup, alternating
pairs, minimum/median execution seconds. Whole-process instruction
counts are medians in billions. Results and step counts agreed for
the loops. Both frontend workloads matched stock Lean including
declaration bodies on each run.

| Work | Domains | Pairs | Before | After | Instructions before / after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Rotate three arguments 2.5M | 1 | 5 | .200/.201 | .188/.189 | 2.657 / 2.487 |
| benchClosure 1.6M | 1 | 5 | .318/.319 | .309/.309 | 4.587 / 4.368 |
| benchClosure 550k | 8 | 5 | .113/.115 | .109/.111 | 12.568 / 11.966 |
| mapBench 120k | 8 | 4 | .775/.814 | .751/.799 | 55.611 / 53.927 |
| Std.Data.HashMap.Basic | 8 | 4 | 3.707/3.729 | 3.655/3.715 | 66.151 / 63.141 |
| Two lists of 250 | 8 | 4 | 5.192/5.243 | 5.150/5.198 | 74.208 / 70.998 |

Median RSS differed by at most 2 MB. The full pair of 1,500-element
theorems took 25.729 and 25.527 s in single allocation runs, using
4,440.70 and 4,440.37 million words. Both matched. The instruction
savings are clearer than the change in frontend wall time.

## 2026-12-16 · Measure immediate use of a binding

On the two 250-element list proofs, a diagnostic build counted
175.89 million bindings. The next instruction read the result in
at least 98.23 million cases (jumps excluded). A branch read
28.69 million and a return 8.73 million. Of 29.75 million immediate
binary operand uses, 17.00 million took a literal from the binding.
These are upper bounds for removing stores because later instructions
can still read the same slot.

Tried forwarding a result directly to its return or sole branch use.
The resolver counted uses and the interpreter charged the second
step after evaluating the expression. Three alternating pairs after
warmup against df500bd, eight domains. Minimum/median seconds for
the two lists were 5.173/5.189 → 5.212/5.278. Median instructions
rose 70.71 → 72.80 billion and peak RSS 1103 → 1125 MB. Inlining
the extra paths gave 5.170/5.179 → 5.593/5.601 and 71.42 → 76.87
billion instructions. Discarded both.

Retried int or_null operands with the newer frame allocator. Five
pairs gave .131 s on both builds for benchClosure 550k on eight
domains. Three list pairs with optional slots gave 5.173/5.176 →
5.124/5.153 s. One-domain allocation was 1001.05 → 1000.15 million
words. The eight-domain mapBench 120k median fell .821 → .772 s
over four pairs but only .767 → .760 in a seven-pair repeat with
identical median wall time and slightly more instructions. All proof
bodies and map outputs agreed. Keep Ir.arg and the stronger tests.

## 2026-12-16 · Concurrent child launches during environment updates

Compared with df500bd in fresh processes after warmup. Eight domains
each launched and waited for `true` 100 through 107 times, 828 children
in total. There were no setters in this benchmark. Holding the environment
lock across launch raised run time from 262/275 to 389/398 ms (minimum
and median over four alternating pairs). Dropped that version.

Registering concurrent launches gave 248/268 ms against 233/264 ms over
eight alternating pairs. Median whole-process time was 595 vs 600 ms,
instructions 8.836 vs 8.802 billion and RSS 719 vs 716 MB. Five more
pairs on the final build gave 250/274 vs 243/279 ms. The median difference
changed sign. On one domain with 180 children the result was 239/248 vs
240/246 ms, both 1.205 s end to end and 639 MB. A separate one-domain
allocation check measured 71,696,306 vs 71,689,896 words including startup.

## 2026-12-16 · Compile the common frontend functions

A temporary build of 57d29fd counted fuel-consuming instructions per
function on each machine, then summed across machines including startup.
The two 250-element lists executed 285,214,561 steps in 51,961 functions.
Std.Data.HashMap.Basic executed 232,228,431 steps in 61,091 functions.
The top ten shared four functions. Name.quickCmpImpl led both profiles
at 4.29% and 7.08%. The top 500 shared 246 functions accounting for
65.09% and 51.67% of steps. Their sorted intersection is checked in as
`tools/aot/frontend.txt` for the pinned Lean library.

Simply compiling those bodies still sent every primitive call through
the machine with a name lookup and allocated argument list. A pilot on
the list pair retired 75.95 billion instructions against 71.24 billion.
Reusing the interpreter's direct primitive resolution brought this down
to 54.06 billion. Generate 59 OxCaml units with `make ir-frontend`.
The executable grew from 8.61 MB to 14.25 MB. Code generation and the
one-time build are excluded from the measurements.

Release runners, eight domains, one warmup per binary then three
alternating pairs in fresh processes. Execution excludes link and init.
Wall time includes both. Times are minimum/median seconds, instructions
and peak RSS are whole-process medians. Each output was compared by
declaration with stock Lean (2 and 94 declarations, zero differences).

| Input | Runner | Execution | Wall | Billion instructions | MB RSS |
|---|---|---|---|---:|---:|
| Lists | interpreter | 5.126/5.175 | 5.960/5.980 | 71.24 | 1105 |
| Lists | selected | 3.892/3.894 | 4.560/4.560 | 54.06 | 1097 |
| HashMap | interpreter | 3.700/3.702 | 4.480/4.490 | 64.00 | 1115 |
| HashMap | selected | 3.077/3.136 | 3.800/3.810 | 53.47 | 1108 |

Separate GC measurements on the list pair showed 1,001 to 846 million
allocated words on both one and eight domains. These are training inputs.
Compiled bodies bypass fuel, so comparing step counts across binaries
would exaggerate the saving.

Held-out check with the same selection and the Make-built executable,
one warmup and two alternating pairs on eight domains. For
Lean.Elab.Tactic.Decide execution fell from 7.599/7.644 to 6.281/6.312 s,
wall from 8.350/8.390 to 6.990/7.035 s, median instructions from 112.95
to 93.88 billion and median RSS from 1305 to 1288 MB. All 29
declarations matched stock Lean on every run.

## 2026-12-16 · Check the selected IR and charge for compiled work

On eight domains the held-out Lean.Elab.Tactic.Induction matched
stock Lean on all 235 declarations. One pair after warmup with the
original runner took 33.25 s interpreted and 28.49 s compiled. A build
ran during part of that pair. The new runner checks bodies and callee
interfaces at link time and charges fuel before each instruction.
With those checks, a fresh pair took 35.17 vs 31.45 s (35.99 vs 32.23
end to end). Warmup was 32.93 vs 27.88 s. The instruction counts were
more stable, 442 vs 368 billion in both pairs with checks. Peak RSS
was 1741 vs 1792 MB in the measured pair and 1785 vs 1774 MB in warmup.
Treat the timing and RSS differences as provisional.

Two alternating rounds after warmup on the 250-element lists, eight
domains. All outputs agreed with stock Lean.

| Runner | Execution min/median s | Wall min/median s | Median billion instructions | Median RSS MB |
|---|---:|---:|---:|---:|
| Interpreter | 5.164/5.169 | 5.910/5.915 | 71.24 | 1109 |
| Original compiled | 3.878/3.907 | 4.560/4.615 | 54.33 | 1093 |
| Checked compiled | 4.037/4.042 | 4.730/4.765 | 56.55 | 1106 |

The new semantics cost 3.5% in median execution versus unchecked
code and retain a 22% saving versus interpretation. A separate GC
run measured 998 vs 846 million allocated words for interpreted vs
checked. The executable grew from 14.25 to 16.28 MB.

## 2026-12-16 · Reuse compiled frontend units across source builds

The former Make recipe created a fresh Dune source directory every
time. The new `make ir-frontend JOBS=4` generates the same 246 functions
in 59 units under Dune's build directory. With the generator and runtime
already built, first compilation took 62.62 s. Two consecutive rebuilds
took 0.84 s each including relinking the Lean input and installing the
executable. All 62 .cmx files retained their inodes and mtimes. These
measurements cover consecutive builds with the checked profile enabled.

One pair on the 20-module Std.Data.HashSet.Basic and Std.Data.TreeSet.Basic
closure using the installed Init. Two compiler processes, each with the
usual domain pool. Run the checked frontend first and the interpreter
second. Each reads its own dependencies. Checks include stock compilation,
messages, import order, 3,183 logical declarations, 4,142 IR declarations
and the StdSets client. Neither timing includes building the runner or
the separate kernel replay.

| Runner | Module loop | Whole driver | Sampled group RSS | Largest process |
|---|---:|---:|---:|---:|
| Checked frontend | 122 s | 124.64 s | 3.80 GiB | 2.63 GiB |
| Interpreter | 147 s | 149.28 s | 4.04 GiB | 2.68 GiB |

Sampled process-group RSS with ps about every 150 ms. Shared pages
can be counted more than once and brief peaks can be missed. Treat
this as a pilot. Three DTreeMap modules (Balancing, Operations, Queries)
accounted for 111 of 173 summed LeanOx compiler seconds in the checked
build. These are useful targets for the next profile.

`make std-collections AOT=1 JOBS=1` used the new Dune path and took
192 s in the module loop versus 122 s above with two processes.
Both allow parallel work inside a process. The whole Make invocation
took 199.64 s including the warm runner build and kernel replay.
Its sampled peak group RSS was 2.62 GiB. Both roots replayed with
zero errors at one domain and again on the two-process outputs with
eight domains. A subsequent ordinary `make build` removed the optional
units, leaving the published `_build/ir_frontend.exe` intact.

## 2026-12-16 · Profile the long tree-map builds

Reused the temporary step-counting interpreter from the frontend
selection experiment with the pinned library. Counts include startup
and all machines. The comparator matched 356 declarations in
Std.Data.DTreeMap.Internal.Balancing, 745 in Operations and 29 in
Lean.Elab.Tactic.Decide.

Rank unselected functions by the smaller of their two shares in
Balancing and Operations. The first ten include the DependsOn traversal,
its visited-set operations and CheckAssignmentQuick. Columns show the
fraction of all interpreted steps covered by the existing selection
and two possible additions, each excluding the existing 246.

| Module | Steps | Existing | Next ten | Next fifty |
|---|---:|---:|---:|---:|
| Balancing | 4,432,023,529 | 58.54% | 7.24% | 15.03% |
| Operations | 3,041,363,028 | 55.07% | 5.78% | 12.55% |
| Decide | 472,075,025 | 48.03% | 0.05% | 5.41% |
| Two lists | 285,214,561 | 65.09% | 0.10% | 2.51% |
| HashMap.Basic | 232,228,431 | 51.67% | 0.12% | 3.14% |

Kept the selection unchanged. A second diagnostic counted calls through
the general extern adapter on f8597fb. Balancing made 117.63 million
such calls including 45.71 million Expr.data, 18.76 million getObjTagNat,
17.46 million Bool.toUInt64 and 7.10 million Expr.mkAppData. The two
lists made 7.00 million general calls, HashMap.Basic 5.49 million and
Decide 8.43 million. String operations accounted for 1.49, 1.85 and
2.53 million of these respectively. These counts suggest a common
opportunity in direct primitive calls across the workloads.

### Dispatch strings, bytes and expression metadata directly

Compared with f8597fb in release mode on eight domains, one warmup and
two rounds in alternating order. All declarations matched stock Lean.
Minimum/median execution excludes linking and initialization, instructions
and RSS are whole-process medians. The AOT selection stayed fixed.

| Work | Before s | Direct s | Billion instructions before / direct | MB RSS before / direct |
|---|---:|---:|---:|---:|
| Lists, interpreter | 5.181/5.193 | 4.982/5.194 | 71.35 / 69.18 | 1106 / 1103 |
| Lists, compiled | 4.017/4.027 | 3.900/3.901 | 57.07 / 53.42 | 1100 / 1087 |
| HashMap.Basic, compiled | 3.144/3.171 | 3.058/3.075 | 53.60 / 52.28 | 1114 / 1111 |

Interpreter timings were noisy with essentially unchanged medians.
Both compiled runs on each input took less time than either baseline.

Single-domain list runs with GC reporting used 1,000.26 to 920.39
million allocated words in the interpreter and 844.50 to 769.87
million in the compiled runner. These figures include startup.

A separate eight-domain pair with GC reporting on Balancing matched
all 356 declarations. Execution fell from 44.945 to 41.052 s, retired
instructions from 957.33 to 907.41 billion, and allocated words from
13.15 to 12.00 billion. Peak RSS rose from 2871 to 2892 MB. This
larger workload had only one pair, so the elapsed times are indicative.

### Allocate a visited table only for recursive expression comparisons

A diagnostic build counted 8,219,023 comparisons on Balancing. Identity
settled 2,941,420, different hashes 3,421,377, different constructors
122 and leaves 1,135,524. The remaining 720,580 (8.8%) needed descent.
Only 129,255 comparisons reused a pair, but omitting the table can
make comparison exponential on shared terms. Keep it local to the
recursive case. The root never needs an identity key.

Compared release builds against c526ec6 with counting disabled. Three
interleaved pairs after warmup on the two 250-element list proofs,
eight domains. Execution times are minimum/median, peak RSS is the
median in decimal MB. Both declarations matched stock Lean each time.

| Runner | Before s | After s | Peak RSS before / after |
|---|---:|---:|---:|
| Interpreter | 5.060/5.060 | 5.043/5.053 | 1100 / 1092 |
| Compiled | 3.849/3.898 | 3.870/3.873 | 1095 / 1093 |

The times are within noise. Separate single-domain runs including
startup allocated 921.17 to 908.73 million words in the interpreter
and 769.45 to 757.51 million in the compiled runner.

Three compiled Balancing pairs with GC reporting on eight domains
ran in AB, BA, AB order. All six outputs matched stock Lean on all
356 declarations.

| Runner | Min / median / max s | Median billion words | Median peak MB | Median billion instructions |
|---|---:|---:|---:|---:|
| c526ec6 | 41.503 / 43.962 / 51.023 | 11.984 | 2799 | 914.12 |
| Deferred table | 42.615 / 43.387 / 51.836 | 11.800 | 2791 | 930.84 |

Allocated words fell by 1.5% and every pair saved at least 182 million
words. Execution time and instructions moved in both directions across
pairs. There is no clear elapsed-time win.

### Rebuild expressions without allocating lists of children

Diagnostic build on Balancing, eight domains. Of 513,892 replacements,
387,704 had no cache hits and 439,793 visited at most 32 distinct
expression/depth pairs. The other traversals included 8,597 for_each
calls with 1,007,437 cache hits and only 191 loose-variable searches.
Retain memoization. Start replacement tables at 16 buckets, omit the
root key and pass child values directly to the rebuilders.

Release versus 070f7f7 on eight domains. Three interleaved pairs, with
a warmup for lists. Times are minimum/median execution seconds. RSS is
median peak MB. Every output matched the stock declarations.

| Input | Before s | After s | RSS before / after | Paired time ratios | Paired instruction ratios |
|---|---:|---:|---:|---|---|
| Lists, interpreted | 5.059/5.119 | 5.110/5.191 | 1100 / 1098 | 1.078, 0.994, 1.014 | 1.002, 1.007, 0.983 |
| Lists, compiled | 3.904/3.925 | 3.834/3.894 | 1090 / 1097 | 0.950, 0.992, 0.982 | 0.981, 0.987, 0.994 |
| Balancing, compiled | 46.372/51.652 | 43.987/48.280 | 2796 / 2825 | 1.041, 0.847, 1.089 | 0.968, 0.963, 1.019 |

A concurrent build overlapped the last Balancing candidate. All three
Balancing pairs saved 135–158 million allocated words. Separate list
runs on one domain reduced words from 905.14 to 901.40 million
interpreted and 755.00 to 751.02 million compiled. Interpreter median
wall time including startup was 5.92 s for both builds. Timings and peak
RSS remain noisy. Only the compiled list runs consistently reduced
both execution time and instructions.

## 2026-12-16 · Select a program before linking IR

A 32-second macOS sample during the compiled Balancing build counted
165 frames at the replacement table lookup and 130 at insertion. There
were over 28,000 reported non-wait top frames. Most of the inclusive
visitor count came from recursive descent. This gives little reason to
replace the standard table or add slean's thread-local pool. The next
larger target in that sample was `Ir_value.leaf` at 1,325 top frames.
Sampling omits rare frames and cannot give exact CPU percentages.

The installed toolchain includes multiple definitions of `main`.
Selecting only a program's imports prevents collisions and can avoid
decoding most of the library. Release runners on the installed 4.36
library, one warmup and three interleaved pairs against 791f2b9.
Both Init runs initialized 668 modules and one value. Both Lake
versions initialized 2,578 modules and 639 values. Total process time
is minimum/median, peak RSS and retired instructions are medians.

| Command | Domains | All s | Rooted s | Peak MB all / rooted | Billion instructions all / rooted |
|---|---:|---:|---:|---:|---:|
| Init, empty calls | 1 | 0.99/1.00 | 0.12/0.12 | 637 / 60 | 7.44 / 0.97 |
| Init, empty calls | 8 | 0.33/0.36 | 0.04/0.04 | 706 / 120 | 7.66 / 0.97 |
| Lake version | 1 | 1.42/1.44 | 1.40/1.41 | 681 / 681 | 11.03 / 10.99 |
| Lake version | 8 | 0.80/0.86 | 0.73/0.75 | 742 / 741 | 11.78 / 10.66 |

For Init compare `--init Init --calls /dev/null` with the same command
prefixed by `--root Init`. For Lake compare `--init LakeMain` with
`--root LakeMain` before `--entry main --version`. Both use the
installed library as the sole `-I` directory. On one domain allocated
words fell from 72.24 to 9.03 million for Init and 112.42 to 111.69
million for Lake. The Init result measures startup only.

The .olean loader now uses the same queue. Direct uncached Init checks
with tools/ab.sh, three pairs on one domain, took 4.872/5.016 s before
and 4.905/4.909 s after. On eight domains they took 0.827/0.835 s and
0.817/0.842 s. Paired before/after time ratios were 1.023, 0.993, 1.028
and 0.981, 1.022, 0.995 respectively. Instruction ratios stayed within
0.4% of one. Eight-domain peak RSS medians were 585 and 584 MB.

## Which IR arguments need decoding? · 2026-12-16

Instrumented f0928cf in a separate release build. Each domain counted
calls to `leaf` and `field_of` separately during interpreted Front.compile
with eight domains. These counts include initialization. Decodes count
mapped objects above the constructor tag range, including strings and
arrays. Reading a constructor in place does not count as a decode.

| Input | Primitive arguments | Immediate | Decodes | Field reads through field_of | Decodes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two lists of 250 | 109,490,786 | 71.4% | 771,089 | 4,165,141 | 436,388 |
| Std.Data.HashMap.Basic | 87,109,611 | 67.0% | 638,123 | 2,383,476 | 304,268 |
| Lean.Elab.Tactic.Decide | 189,347,936 | 66.7% | 1,416,252 | 4,754,397 | 978,691 |
| Std.Data.DTreeMap.Internal.Balancing | 1,795,737,364 | 71.9% | 2,539,903 | 182,750,518 | 9,691,787 |

Inlining the full leaf reader even after sharing the tag with the
decoder added 611 KB to the compiled runner. On the two lists the
first measured interpreter pair went from 68.34 to 73.06 billion
instructions. Stopped that trial early.

Instead inline just the immediate check and share one block reader
across primitive operands. The compiled executable grew by 50,016
bytes (0.31%). Release builds against f0928cf, one warmup, alternating
pairs. Minimum/median execution seconds and median whole-process
instructions in billions. The loop outputs and step counts agreed.

| Work | Domains | Pairs | Before | After | Instructions before / after |
| --- | ---: | ---: | ---: | ---: | ---: |
| benchClosure 1.6M | 1 | 5 | .311/.312 | .286/.286 | 4.368 / 4.058 |
| benchClosure 550k | 8 | 5 | .114/.115 | .105/.107 | 11.968 / 11.114 |
| mapBench 120k | 8 | 5 | .801/.839 | .797/.841 | 53.189 / 51.520 |
| Two lists of 250, interpreted | 8 | 3 | 5.044/5.072 | 4.953/4.985 | 68.334 / 67.355 |
| Two lists of 250, compiled | 8 | 3 | 3.898/3.921 | 3.812/3.814 | 52.942 / 51.618 |

Repeating mapBench with reversed starting order for eight more pairs
gave .755/.806 and .709/.790 with 53.216 and 51.382 billion instructions.
The first series showed no clear wall time change. Peak RSS medians
differed by at most 8 MB across the paired tests. One-domain list
allocations were 902.1 vs 900.8 million words interpreted and 750.4 vs
751.0 million compiled. A single eight-domain Balancing comparison
retired 891.3 vs 873.5 billion instructions, allocated 11.637 vs 11.645
billion words and peaked at 2.75 vs 2.82 GB. No timing or memory win
inferred from that pair. Both list declarations and all 356 Balancing
declarations matched stock Lean each time.

## 2026-12-16 · One layout per scalar projection

The earlier eight-domain Balancing profile attributed 1,021 top
samples to bits_of and 676 to scalar. Separate shape checks had
156, child reads 28, pointer decoding 228 and region search 49.
Inlined work appears under its caller. The scalar path classified
the same object twice and, for mapped objects, checked the same
layout twice. An unboxed record now carries the field count and
scalar span. A single reader accepts either offset origin.

Release comparison against the previous leaf reader. The first
trial changed the reader, then the final build also checked offset
arithmetic during resolution and code generation. All list and
Balancing declarations matched stock Lean. The map outputs and
step counts agreed. One warmup, alternating pairs, eight domains,
minimum/median run seconds and median process instructions in billions.

| Work | Build | Pairs | Before | After | Instructions before / after |
| --- | --- | ---: | ---: | ---: | ---: |
| Two lists of 250, interpreted | Trial | 3 | 4.884/4.911 | 4.837/4.847 | 66.806 / 66.889 |
| Two lists of 250, compiled | Trial | 3 | 3.789/3.797 | 3.704/3.741 | 51.649 / 50.869 |
| mapBench 120k | Trial | 5 | .737/.743 | .726/.779 | 51.385 / 51.356 |
| mapBench 120k, reverse start | Final | 10 | .715/.794 | .736/.786 | 51.404 / 51.406 |

Median paired before/after map times were 0.962 and 0.999. The first
series was slower and the repeat was inconclusive. On one domain,
list allocations in millions of words fell from 901.8 to 869.6 and
902.3 to 866.1 interpreted, 751.1 to 718.2 and 750.6 to 718.1 compiled.

For compiled Std.Data.DTreeMap.Internal.Balancing on eight domains,
the first pair ran in 40.910 and 41.024 seconds and the reverse pair
in 44.571 and 39.204 seconds (before and after). Allocations fell from
11.633 to 11.162 and 11.638 to 11.168 billion words. Instructions fell
from 877 to 873 and 857 to 846 billion. Peak RSS moved from 2.816 to
2.841 and 2.804 to 2.753 GB. The repeatable result is the reduction in
allocated words. The effect on peak memory and time remains uncertain.

## 2026-12-16 · What survives a checker session?

Rebuilt slean-kcheck at a7f889c39 and gruszka at c2d1ea5.
The latter changed contributor guidance. slean 2935aedbc accounts
for an undo log and shrinks it after a large session. LeanOx has
different storage. An instrumented copy of 5084f94 measured Int32
buffer capacities at Nbe.reset and just before Kernel.finish_workers
releases the batch. Each worker belongs to the batch alone.

Uncached checks, one run per row. All 66,150 Init and 212,552 Lean
declarations passed. Data includes values, spines, environments,
slots and the application stack. Index capacity covers vtab, etab and
the eight Int_table buffers reset together. Excludes the store, fixed
memo caches, ordinary OCaml arrays and all other memory. Final columns
are capacities at batch end in decimal MB, not peak residency.

| Module | Domains | Resets | Above twice session size | Data | Indices | Median worker total | Largest worker total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Init | 1 | 48 | 1 | 28.42 | 12.63 | 41.06 | 41.06 |
| Init | 8 | 106 | 1 | 87.73 | 35.14 | 13.00 | 33.09 |
| Lean | 1 | 95 | 1 | 41.03 | 15.70 | 56.73 | 56.73 |
| Lean | 8 | 218 | 2 | 117.21 | 54.71 | 15.61 | 43.56 |

On eight domains the largest value buffer was 16.78 MB in both checks,
compared with 4.20 MB for the median worker. Returning that one buffer
to ordinary capacity would release about 12.6 MB after the reset if it
never grew again. The collector may retain the pages. Measure total
RSS and regrowth costs before deciding whether to shrink any buffers.

## 2026-12-16 · Dropped worker buffer trimming

Compared release 0e53467 with a separate build replacing the value
array and its hash table when the previous session exceeded twice
its target value count. The new array held twice the session target,
the new table twice that capacity. Ordinary sessions retained both.
Used tools/ab.sh with LEANOX_CACHE=off, a warmup and alternating pairs.
Elapsed seconds are minimum/median. Ratios are medians of paired
baseline/trial measurements. RSS is median peak MB.

| Input | Domains | Pairs | Before | Trim | Time ratio | Instruction ratio | RSS before / trim |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Init | 1 | 3 | 4.614/4.654 | 4.663/4.819 | .989 | .998 | 306 / 306 |
| Lean | 1 | 3 | 11.271/11.277 | 11.210/11.266 | 1.001 | .995 | 859 / 861 |
| Init | 8 | 5 | .861/.868 | .854/.877 | .981 | 1.002 | 588 / 598 |
| Lean | 8 | 5 | 2.368/2.369 | 2.241/2.416 | .982 | .999 | 1212 / 1212 |

All checks passed. Shrinking after a large declaration did not bring
down the process peak on this workload. Kept the existing reset.

## 2026-12-16 · Timer queues per scheduling domain

Compared the release runner at fe80320 with the same runner after
adding UV loop activity accounting. The previous single map serialized
every caller on the event lock. Combining reset into one lock acquisition
and then switching to a single indexed heap both lost time with eight
domains. In the heap trial, median time rose from 157 to 174 ms despite
fewer instructions. The retained design gives each scheduling domain
a heap. Timers can migrate between callers while their original heap
continues to own their keys. Registry writes occur only as a heap
becomes active or empty.

The first parallel version improved batch throughput but slowed short
waits on eight domains from 97 to 116 ms median. Now the event domain
announces when it may sleep and just one producer writes to the pipe.
Already-due alarms with no watched descriptors skip the system wait.
Only the event domain runs alarm callbacks.

Release OxCaml, Lean 4.36.0, macOS. One warmup pair, then alternating
pairs with matching results. Each batch makes eight calls, each arming,
resetting and stopping 4,096 long one-shot timers. The short wait test
creates a zero-delay timer and awaits its result on every iteration.
The TCP control uses loopback connections with two-way data, shutdown,
EOF and connection refusal. Times are minimum/median milliseconds
inside the runner, excluding link and initialization. RSS is peak MB
for the entire process, including link.

| Workload | Domains | Pairs | Before ms | After ms | Median RSS before → after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Timer batches | 1 | 9 | 68/69 | 60/63 | 70.5 → 68.4 |
| Timer batches | 8 | 9 | 151/161 | 22/23 | 148.6 → 145.7 |
| 12,000 short waits | 1 | 7 | 79/82 | 75/76 | 61.7 → 61.8 |
| 24,000 short waits | 8 | 7 | 94/95 | 80/81 | 150.0 → 141.1 |
| 24 TCP calls | 1 | 17 | 19/22 | 20/22 | 105.4 → 105.4 |
| 192 TCP calls | 8 | 17 | 34/43 | 38/45 | 197.6 → 199.1 |

Across eight-domain batch pairs the median instruction ratio was
0.752 and the median wall ratio was 0.381. A direct OCaml harness
ran 4,096 timers on each domain. Seven alternating pairs measured
minor plus major minus promoted words across a full collection with
the worker pool still live. Minimum/median MB went from 11.43/11.43
to 3.82/3.82 on one domain and 118.77/121.15 to 30.57/30.57 on eight.

TCP is sensitive to descriptor lifetime. The baseline leaked sockets
and stalled at descriptor 1,024 in a larger run. Registering an OCaml
finalizer per socket raised eight-domain median time from 31 to 37 ms
for 128 calls. Sharing a native descriptor owner across TCP and UDP
restored 28 ms in both builds in an eleven-pair check. Probing readiness
before registration and trying the operation immediately gave no
consistent improvement. The latter also allocated a receive buffer
on EAGAIN. Dropped both experiments.

For 192 calls the paired median run ratio was 1.091 against the leaking
baseline, with identical median wall time. To compare the schedulers with
equivalent cleanup, built fe80320 with just the new socket owner and its
TCP and UDP integration. Across 21 alternating pairs on eight domains
this control took 35/48 ms and the new loop took 36/47 ms. Median paired
run and wall ratios were both 1.000. Peak RSS was 198.5 and 197.5 MB.

The 4,096-call socket stress run completed with zero failed calls.
This tests progress with high descriptors. There is no baseline runtime
for that case. Private inputs and logs are in
`_build/bench/aot-multi/scalar/alive` under `batch.py`, `notify.py`,
`socket24.py`, `batch.log`, `notify.log`, `notify.tcp`, `control.tcp`,
`probe/` and `allocation.ml`.

## LakeMain public attributes, 2026-12-16

Rebuilt slean-kcheck at a80dffe1b and Gruszka at cba7bc4. The slean
Lake change 8f1a46ae7 delays frontend initialization. Here we kept
every action in order and removed an earlier cost. Each IR companion
already supplies its imports. Reading its public attributes used to
decode a second header and name every public constant.

For the installed 4.36.0 LakeMain closure on this Mac, the linker
allocated 71.09 million words on one domain at 909bf23 and 54.83
million with the extension reader. Measured with full collections
bracketing link_dirs. Worker counters after pool shutdown do not
measure aggregate allocation, so only the serial count is reported.
Across both builds and both domain counts the per-module digests of
imports, exports and initializer lists agreed for all 2,578 modules.

Release ir_run with --root LakeMain --init LakeMain and an empty
--calls file, one warm pair then seven alternating pairs. Minimum
and median seconds include link and init. Instructions and RSS are
process medians from macOS time -l.

| Domains | Version | Link + init (s) | Billion instructions | Peak RSS (MB) |
| --- | --- | --- | --- | --- |
| 1 | 909bf23 | 1.256/1.280 | 10.52 | 675.8 |
| 1 | extension reader | 1.119/1.219 | 9.53 | 672.9 |
| 8 | 909bf23 | .630/.658 | 10.45 | 743.7 |
| 8 | extension reader | .626/.641 | 9.47 | 740.0 |

One eight-domain link took 1.447 s and other work overlapped the
last serial pairs. The instruction reduction is clearer than timing.
An earlier experiment deferred decoding callees until invocation,
reading partial application arities from the image. Only 3,694
pending functions remained after startup. Median link plus init
changed from 1.247 to 1.234 s at one domain and .651 to .649 s at
eight. Dropped the extra declaration states.

Following slean ebe63613a, run
`python3 -B tools/bench_lake.py --incremental 8 BEFORE AFTER`.
Each sample builds a fresh TOML project, checks that a no-op build
and setup preserve the trace and object timestamp, appends one
comment and checks that the trace changes. Stock Lake supplies the
setup output and rebuilt .olean bytes. All use stock Lean to compile
Demo.lean. The three timed commands each start a separate process.

Minimum/median seconds across three alternating rounds per comparison.
The first eight-domain run overlapped the end of the startup probes.

| Domains | Version | No-op | Setup | One edit |
| --- | --- | --- | --- | --- |
| 8 first | 909bf23 | .863/.874 | .839/.857 | 1.068/1.075 |
| 8 first | extension reader | .832/.849 | .829/.872 | 1.039/1.044 |
| 8 repeat | 909bf23 | .847/.879 | .859/.859 | 1.068/1.096 |
| 8 repeat | extension reader | .831/.849 | .818/.848 | 1.051/1.066 |
| 1 | 909bf23 | 1.423/1.424 | 1.418/1.423 | 1.646/1.648 |
| 1 | extension reader | 1.332/1.338 | 1.315/1.334 | 1.545/1.557 |
| stock (8 repeat control) | Lake | .148/.148 | .142/.144 | .358/.359 |

Both eight-domain runs saved about 30 ms on a rebuild. Setup medians
went in opposite directions. The gap to stock remains large.

## Object decoder address keys and mapping lifetime, 2026-12-16

A LakeMain startup probe recorded 42,161 names and 12,735,742 steps.
A fresh run given those exact names ahead of time spent 63 ms decoding
on eight domains and 347 ms initializing. Ordinary initialization took
394 ms. This diagnostic includes no cost for obtaining the names. It
gave little reason to add speculative decoding. A separate sample
pointed to Term.Ids lookups. Aligned byte addresses selected only one
bucket in eight in the decoder's power-of-two tables.

Folding the word address into the byte address helped full binary
import. Seven alternating pairs of Olean.file on Init with eight
domains took 1.493/1.562 s at 2a19c39 and 1.357/1.413 s with only the
key change. Median RSS rose from 1,474 to 1,537 MB. Inlining three
lookups or changing the hash globally did not solve the RSS increase.
Kept the change local to the compacted decoder and shortened the
mapping lifetime for full standalone imports.

The release probe calls Olean.file as in tools/bench_olean.ml with
the installed Init.olean. One warmup pair then three alternating
pairs per domain count. Minimum/median wall seconds inside the load,
median process instructions and peak RSS from macOS time -l.

| Domains | Version | Import s | Billion instructions | Peak MB |
| --- | --- | --- | --- | --- |
| 1 | 2a19c39 | 5.386/5.411 | 37.14 | 1,218 |
| 1 | both changes | 4.792/4.820 | 36.98 | 872 |
| 8 | 2a19c39 | 1.505/1.609 | 35.59 | 1,469 |
| 8 | both changes | 1.340/1.492 | 34.46 | 1,199 |

Serial allocation stayed at 315.7 million words. Worker counters
sampled on return omit stopped domains. Releasing mappings reduces
resident pages without changing the representation of kernel terms.

A second eight-domain run after naming the release option, four pairs,
took 1.418/1.580 to 1.482/1.513 s and 1,493 to 1,186 MB. Median time
improved in both runs. The RSS reduction was more consistent.

Controls for the key change alone on paths that never request early
release gave mixed timings. Seven alternating pairs of LakeMain link
plus init went from 1.165/1.239 to 1.154/1.233 s on one domain and
.631/.644 to .615/.646 s on eight. With LEANOX_CACHE=off, tools/ab.sh
Init gave total check medians of 4.896 to 5.110 s on one and .822 to
.833 s on eight in five pairs. Reversing the runners for four pairs
gave 4.795 to 4.689 s and .843 to .831 s. The kernel phase accounted
for almost all the serial variation. Paired instruction medians
differed by at most .3%. No speedup claim for either control.

## Captures and fresh IR frames, 2026-12-16

Instrumenting the 56d5a6d interpreter on LakeMain startup gave
12,735,742 steps. Of 7,660,600 bindings and 1,015,972 tail calls,
3,253,854 expressions were direct primitives. Other instructions
included 2,396,965 cases, 701,686 jumps and 926,604 returns.
The 1,524,401 clears are outside the fuel count. Summing frame
lengths plus headers gave the following allocation counts.

| Source | Frames | Words |
| --- | ---: | ---: |
| Direct transfers | 1,283,261 | 13,166,537 |
| Saturated closure transfers | 621,003 | 2,814,803 |
| List entry | 38,312 | 144,150 |

Of 621,816 applications, 621,003 transferred directly. Moving list
prefix copying into the allocator reduced closure loop instructions
about 3% but left two list walks. Immutable captured arrays let both
the saturation check and target check use the length. Using a single
generic allocator slowed direct recursion. The compiler left a call to
the shared helper. Separate direct and bound entry points now share
the checked layout and operand copy. Young frames initialize each
parameter once. Every frame is fresh.

Release comparison with 56d5a6d on the development Mac. One warm pair
then four alternating pairs. Each domain executes the given count plus
its zero-based index. Run times are minimum/median seconds, excluding
link and initialization. Instructions in billions and peak RSS in MB
are process medians from time -l. The loops used --root Probe.Calls or
--root Probe.WordBench. HashMap.Basic used Front.compile.

| Work | Domains | Before | After | Instructions | RSS |
| --- | ---: | --- | --- | --- | --- |
| frameCalls 6M | 1 | .420/.420 | .398/.400 | 6.12 → 5.95 | 68.7 → 68.8 |
| frameCalls 3M | 8 | .218/.223 | .210/.213 | 22.44 → 21.74 | 123 → 124 |
| benchClosure 2.5M | 1 | .450/.451 | .409/.410 | 6.98 → 6.52 | 68.7 → 68.7 |
| benchClosure 1.2M | 8 | .251/.269 | .232/.241 | 25.17 → 23.14 | 121 → 121 |
| changingClosure 1.2M | 8 | .258/.276 | .242/.247 | 25.29 → 23.63 | 122 → 123 |
| mapBench 64k | 8 | .382/.407 | .381/.389 | 24.22 → 23.82 | 272 → 277 |
| Std.Data.HashMap.Basic | 8 | 3.479/3.611 | 3.506/3.531 | 58.64 → 58.44 | 1115 → 1110 |

Each loop matched output and steps. Every frontend run matched all 94
declarations. The frontend timing difference was small relative to
noise. With OCAMLRUNPARAM=v=0x1000 the serial loops frameCalls 3M,
benchClosure 2.5M and changingClosure 1.5M used 43.27, 62.40 and
40.38 million words respectively on both builds.

Five alternating pairs after warmup with --root LakeMain --init
LakeMain and an empty call file gave .349/.354 → .344/.344 s for
initialization on one domain and .373/.411 → .350/.373 s on eight.
Link plus init changed from 1.140/1.153 to 1.138/1.182 s on one and
.646/.656 to .632/.647 s on eight. Link time varied more than the
saving on one domain. No overall startup speedup claim.

## Byte-array construction and Lake primitives, 2026-12-16

A separate one-domain build of a7a8744 counted direct primitives by
callee during LakeMain initialization. Of 3,253,854 calls, 543,788
were Nat.decLt, 371,881 Nat.add, 313,603 UInt8.decEq, 306,584
ByteArray.size, 306,353 ByteArray.get and 141,264 Array.set.
Grouping by caller puts 1,476,511 calls (45.4%) in the ByteArray.findIdx?
loop specialized for Lean.Data.Trie.upsert. It accounts for every
ByteArray.get and all but one ByteArray.size. These counts do not
measure time spent in the loop.

Tried recording only integer slots for primitive operands. Seven
alternating pairs after warmup gave .409/.410 → .403/.405 seconds for
benchClosure 2.5M on one domain and .656/.668 → .656/.671 seconds for
mapBench 120k on eight. Five Lake pairs gave .647/.652 → .648/.655
seconds for link plus initialization on eight. Discarded. A live
irrelevant argument would also have needed the general call path.

ByteArray.push appeared just 115 times at startup, but its old string
concatenation copied 1,249,975,000 prefix bytes to build 50,000 bytes.
A growing buffer shared by its immutable prefixes avoids those copies.
The following comparisons with a7a8744 used five alternating pairs
after warmup. Each domain gets n plus its index. Minimum/median run
times in ms, median whole-process peak RSS in decimal MB.

| Work | Domains | Before | After | RSS before / after |
| --- | ---: | ---: | ---: | ---: |
| Push 50k | 1 | 802/825 | 8/8 | 213 / 69 |
| Push 24k | 8 | 180/195 | 4/4 | 1426 / 125 |
| Read 1.2M | 1 | 170/171 | 169/169 | 69 / 69 |
| Read 600k | 8 | 90/90 | 87/89 | 125 / 125 |

Push starts empty, appends i.toUInt8 for i in [:n] and returns size,
hash and the byte at n/2. At 50k stock Lean and both runners returned
50000 5189031048849956310 168. Allocation including startup fell from
157.69 to 2.12 million words on one domain. Read sums get! at i modulo
the size of the UTF-8 bytes of "abcdefghijklmnop". Retired instructions
for Read rose about 0.3% on both domain counts. All output and step
counts agreed. A preliminary build using Z.to_int for the bounded get!
index took 173 and 109 ms median. Using Ir_value.to_int keeps the
immediate conversion on the same path as get and uget.

The timings cover linear construction. Extending a previously extended
version can still cost a copy. Retaining all snapshots of successive
prefixes can still use quadratic space.

## Checked selections across executable roots, 2026-12-16

The ByteArray.findIdx? loop specialized for Lean.Data.Trie.upsert
was already in tools/aot/frontend.txt. The whole 246-function list
covered callers of 2,930,941 of 3,253,854 direct primitive operations
at Lake startup. Measured the loop alone with a one-line selection and
the full checked runner against the release interpreter at ed2dcb6.
Five alternating pairs after warmup. Minimum/median seconds with
`--root LakeMain --init LakeMain --calls /dev/null`.

| Selection | Domains | Interpreted link + init | Compiled link + init | Init medians |
| --- | ---: | ---: | ---: | ---: |
| One loop | 1 | 1.144/1.182 | 1.122/1.132 | .350 → .330 |
| One loop | 8 | .634/.639 | .618/.622 | .399 → .383 |
| Full | 1 | 1.134/1.145 | 1.079/1.092 | .346 → .279 |
| Full | 8 | .634/.654 | .577/.594 | .408 → .303 |

With tools/bench_lake.py on eight domains the three-round median
for --version was .819 → .763 s, cached setup 3.243 → 2.776 s and
fresh setup 3.805 → 3.175 s. Stock Lake took .040, .643 and .708 s
respectively and supplied the expected output. Other build work
overlapped those rounds. Keep the full selection.

The old checked runner rejected `--root LeanIR` because the linked
closure lacked Lean.Meta.Grind.Origin.key. Compare the earlier
workaround `--root Lean --root LeanIR` with just `--root LeanIR`
on the updated checked runner. Both used the same 246 functions
as generator input, the installed Lean 4.36 library and
`--init LeanIR --calls /dev/null`. Five alternating pairs after
warmup. Minimum/median seconds, median process counters from time -l.

| Domains | Roots | Link | Link + init | Billion instructions | Peak RSS MB |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | Lean and LeanIR | .758/.791 | .932/.963 | 7.79 | 628 |
| 1 | LeanIR | .310/.322 | .481/.490 | 4.18 | 270 |
| 8 | Lean and LeanIR | .274/.278 | .458/.470 | 7.49 | 697 |
| 8 | LeanIR | .119/.121 | .301/.301 | 4.14 | 333 |

Both runs initialized 1,223 modules and 402 values. One-domain
allocation fell from 76.02 to 43.84 million words. Omitting the extra
root saves linking work. The eight-domain median initialization
time changed by just 2 ms. As a control, linking and initializing
LakeMain with the complete selection took 1.103 → 1.097 s median on
one domain and .595 → .591 s median on eight. Median RSS changed by
less than a megabyte on both.

Also tried assembling dotted names in one allocation in both input
readers. LakeMain link plus initialization went from 1.170 to 1.112 s
median on one domain but only .659 to .648 s on eight. The eight-domain
Init import median went from 1.373 to 1.395 s with slightly more
instructions. Dropped the custom copying code.

## Embedded IR and ordinary companion startup, 2026-12-16

The three non-module roots failed lookup at 42f5968. The new loader
shares the existing declaration index and decoder. On the isolated
bootstrap-toolchain-isolated-3d7121d pair, compare_modules --ir now
covers 420,936 declarations from 2,591 modules. All matched.

Control with release ir_run on the installed LakeMain closure, all
separate companions. Use --root LakeMain --init LakeMain --calls
/dev/null and LEANOX_CACHE=off. Minimum/median seconds for link plus
initialization after a warm pair. Reverse the starting order for
the second series. Process counters are medians from macOS time -l.

| Domains | Pairs | Before | After | Billion instructions | Peak RSS MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 5 | 1.141/1.158 | 1.155/1.160 | 9.479 → 9.477 | 672 → 672 |
| 8 | 5 | .634/.647 | .644/.659 | 9.392 → 9.399 | 741 → 740 |
| 1 | 7 | 1.149/1.158 | 1.152/1.164 | 9.477 → 9.481 | 672 → 672 |
| 8 | 7 | .637/.659 | .641/.650 | 9.401 → 9.392 | 742 → 741 |

One-domain allocated words went from 95.16 to 95.19 million.
The eight-domain timing differential changed direction. The serial
median rose by 2–6 ms and instruction medians changed by at most
0.11%. No ordinary companion speedup claim.

## 2026-12-16 · Shared mappings during LeanChecker replay

Compared the checked AOT runner before and after the region fixes with
`-v Init.Data.List.Basic Init.Data.Nat.Basic`. Set both
`LEANOX_MAX_DOMAINS` and `-j` to the stated budget. The task pool
keeps at least one worker. Interleave pairs, reversing order each time,
after a warmup pair per batch. Check stdout and exit status against
stock. Times are minimum and median seconds. Peak RSS in decimal MB
and allocated words in millions are medians from time -l and the
OCaml runtime with OCAMLRUNPARAM=v=0x1000.

| Budget | Pairs | Before | After | RSS before / after | Words before / after |
|---|---:|---:|---:|---:|---:|
| 1 | 6 | 1.54 / 1.580 | 1.52 / 1.565 | 182 / 182 | 147.13 / 147.11 |
| 8 | 16 | 1.27 / 1.410 | 1.27 / 1.385 | 213 / 220 | 147.51 / 147.89 |

The first six pairs at eight domains gave a 25 ms median loss and the
next ten a 35 ms gain. Combined means were 1.3825 and 1.385 s.
No reproducible wall-time change. At eight domains the new run allocated
0.26% more words and mean peak RSS rose from 210 to 214 MB. Both builds
ranged from about 196 to 221 MB. The old build could evict another
reader's imports and fail outright on a larger replay.

## 2026-12-16 · Allocation in substitution and fresh replay

Sampling the checked runner on LeanChecker --fresh Init.Data.Array.Lemmas
showed GC marking, the interpreter, Term.rewrite and table probes among
the busy frames. The process reported 2.98 billion allocated words.
slean d549cbb5d uses an exact map of expression and binder depth with a
thread-local pool in expr.rs. LeanOx already shared the traversal at
that granularity. Here each traversal owns a small table. Passing the
two coordinates as an unboxed tuple removes the temporary key. Storing
them in the same bucket as the answer removes another allocation on
insertion. The same representation handles conversion, class variables
and simplifier ordering.

Against b8e8c50, use `sh tools/arrays.sh --proof` to obtain the
2,420-declaration export. Check with `LEANOX_KERNEL=subst`, caches off,
matching -j and LEANOX_MAX_DOMAINS. Nine interleaved pairs after one
warmup pair, reversing order each round. The table shows minimum and
median kernel seconds, median retired instructions and peak RSS.

| Workers | Before | After | Instructions G before / after | MB before / after |
|---|---:|---:|---:|---:|
| 1 | .6350 / .6632 | .6012 / .6156 | 6.55 / 6.10 | 73 / 75 |
| 8 | .1863 / .2006 | .1719 / .1784 | 6.12 / 5.59 | 228 / 226 |

Serial allocation fell from 94.44 to 90.34 million words. The runtime
counter on the main domain omits worker allocation. These results
measure the substitution checker, which also serves the kernel bridge.
The default evaluation checker takes a different path.

For checked AOT LeanChecker --fresh -v Init.Data.List.Basic, four
pairs per budget after warmup matched the stock output and exit code.
At one domain the wall minimum/median changed from 2.63/2.690 s to
2.57/2.675 s and median RSS from 207 to 210 MB. At eight, 2.62/2.655 s
became 2.57/2.620 s with 260 to 259 MB. Median instructions fell
about 0.8% in both cases. The smaller end-to-end change is within
wall-time noise. Fresh replay runs through the full interpreter and
compiler runtime, including import and dependency discovery.

## Direct bootstrap entry, 2026-12-16

Compared the checked AOT runner at 6692046 using the already built
Front.compile wrapper with the direct shell exports. The latter links
only the Lean closure. The old measurement excludes building the
wrapper. Each fresh process compiled Tiny.lean defining
`def f (n : Nat) := n + 1` followed by `#eval f 2`, printed 3 and
produced Tiny.olean. Removed the output before each call. Both used
the installed library, one warmup pair and five alternating pairs per
budget, with -j and LEANOX_MAX_DOMAINS set alike.

| Domains | Wall min / median s before | After | Median instructions G before / after | Peak RSS MB before / after |
|---|---:|---:|---:|---:|
| 1 | 2.04 / 2.07 | 1.96 / 1.98 | 18.88 / 18.49 | 984 / 951 |
| 8 | 1.54 / 1.55 | 1.48 / 1.49 | 19.13 / 18.36 | 1038 / 1004 |

At one domain the runtime reported 230.42 to 228.04 million allocated
words. At eight the main domain reported 234.17 to 231.76 million.
This is a startup and small-file measurement. The full library build
has a different balance of import and elaboration work.

## Bootstrap dependency discovery, 2026-12-16

Five alternating warm runs from the seven toolchain roots, after one
warmup per configuration. All graphs covered 2,591 sources and agreed
on module markers and the order and multiplicity of dependencies.
Times are minimum and median wall seconds for the Python planner,
including each frontier's subprocess.

| Scanner | Minimum | Median |
| --- | ---: | ---: |
| Lean 4.36.0 | 0.787 | 0.796 |
| OxCaml, one worker | 0.173 | 0.175 |
| OxCaml, eight workers | 0.150 | 0.154 |

A separate single batch of all paths produced byte-identical JSON for
11,378 edges. Seven alternating runs after warmup under /usr/bin/time -l
gave minimum and median 0.20/0.20 s for stock, 0.07/0.07 s for one
worker and 0.04/0.04 s for eight. Median peak RSS was 64.8, 22.3 and
53.2 MB respectively. The one-worker scanner allocated 5.17 million
words. The main domain's counter excludes other workers.
The checked IR shell also matched the batch but took 135.82 s in a
single probe. Planning saves less than a second per complete build.

## 2026-12-17 · A 4.37 profile for the AOT frontend: 2,000 functions

The 4.36 list covered only 32–38% of the steps on 4.37. A temporary
build counted interpreter steps per function (`Fnprof.bump f.name` after
`step m` in `Ir_eval.run`, summed over domains and written at exit; not
checked in). Elaborating Std.Data.HashMap.Basic (293M steps, 56,591
functions), Init.Data.List.Lemmas (4,173M, 64,675) and Lean.Elab.Do
(51M, 41,103) concentrated the steps: 2,000 functions cover 94–99% of
each and 5,000 cover 99%. The checked list is the top 2,000 by summed
per-module share.

Calls from compiled code to functions outside the selection used to look
the callee up by name in the machine's table on every call. They now go
through sites created once per unit and resolved once per machine, by
index. Giving closures interned function numbers the same way was
neutral in instructions and cost 15 MB, so it was dropped. Registration
is split into parts of 400 functions: one unit for 5,000 functions
outgrew the ARM64 assembler's offsets.

Retired instructions and wall seconds at eight domains, Apple Silicon:

| Runner | HashMap.Basic | Array.Lemmas (not profiled) | Binary | Build |
| --- | ---: | ---: | ---: | ---: |
| Interpreter | 71.5G | 1,389G, 49–57 s | 9 MB | |
| 230 old list | 47.5G | | 16 MB | 53 s |
| 2,000 | 47.5G → 44.7G with sites | 892G, 42 s | 68 MB | 4.4 min |
| 5,000 | 42.2G | 882G, 43 s | 138 MB | 6.5 min |

One and eight domains agree within noise (elaboration of one file is
mostly sequential). Peak memory is unchanged (1.25 GB and 3.8 GB). Past
2,000 functions coverage no longer pays: a native sample of the 2,000
build puts compiled Lean at 13% of busy time, the collector 21%, value
representation (Zarith, boxing, primitives) 20%, the interpreter 13%,
thread-local and lock traffic 11% and name lookups 9% before call sites.
The next gain is the value redesign, not a larger selection.

## 2026-12-18 · Exact fast paths for immediate numbers in compiled code

Compiled code called every primitive through its generic closure, which
decodes both operands (Zarith or word) and encodes the result. For the
hottest Nat and unsigned-word operations, `Ir_value.Fast` now tests for
two immediates and computes inline: sums at 64 bits (exact unless the
host sum wraps negative), truncated Nat subtraction, word subtraction
without borrow, bitwise operations, 64-bit logical right shifts, and
unsigned comparisons; otherwise it calls the generic primitive. One
table (`Fast.of_primitive`) serves the generator and `ir_fast_test`,
which checks all 53 fast primitives against the generic ones on 12,571
boundary inputs. 4,532 call sites in the 2,000-function build use them.

| Module | Domains | Before | Fast paths |
| --- | ---: | ---: | ---: |
| Std.Data.HashMap.Basic | 1 | 44.40/45.14G | 43.18/43.43G |
| Std.Data.HashMap.Basic | 8 | 44.23/44.24G | 43.01/43.04G |
| Init.Data.Array.Lemmas | 8 | 900/904G, 40.7 s | 849/874G, 40.1 s |

Minimum/median retired instructions over three rounds (two for Array),
interleaved; peak memory unchanged.

## 2026-12-18 · Compiled code charges one step per call and per jump

Removing step charges from compiled code altogether saved 6% of
instructions on Std.Data.HashMap.Basic, so the per-instruction charge
was worth replacing. Compiled functions now charge one step on entry and
one per jump to a join point. Every loop iteration still passes through
a call or a jump, so a budget still ends any unbounded computation: the
checked runner stops with "IR step budget exhausted" at 200,000 and
20,000 steps where per-instruction charging stopped at 2,000,000. The
interpreter keeps per-instruction counts; compiled counts only bound
the work.

| Domains | Per instruction | Per call and jump |
| ---: | ---: | ---: |
| 1 | 43.09/43.72G, 3.48 s | 40.93/41.17G, 3.24 s |
| 8 | 43.07/43.17G, 2.99 s | 40.68/40.90G, 2.80 s |

Minimum/median retired instructions and median wall over three
interleaved rounds, peak memory unchanged.

## 2026-12-18 · Strings built by appending grow in place

A native profile of the AOT runner put the collector at 29% of busy
time, and on Init.Data.Array.Lemmas 4.85G words went straight to the
major heap against 373M promoted: 280 major cycles, each marking about
2 GB. Statistical memory profiling (Gc.Memprof on major allocations)
put 93% of those words in `String.push`, which copied its string every
time. The `lean` command reads every source file with
`String.fromUTF8Lossy`, one push per character, so that cost is n²/2
bytes: 18 GB for the 191 KB Array.Lemmas, 136 MB for an average Mathlib
module, 1.2 TB across Mathlib. Lean pushes in place on a string nobody
else holds. LeanOx now builds a string of 1 KiB or more as a
`Byte_vector` prefix that appends extend in place, the mechanism byte
arrays already used (ARCHITECTURE.md). The olean for Array.Lemmas is
byte-identical.

| Module | Domains | Before | Text |
| --- | ---: | ---: | ---: |
| Std.Data.HashMap.Basic | 1 | 41.12/41.12G, 3.73 s, 1241 MB | 39.99/40.05G, 3.70 s, 1055 MB |
| Std.Data.HashMap.Basic | 8 | 41.09/41.14G, 3.26 s, 1244 MB | 39.92/40.00G, 3.14 s, 1066 MB |
| Init.Data.Array.Lemmas | 1 | 822/829G, 44.0 s, 3840 MB | 676/689G, 22.1 s, 2306 MB |
| Init.Data.Array.Lemmas | 8 | 823/830G, 43.5 s, 3747 MB | 678/692G, 21.4 s, 2310 MB |

Minimum/median retired instructions, median wall and peak memory over
three interleaved rounds (two for Array.Lemmas), AOT runner.

Raising `space_overhead` showed the same pressure from the other side:
before this change, o=200 and o=300 took Array.Lemmas at 8 domains from
46 s to 33 s and 29 s, at the cost of 5.2 GB and 5.9 GB peak. The
minor-heap size made no difference.

## 2026-12-18 · Unboxed word locals in compiled code

After strings, the profile of the AOT runner showed 13% of busy time
in thread-local lookups from `caml_copy_int64`, `ml_z_logand` and
`ml_z_of_int64`: every `UInt64` and `USize` operation in compiled code
converted its operands from values to boxed `int64` and its result back,
often through Zarith for hashes above 2^62. The values backend now
keeps such locals in `int64_u` (ARCHITECTURE.md, code generation).
`compare_modules` finds the HashMap.Basic declarations equal to stock
for both builds; at 8 domains neither build writes byte-identical
oleans from run to run.

| Module | Domains | Text strings | Unboxed words |
| --- | ---: | ---: | ---: |
| Std.Data.HashMap.Basic | 1 | 40.03/40.03G, 3.69 s | 36.10/36.81G, 3.47 s |
| Std.Data.HashMap.Basic | 8 | 39.92/40.02G, 3.18 s | 35.98/36.08G, 2.90 s |
| Init.Data.Array.Lemmas | 1 | 671/685G, 23.1 s | 604/607G, 20.8 s |
| Init.Data.Array.Lemmas | 8 | 677/681G, 21.9 s | 604/611G, 20.4 s |

Minimum/median retired instructions and median wall, three interleaved
rounds (two for Array.Lemmas). Peak memory is unchanged.

## 2026-12-19 · Reading the newest array version without its lock

With words unboxed, a profile of Array.Lemmas put 9% of busy time in
`caml_atomic_compare_exchange_field` and the exchange that releases a
lock, nearly all from `Varray.get`: every element read took its
family's lock, and an OCaml compare-and-set is a C call. A read of the
version that owns the buffer now checks the state on either side of
the element instead (ARCHITECTURE.md, arrays); an atomic load is an
inline `dmb ishld; ldar`.

| Module | Domains | Locked reads | Lock-free reads |
| --- | ---: | ---: | ---: |
| Std.Data.HashMap.Basic | 1 | 35.79/36.35G, 3.47 s | 34.92/35.01G, 3.37 s |
| Std.Data.HashMap.Basic | 8 | 35.76/36.28G, 2.86 s | 34.97/34.98G, 2.87 s |
| Init.Data.Array.Lemmas | 1 | 616/616G, 20.8 s | 594/594G, 19.5 s |
| Init.Data.Array.Lemmas | 8 | 602/604G, 21.4 s | 573/585G, 18.6 s |

Minimum/median retired instructions and median wall, three interleaved
rounds (two for Array.Lemmas). Peak memory is unchanged. The larger
gain at 8 domains is contention the lock no longer has.

## 2026-12-19 · Older array versions get their own copy

Counting reads after the lock-free change: 1% of `Varray.get` calls on
Array.Lemmas found an older version, and most sat 4 to over 64
differences from the newest, one family of about 240 entries: the
environment's extension states, read through older environments while
commands update the newest. Each such read rerooted the family the
whole distance and the next read of the newest rerooted it back. Lean
copies a shared array when it is updated; LeanOx now copies an older
version when it is read or updated, applying its differences to a copy
of the newest buffer, and no longer reroots at all.

| Module | Domains | Reroot | Copy |
| --- | ---: | ---: | ---: |
| Std.Data.HashMap.Basic | 1 | 34.98/35.01G, 3.31 s | 35.03/35.05G, 3.29 s |
| Std.Data.HashMap.Basic | 8 | 35.00/35.03G, 2.84 s | 35.02/35.39G, 2.83 s |
| Init.Data.Array.Lemmas | 1 | 584/590G, 19.4 s | 573/577G, 18.9 s |
| Init.Data.Array.Lemmas | 8 | 588/608G, 19.1 s | 573/577G, 18.0 s |

Minimum/median retired instructions and median wall over interleaved
rounds (three for HashMap, two for Array.Lemmas). Peak memory rose 2%
on Array.Lemmas (2.31 to 2.36 GB). A threshold that kept rerooting
within an eighth of the length measured the same and kept both paths.

## 2026-12-19 · Array reads and Nat division on immediates

Compiled code called array size and element reads, and Nat division,
remainder and right shift, through the generic primitives: a closure,
Zarith conversions of the index and a bounds check in `Z`. The binary
search of Lean 4.37's constant tries (`findChildIdx?.lowerBound`) does
one division and one `get!` per step, and constant lookups take 15% of
busy time on Array.Lemmas. `Ir_value.Fast` now reads an array already
in the heap at an immediate index in range, and divides, takes
remainders and shifts immediates directly; anything else goes to the
primitive, which also unpacks compacted arrays and reports bad indices.
test/ir_fast_test.ml checks each against its primitive.

| Module | Domains | Before | Fast reads |
| --- | ---: | ---: | ---: |
| Std.Data.HashMap.Basic | 1 | 35.02/35.67G, 3.34 s | 33.76/33.86G, 3.29 s |
| Std.Data.HashMap.Basic | 8 | 35.38/35.60G, 2.84 s | 33.72/34.01G, 2.73 s |
| Init.Data.Array.Lemmas | 1 | 583/588G, 18.4 s | 553/560G, 18.2 s |
| Init.Data.Array.Lemmas | 8 | 574/577G, 17.9 s | 550/553G, 17.4 s |

Minimum/median retired instructions and median wall over interleaved
rounds (three for HashMap, two for Array.Lemmas). Memory unchanged.
For scale, stock Lean takes 41.7G instructions and 2.2 s on
Array.Lemmas and 2.0G and 0.33 s on HashMap.Basic.

## 2026-12-19 · Compile 4,000 functions

A step-counting build of the current runner counted only the functions
still interpreted: 235M steps on Init.Data.Array.Lemmas over 63,000
functions, the hottest 0.5%. Ranked by their summed shares of
Array.Lemmas, Init.Data.List.Lemmas and Std.Data.HashMap.Basic, the
next 2,000 cover 79%, 77% and 68% of those steps. tools/aot/frontend.txt
now holds the 4,000. The binary grows from 59 to 105 MB and the build
from about 3.5 to 6.5 minutes. Balancing was not in the ranking.

| Module | Domains | 2,000 | 4,000 |
| --- | ---: | ---: | ---: |
| Std.Data.HashMap.Basic | 1 | 34.51/34.52G, 3.27 s | 32.11/32.16G, 3.23 s |
| Std.Data.HashMap.Basic | 8 | 33.78/34.14G, 2.69 s | 31.39/31.42G, 2.65 s |
| Init.Data.Array.Lemmas | 8 | 542/570G, 18.1 s | 516/523G, 17.2 s |
| Std.Data.DTreeMap.Internal.Balancing | 1 | 598/610G, 29.4 s | 579/579G, 27.7 s |
| Std.Data.DTreeMap.Internal.Balancing | 8 | 612/612G, 32.8 s | 590/604G, 27.8 s |

Minimum/median retired instructions and median wall, two interleaved
rounds. With 2,000 functions Balancing ran slower at 8 domains than at
1; that is open.


## 2026-12-19 · One block per compacted reference

`Packed` was a host constructor around a separate `{region; at}`
record, and `Region.pointer` found the target region through
`List.find_map` with a closure and an option. `Packed` is now an inline
record (one block), and the search walks the dependencies without
allocating. Interleaved, two rounds, before/after:

| Module | Domains | Instructions | Median wall | Peak memory |
| --- | ---: | --- | --- | --- |
| Std.Data.HashMap.Basic | 1 | 32.06/32.21G → 31.20/31.97G | 3.21 → 3.14 s | 1080 → 1079 MB |
| Std.Data.DTreeMap.Internal.Balancing | 1 | 586/598G → 568/589G | 31.0 → 27.7 s | 2593 → 2563 MB |
| Init.Data.Array.Lemmas | 8 | 508/512G → 521/540G | 17.7 → 17.1 s | 2280 → 2269 MB |
| Std.Data.DTreeMap.Internal.Balancing | 8 | 582/583G → 588/591G | 28.8 → 27.1 s | 2597 → 2560 MB |

Worth keeping for its shape rather than its speed: at 8 domains the
instruction counts include collector and waiting work and moved within
their noise. The remaining compacted-read cost is the header check that
`Region.layout` repeats on every field read.

## 2026-12-19 · Words across compiled calls

A per-thread sample put 2.9% of busy time in Zarith: UInt64 values at
or above 2^62, mostly hashes, became Zarith blocks when they crossed a
call as a `value`, and `land` on them went through C. Compiled
functions that compiled code calls directly now take UInt64/USize
parameters and return such results as `int64_u` (670 parameters and 34
results among the 4,000 functions); installers convert for the
interpreter. Word literals are unboxed constants. Interleaved,
before/after:

| Module | Domains | Instructions | Wall |
| --- | ---: | --- | --- |
| Std.Data.HashMap.Basic | 1 | 31.17-32.22G → 30.50-30.73G | 3.25 → 3.11 s (median of 3) |
| Init.Data.Array.Lemmas | 1 | 496/515G → 485/499G | 16.7 → 16.5 s |
| Std.Data.DTreeMap.Internal.Balancing | 1 | 571/605G → 537/542G | 27.4 → 26.2 s |
| Init.Data.Array.Lemmas | 8 | 520/525G → 500/508G | 17.0 → 17.2 s |

At 8 domains the wall times stay within noise. Peak memory is unchanged.

## 2026-12-19 · Identity tables

The expression traversals (replace, for_each, has_loose_bvar,
instantiateMVars, the budgeted equality's pair memo, share_common) kept
their seen-sets in polymorphic Hashtbl keyed by an address or an
(address, int) pair: every probe called caml_hash and compare_val in C
(1.7% and 0.9% of busy time on Balancing at 8 domains). They now use
`Ir_value.Addresses` and `Address_pairs`, Hashtbl.Make over ints with
an inline multiplicative hash. Interleaved, before/after:

| Module | Domains | Instructions | Wall |
| --- | ---: | --- | --- |
| Std.Data.HashMap.Basic | 1 | 32.0/31.1G → 30.6/30.4G | 3.82 → 3.64 s |
| Init.Data.Array.Lemmas | 1 | 502/488G → 488/475G | 16.9 → 16.6 s |
| Std.Data.DTreeMap.Internal.Balancing | 1 | 538/546G → 526/520G | 26.9 → 26.0 s |
| Init.Data.Array.Lemmas | 8 | 490/497G → 480/502G | 16.0 → 16.9 s |
| Std.Data.DTreeMap.Internal.Balancing | 8 | 559/569G → 533/552G | 26.1 → 25.9 s |

At 8 domains Array.Lemmas moved one round each way; the rest improved.

## 2026-12-19 · Scalar fields without C calls

`bits_of` was 9.2% of busy time inclusive on Balancing at 8 domains:
every scalar read of a heap constructor called the C stub
`leanox_get_bytes` (a variable-width memcpy), and since `bits_of` was
not inlined its int64 came back boxed. Lean_obj now reads and writes
raw words with the compiler's unchecked bytes primitives (plain loads
and stores, little-endian like the stubs they replace), and `bits_of`
inlines its heap path, leaving compacted objects to `packed_bits`.
Interleaved, before/after:

| Module | Domains | Instructions | Wall |
| --- | ---: | --- | --- |
| Std.Data.HashMap.Basic | 1 | 31.4/31.0G → 30.7/30.6G | noisy (3.1-4.3 s both) |
| Init.Data.Array.Lemmas | 1 | 486/480G → 473/469G | 16.5 → 16.8 s |
| Std.Data.DTreeMap.Internal.Balancing | 1 | 525/527G → 516/517G | 28.0 → 26.4 s |
| Init.Data.Array.Lemmas | 8 | 495/486G → 473/461G | 16.0 → 15.6 s |
| Std.Data.DTreeMap.Internal.Balancing | 8 | 551/566G → 515/532G | 26.9 → 25.1 s |

## 2026-12-19 · Inline scalar accessors

After the previous change the profile still showed `u64_of` and
`scalar` calling the minor collector: they and `of_bits`, `bytes_of`,
`word` and `Lean_obj.words` were not inlined, so each read boxed its
int64 (and `scalar` matched on the type at run time). They are now
`[@inline]`; generated code passes a constant type, so the match
folds. Interleaved, before/after (wall times on a loaded machine, load
average 10-38 from other work):

| Module | Domains | Instructions | Wall |
| --- | ---: | --- | --- |
| Std.Data.HashMap.Basic | 1 | 30.8/30.6G → 30.3/30.3G | noisy |
| Std.Data.HashMap.Basic | 8 | 30.2/30.2G → 30.2/29.8G | 2.62 → 2.65 s |
| Std.Data.DTreeMap.Internal.Balancing | 1 | 545/522G → 497/511G | noisy (25.7-31.3 s) |
| Std.Data.DTreeMap.Internal.Balancing | 8 | 539/532G → 499/495G | 28.7 → 26.5 s |

## 2026-12-19 · Compacted arrays on the fast paths

`Array.size`, `getInternal`/`uget` and `get!Internal` fell back to the
generic primitive for an array still in its compacted region, which
decoded it into a fresh frozen Varray (record and closure) on every
call. ConstTrie's binary search over a node's children does this once
per probe. The fast paths now read the length and element where they
lie. The effect is below this session's noise (load average 10-47 from
other sessions): HashMap.Basic at 8 domains 30.7/30.2G → 30.3/29.5G;
Array.Lemmas and Balancing at 1 domain moved both ways by 1-3%. Kept
because it removes two allocations per probe with no added indirection;
ir_fast_test now compares every fast array read with the primitive on
compacted arrays too.

## 2026-12-19 · Allocation profile; compacted reads without boxes

`LEANOX_ALLOC_PROFILE=RATE` (lib/alloc_profile.ml) samples the
allocations of the runner's main domain with Gc.Memprof and prints the
call paths that allocated the most at exit. On HashMap.Basic at one
domain it showed every compacted pointer and scalar read boxing an
int64: `Region.pointer` took its word boxed and `packed_bits` returned
one. `pointer` is now an inline test of the low bit, with the region
search (`locate`) taking an int, and `packed_bits` returns `int64_u`.
Sampled heap words fall from about 40,300 to 37,200 (-7.7%; the
mapped files' entry, which is constant, excluded).

The same profile shows that IR loading at startup is a large share of
a small module: an empty module takes 1.6-2.0 s and 13.6-14.7G
instructions on the 4,000-function runner, against stock Lean's 0.20 s
and 1.28G.

## 2026-12-19 · Inline cached-data readers

The allocation profile of Balancing at one domain put 4.2% of sampled
words in an int64 box from `u64_of`: `Ir_expr_compare.data`, the
reader of an expression's or level's cached data word, was out of line,
and so were `hash`, `loose_range`, `has_fvar`, `has_mvar` and
`level_depth` built on it. Inlined, that site falls to 2.2% and total
sampled words by 2.1% (117.2k to 114.7k samples at rate 2e-5). The rest
is the `Lean.Expr.data` primitive's closure, which still boxes before
`of_uint64`. Wall times were not measurable this hour (load average
19-55 from other work).

## 2026-12-19 · Words to values without a box

The remaining `u64_of` box was `of_uint64`: its rare branch hands the
word to Zarith, which takes a boxed int64, and the compiler boxed the
word before the range test. That branch is now `big_uint64`, out of
line and taking `int64_u`; `bits_of` also joins its heap and compacted
branches unboxed. Sampled words on Balancing at one domain: 114.4k to
111.7k (-2.4%), and the `u64_of` site is gone. `of_uint64` is also
what the generated `of_word` calls. Load average 67-89 from other work:
no timings.

## 2026-12-19 · Correction: accessors out of line, words unboxed

A quiet-machine bisection (Balancing, 8 domains, two interleaved
rounds, cycles from `time -l`) showed that "Inline the scalar
accessors" (a83e5aa) cost cycles: 6% fewer instructions but about 2%
more cycles and 1.4 s more wall time. Inlining copied `bits_of` into
thousands of generated call sites; the text section grew 2.5 MB
(58.3 to 60.8 MB). Its wall-time gain above was measured under load
and does not hold. Now `scalar`, `word`, `u64_of` and `u8_of` are out
of line again, and `word` and `u64_of` return `int64_u`, so no read
boxes either; generated code uses `word` as a word directly.

| Build | Cycles | User | Instructions | Text |
| --- | --- | --- | --- | --- |
| before a83e5aa (556bea6) | 172.9/170.2G | 62.0 s | 535/523G | 58.3 MB |
| head before this (60389ba) | 181.7/176.5G | 65.1 s | 513/502G | 61.9 MB |
| this change | 169.5/167.5G | 61.0 s | 512/521G | 59.4 MB |

Wall times in that run varied 24-29 s for every build and are not
used. Lesson recorded: compare cycles as well as instructions, and
check code size, before keeping an inlining change.

## 2026-12-19 · Lean's constant lookup cache

Lean 4.37 answers `findConstEntryCached?`, `findExtraEntryCached?` and
their module-index forms from a lock-free C++ cache
(const_cache.cpp) and walks the merged prefix trees only on a miss.
LeanOx had no cache: every lookup walked the trie through compacted
objects, 14.5% of busy time on Balancing at 8 domains. `Ir_env` now
keeps one per `ImportedConsts` (`LookupCache.new`, or a process-wide
one per tree by identity when it has none, as Lean does): 64 shards,
each an immutable map from a name's stored hash to its names and
answers, read with one atomic load and replaced by compare-and-set.

A first version with a mutex per shard won 12% on HashMap.Basic but
lost 13% cycles on Array.Lemmas, whose parallel proofs contended on
the locks; lock-free reads fixed that. Interleaved, two rounds:

| Module | Domains | Cycles | Instructions | Wall | User |
| --- | ---: | --- | --- | --- | --- |
| Std.Data.HashMap.Basic | 8 | 14.0/13.8G → 12.0/12.0G | 30.4/30.0G → 26.3/26.1G | 2.58 → 2.88 s (one 3.5 s outlier) | 3.88 → 3.59 s |
| Init.Data.Array.Lemmas | 8 | 169.8/171.5G → 153.3/155.3G | 470/456G → 396/392G | 15.8 → 14.1 s | 62.0 → 55.3 s |
| Std.Data.DTreeMap.Internal.Balancing | 1 | 167.0/164.6G → 150.8/150.5G | 526/521G → 444/436G | 24.8 → 21.9 s | 60.8 → 55.1 s |
| Std.Data.DTreeMap.Internal.Balancing | 8 | 166.3/171.9G → 153.3/152.8G | 497/507G → 439/440G | 26.5 → 21.2 s | 61.3 → 55.3 s |

## 2026-12-19 · Constructors allocated by OCaml

Every Lean constructor was allocated by the C stub `leanox_alloc_ctor`
(through `caml_c_call`), its fields then stored one by one with a write
barrier: about 3% of busy time on Balancing. `tools/ctor_shapes.ml`
now generates `Ctor_shapes`: for each shape of up to 8 object fields
and 1–4 raw words, a variant with a constructor per Lean tag, whose
inline record OxCaml lays out exactly as the C stub did (tag, scanned
prefix in the reserved header bits). Compiled code names the variant
constructor and allocates inline; `Lean_obj.map_ctor` dispatches to
it out of line (an inlined 8,784-arm match stalled the compiler).
The fields are mutable: immutable ones let the compiler share or
statically allocate a constant constructor, which Lean then updated
in place (the oracles caught it).

Interleaved against the lookup cache build, two rounds:

| Module | Domains | Cycles | Instructions | User |
| --- | ---: | --- | --- | --- |
| Std.Data.HashMap.Basic | 8 | 12.9/13.4G → 11.8/11.6G | 27.3/26.9G → 24.8/24.6G | 3.63 → 3.49 s |
| Init.Data.Array.Lemmas | 8 | 155.7/153.2G → 152.6/152.1G | 404/395G → 388/379G | 55.8 → 54.7 s |
| Std.Data.DTreeMap.Internal.Balancing | 8 | 147.5/148.9G → 142.5/147.8G | 418/428G → 385/408G | 53.3 → 52.2 s |
| Std.Data.DTreeMap.Internal.Balancing | 1 | 146.0/146.2G → 141.3/143.8G | 426/424G → 397/413G | 53.4 → 52.0 s |

Runner text size 59.4 MB, unchanged.

## 2026-12-19 · Two negative results

- **Region search without list copies.** `Region.locate` appends a
  region's dependencies to the work list (`r.deps @ rest`) when a
  pointer leaves its region: 5.2% of allocated words on Balancing. A
  search over the lists in place (same order, an option per hit) cost
  1-3% more cycles and up to 6% more instructions, both rounds; the
  allocation is short-lived and cheap. Reverted.
- **Major GC space overhead 200** (`OCAMLRUNPARAM=o=200`, default 120):
  Balancing 6-8% fewer cycles at 1 and 8 domains, Array.Lemmas
  unchanged, peak memory +30% (2.5 to 3.3 GB). A memory-for-time trade,
  not a structural win; not adopted.

## 2026-12-19 · The AOT selection is saturated; an inline leaf check

A step-counting build of the 4,000-function runner (per-function steps
of what is still interpreted) left 5M steps on HashMap.Basic, 50M on
Init.Data.Array.Lemmas (235M before the 4,000), 43M on
Init.Data.List.Lemmas and 73M on DTreeMap Balancing: at about 20 ns a
step, 1-3% of their run time. Another 2,000 functions would add about
45 MB for at most that; the selection stays. Balancing at 8 domains
keeps about 3.7 cores busy, its workers waiting in the pool for tasks:
the module's own critical path, which stock Lean also has (5.8 s at
-j1, 3.4 s at -j8); ours is longer because each thread is slower.

Testing `Lean_obj.is_host` inline in `Ir_value.leaf`, so only host
values call `block_leaf`, changed cycles by -8% to +4% across modules
and rounds (no consistent sign) and added 1 MB of code. Reverted.

## 2026-12-19 · Three null results against the per-thread gap

Sampled self time on Balancing at -j1: LeanOx is busy 6.2 times as long
as stock Lean. Memory management takes a similar share in both (stock's
reference counting, malloc and free about 22%, our GC 15-18%), and the
compiled Lean functions are uniformly slower: `Expr.getAppFn` 3.4×,
`Name.quickCmpImpl` 6.9×, `whnfEasyCases` 8.9× in absolute samples.
In `getAppFn` each iteration charges a step (on arm64 a `dmb ishld`
before the store to the mutable fuel field) and tests the header twice,
for `tag` and for `field`, where stock reads the header once.

- **Uncharged unlimited fuel** (`step` skips budgets of max_int): within
  ±2% across modules and rounds. Reverted.
- **-O3 for the generated code** (the runner's `aot_values` is at -O2):
  bit-identical text section. Not adopted.
- The inline `leaf` check above.

The gap is spread over every compiled function rather than in one
place; closing it means changing what a field read and a tag test cost
in the generated code, not tuning around them.

## 2026-12-19 · Constructor index plus one as the block tag

Host values (OxCaml extensible variants: arrays, closures, compacted
views and the rest) are blocks of tag 0, and so was every constructor
of index 0, so telling a constructor from a host took the tag, the
reserved header bits and a size test for wide constructors, inlined at
every `tag`, `field` and scalar read of compiled code. A constructor of
index c is now block tag c + 1 (`Lean_obj.block_tag_of_ctor`,
`ctor_index`); `is_host` is `tag = 0` and `is_obj` one range test.
Ctor_shapes puts a placeholder at position 0 and covers indices
0-242 (OCaml's 244-constructor limit); 243 keeps the C stub. The
runner's text shrank from 59.4 to 50.9 MB. Interleaved, two rounds:

| Module | Domains | Cycles | Instructions | Wall | User |
| --- | ---: | --- | --- | --- | --- |
| Std.Data.HashMap.Basic | 8 | 13.3/12.9G → 12.6/11.1G | 25.7/25.3G → 24.7/23.5G | 2.43 → 2.68 s (one 3.3 s outlier) | 3.54 → 3.27 s |
| Init.Data.Array.Lemmas | 8 | 151.6/149.5G → 144.2/138.6G | 369/367G → 361/359G | 14.0 → 13.2 s | 54.2 → 50.6 s |
| Std.Data.DTreeMap.Internal.Balancing | 8 | 145.4/145.8G → 137.4/135.2G | 408/396G → 376/383G | 20.1 → 18.5 s | 52.5 → 49.1 s |
| Std.Data.DTreeMap.Internal.Balancing | 1 | 140.3/143.7G → 132.2/130.4G | 395/410G → 385/372G | 20.7 → 18.9 s | 51.9 → 47.9 s |

## 2026-12-19 · Compacted views and errors out of line

`Ir_value.tag` and `field` inlined their fallback (a compacted view's
region read with its bounds check, the error with its formatting) at
every tag test and field read of compiled code, although nearly every
call takes the constructor path. `packed_tag`, `packed_field` and
`field_out_of_range` now hold them out of line. Runner text 50.9 to
35.5 MB. Interleaved, two rounds (the machine was loaded at the start):

| Module | Domains | Cycles | User |
| --- | ---: | --- | --- |
| Std.Data.HashMap.Basic | 8 | 12.7/12.6G → 11.0/11.1G | 3.44 → 3.20 s |
| Init.Data.Array.Lemmas | 8 | 142.2/141.1G → 131.7/136.4G | 50.9 → 48.1 s (wall 12.8 → 11.6 s) |
| Std.Data.DTreeMap.Internal.Balancing | 8 | 137.7/137.6G → 128.6/132.1G | 49.5 → 46.8 s |
| Std.Data.DTreeMap.Internal.Balancing | 1 | 139.8/138.5G → 130.4/134.5G | 50.8 → 48.2 s |

Instructions moved within ±5% either way; peak memory fell 1-3%.

## 2026-12-19 · Word externs: Expr.data, Expr.mkAppData, mixHash unboxed

UInt64 values at or above 2^62 are Zarith big integers when boxed, so
`Expr.app` (Lean's override builds the data word from both children's)
made up to three of them: `Lean.Expr.data` returned the word boxed and
`Lean.Expr.mkAppData` unboxed both and boxed its result. `Ir_word_extern`
now holds those two and `mixHash` with unboxed words, listed by Lean
name; the generator treats their UInt64/USize parameters and results as
it does a compiled function's (`word_param`, `word_result`,
`choose_unboxed`), and Ir_primitive boxes around the same functions for
the interpreter. `Expr.app` now computes its data word without boxing.
Interleaved, two rounds:

| Module | Domains | Cycles | User |
| --- | ---: | --- | --- |
| Std.Data.HashMap.Basic | 8 | 12.3/12.1G → 10.9/10.8G | 3.25 → 3.14 s |
| Init.Data.Array.Lemmas | 8 | 136.3/133.5G → 131.4/133.6G | 48.6 → 47.1 s |
| Std.Data.DTreeMap.Internal.Balancing | 8 | 131.0/134.1G → 127.4/127.1G | 47.4 → 45.7 s |
| Std.Data.DTreeMap.Internal.Balancing | 1 | 128.7/124.3G → 124.4/126.1G | 46.1 → 45.7 s |

## 2026-12-19 · Promotion profile; an open-addressing pair table

`LEANOX_ALLOC_PROFILE` now also ranks the call paths whose sampled
young allocations the minor collector promoted, and prints the domain's
minor, promoted and major words. On Balancing at -j1 9.8% of 4.0G minor
words are promoted. By path: mapping `.olean` files 14% (once), the
kernel's interned terms about 13%, `Ir_expr.replace`'s
`Address_pairs` cache and the terms it builds about 15%, persistent
array cells about 7%, `.olean` decoding about 6%.

Replacing `Address_pairs` (a `Hashtbl` over int pairs) with open
addressing over flat arrays, so an entry allocates nothing: cycles
within ±3% either way across modules and rounds, peak memory +15% on
Balancing (2.45 to 2.8 GB), the half-empty arrays outweighing the
buckets. Reverted.

## 2026-12-20 · Inline heap fast path for scalar reads: fewer instructions, same cycles

As for tag and field reads (990bc9c), `scalar`, `word`, `u64_of` and
`u8_of` inlined only a heap constructor's case (object count from the
reserved bits, one bounds test, one load) and left wide constructors,
compacted views and errors in one out-of-line `bits_slow`. Runner text
35.5 to 36.2 MB. Instructions fell 2-7% in seven of eight pairs, but
cycles moved -12% to +11% with no consistent sign (HashMap.Basic,
Array.Lemmas, Balancing at 1 and 8 domains, two rounds, a loaded
machine at the start). Reverted: these reads are not where the cycles
go.

Also recorded: on Balancing, `Ir_expr` (replace, instantiate,
abstract) is 9% of busy time inclusive, a quarter of it in its
`Address_pairs` lookups (13%) and resizes (9%); expression equality
6%; LeanOx's own kernel 4%.

## 2026-12-20 · Minor heap size: no win

Array.Lemmas at 8 domains, two interleaved rounds, OCAMLRUNPARAM
s=default (256k words), 1M and 4M: wall 11.7-12.2 s for all three
apart from one slow first default run (13.0 s), cycles within 2%, peak
memory +2% at 1M and +8% at 4M. Promotion (9.8% of minor words on
Balancing) is not the young heap being too small: what survives is
long-lived (mapped `.olean` parts, interned kernel terms, traversal
caches that outlive a collection).

The largest single allocation site (5.7% of sampled words) is
`Region.locate`'s compacted view, `Packed {region; at}`, made for each
pointer read out of an imported `.olean`. Removing it means
representing imported objects without a host view, a design change,
not a local fix.

## 2026-12-20 · Persistent arrays: counted, bound about 1-2%

Temporary counters in `Varray` (8 domains): Balancing made 27.5M
updates, 2.1M of which started a fresh buffer at a full history (17M
words copied), and 1.08M reads or writes of an older version copied
its buffer (50M words); Array.Lemmas 22.6M updates, 2.8M resets (18M
words), 0.93M older-version copies (37M words). Frozen thaws are
negligible. An update in place allocates about 14 words (version,
cell, Root, Diff), so updates are about 10% of Balancing's 4.0G minor
words and the copies about 2%. Minor allocation is cheap and these
blocks die young, so fusing the version and cell records, or reading
older versions through their difference chain instead of copying,
bounds at roughly 1-2% of time: not worth the complexity now.

## 2026-12-20 · GC space overhead 120 and 150: not worth the memory

Array.Lemmas and Balancing at 8 domains, two interleaved rounds,
OCAMLRUNPARAM o=80 (default), 120, 150. o=120: cycles -2% to -6% on
Array.Lemmas, -2% to +2% on Balancing, peak memory +6% to +16%. o=150:
cycles -1% to -6%, memory +11% to +20%. Wall times overlap within the
run-to-run spread. Marking cost tracks the live major heap, so the
lever is a smaller long-lived heap, not a lazier collector. Kept 80.

## 2026-12-20 · What the live major heap holds

`LEANOX_ALLOC_PROFILE` now also reports the sampled major blocks still
alive after a final full collection. Balancing at -j1: about 1.8e8
sampled words, but 36% of them are mapped `.olean` files, which Memprof
samples at their full size (`CAML_MEMPROF_SRC_MAP_FILE`) although the
collector never charges or marks them. The rest, about 1.15e8 words,
is mostly the kernel's decoded imports (`Decode.Make`: name strings,
which marking does not scan, terms, their id tables) and the IR
declarations (`Ir_decl`, `Ir_code.resolve`). Each domain decodes the
imported constants it needs into its own arena, but decoding is about
0% of busy time at 8 domains and the kernel 4%; a shared decoded store
would trim part of the 7% spent marking, roughly 2%. Not pursued.

## 2026-12-20 · Wide words: boxing kept, reading back not worth a stub

92911dd builds a wide UInt64's Nat with one Zarith call instead of
two (HashMap.Basic -9% cycles). Reading one back,
`Z.to_int64_unsigned`, is a C call returning a boxed Int64; an
unboxed noalloc stub would have to read Zarith's limb layout, which is
private to caml_z.c (two layouts, by build flag), an unstated
invariant. Bound on Balancing: `caml_copy_int64` from every caller
plus `ml_z_to_int64_unsigned` are under 1% of busy time. Not done.

## 2026-12-20 · Minor collections: frequency is not the cost

Balancing, runner domain: 2,050 minor and 27 major collections at
`-j 1`, 1,967 and 21 at `-j 8`, 4.0G minor words and 9.7% promoted
either way. The kernel's task pool keeps the other cores busy (about
45 s user time over 17 s wall) whatever `-j` says. The remembered set
overflowed only three times. With the minor heap at 1M or 4M words
(fewer collections) no faster, minor GC time (about 11% of busy time)
tracks the 0.39G words copied to the major heap, not the pauses.
Shrinking that means fewer long-lived young objects at their source
(the promotion ranking in `LEANOX_ALLOC_PROFILE`), not GC settings.

## 2026-12-20 · Replace: keep unchanged nodes out of the cache, no win

`Ir_expr.replace` caches every visited node; Lean's C++ caches only
shared ones. A `~keep` test from each caller (no loose bound variable
in reach, no free or meta variable, no level parameter) returned those
nodes before the cache, so it held only rebuilt or replaced nodes.
Suites and oracle passed. Cycles moved -5% to +6% with no consistent
sign over two rounds (HashMap.Basic, Array.Lemmas, Balancing at 8
domains), memory unchanged. Reverted: the cache's promoted entries
(about 11% of promoted samples) are not where the cycles go either.

## 2026-12-20 · Functions far above stock's share: small, structural

Self time per compiled Lean function, Balancing at 8 domains, against
stock's sample (overall about 5.5 times stock's busy time). Above that
ratio where names match: Meta.Config.toKey 29x, ConfigWithKey
.setTransparency 23x, Name.quickCmpImpl 15x, Expr.hash and
looksLikeCodegenName. toKey read 21 byte fields and widened each
through a boxed primitive (bc5a0bb compiles small-word conversions
inline); quickCmpImpl took pointer addresses through a boxed closure
(ptrAddrUnsafe is now a word extern). Both within noise. The rest is
structural: with no reference counts `isShared` is always true, so
updates such as setTransparency copy where Lean writes in place.

## 2026-12-20 · The gap is instruction count; A/B noise floor

Stock Lean on Balancing (`lean -j 8`, two runs): 47.9G instructions,
20.5G cycles, 3.5 s. LeanOx: about 365G instructions, 126G cycles,
17 s. Instructions 7.6x, cycles 6.1x: LeanOx's IPC is higher (2.9
against 2.3), so the gap is instructions executed per IR operation,
not memory behaviour.

Not reuse: the IR compiled here has no reset/reuse pairs (a counter
saw 126M fresh constructor allocations and no reuse), so in-place
reuse would save at most their allocation, about 1-2%.

Inline constructor test in `leaf` (skipping the out-of-line
`block_leaf`, 2% self time): within noise, reverted. The same binary's
instruction count varies up to 7% between runs at 8 domains (the
elaborator's parallel tasks are not deterministic), so these A/Bs
cannot resolve wins under about 3%; smaller candidates need a
deterministic single-domain measure first.

## 2026-12-20 · Single-domain minimum: a finer A/B, same verdicts

With `LEANOX_MAX_DOMAINS=1` the runner's instruction count repeats to
about 0.2% (with an occasional second mode about 3% higher, so take
the minimum of several interleaved runs). Re-measured that way:

- inline `leaf` (HashMap.Basic): instructions +0.2%, cycles +3%;
- `replace` cache skip: HashMap.Basic 0 and 0; Array.Lemmas
  instructions +0.7%, cycles +0.4%;
- inline heap path for scalar reads: HashMap.Basic instructions
  -2.3%, cycles -2.2%; Array.Lemmas instructions -4.1%, cycles +1.6%.

All stay reverted: the scalar path saves instructions but its code
size (runner text +0.7 MB) costs as many cycles on the larger module.

## 2026-12-20 · Fuel steps in compiled code: bound 2.5%

A scratch runner without `Ir_eval.step` at function entries and jumps
(tools/ab-front.sh, Array.Lemmas, four runs each): instructions -2.1%,
cycles -2.5%. Fuel is the runner's step budget (100M steps by default)
and the steps on join-point jumps are what bound loops, so they stay;
at about 2.5% for all of them, no cheaper form is worth a second copy
of the generated code.

## 2026-12-20 · One header read per accessor: 2-4% each

With tools/ab-front.sh (single domain, minimum of interleaved runs) the
accessors that read a constructor's header more than once show up:

| Change | Array.Lemmas instr / cycles | HashMap.Basic | Balancing |
| --- | --- | --- | --- |
| field (933af56) | -1.7% / -3.9% | -1.2% / -2.8% | -1.9% / -4.0% |
| tag (47a4f7e) | +0.3% / -3.9% | -0.3% / -1.8% | -0.5% / -1.7% |
| scalar (46bb7dd) | -2.5% / -3.7% | -1.2% / -1.1% | |

Field reads keep their exact bound (removing it altogether bounded at
-4.1% cycles); the reserved bits of a mixed block, which every
constructor made here is, give tag, object count and scalar length
from one header. Runner text 36.2 to 31.4 MB.

Not kept: reading a constructor's identity word inline instead of
through `leanox_get_id`, with an OCaml range test for scalar addresses
in place of `Z.numbits`: Array.Lemmas instructions -0.9%, cycles
+0.9%; HashMap.Basic within 0.3%.

Also not kept: the same single header read in `write_bits` (scalar
writes, rarer than reads): Array.Lemmas instructions -0.3%, cycles 0;
HashMap.Basic -0.5%, +2.2%.

## 2026-12-20 · Extern arguments as leaves, not unpacked views: mixed

The general extern path (`Ir_eval.invoke`'s `strip`) unpacks each
compacted constructor argument one level (`view`, a heap copy) though
the accessors read compacted views in place. Passing `leaf v` instead
(only strings, numbers and arrays decoded) passed the suites;
tools/ab-front.sh: instructions -1.5% / -0.4% / -0.9% and cycles
+0.3% / +0.6% / -1.8% on Array.Lemmas / HashMap.Basic / Balancing.
Reverted, with no consistent cycle win. The call protocol itself
(argument list, strip, option result) is about 2-3% of single-domain
time on Array.Lemmas; most time under these externs is their own work
(Ir_expr instantiate and abstract, Ir_mvars, Ir_env lookups).

Also mixed: starting `Ir_expr.replace`'s cache at 128 entries instead
of 16 (its resizes are 0.7% of single-domain time on Array.Lemmas):
cycles -1.9% Array.Lemmas, -1.2% Balancing, +1.7% HashMap.Basic,
instructions within 0.4%. Kept 16.

## 2026-12-20 · No float-array test on fields and array buffers

Reading `Expr.getAppFn`'s machine code showed every field read testing
for a flat float array (`ldrb` of the header tag, compare with 254, a
float-boxing path): `Obj.field` must, for an arbitrary block.

| Change | Array.Lemmas instr / cycles | HashMap.Basic | Balancing |
| --- | --- | --- | --- |
| fields as a pointer array (963cb66) | -1.4% / -2.1% | -0.7% / -3.4% | -0.9% / -0.5% |
| Varray elements `value non_float` (8ea4ec6) | -0.2% / -2.2% | 0 / -1.1% | -0.1% / -1.4% |

Runner text 31.4 to 29.9 MB with the first.

Also not kept: passing word externs their value arguments without
`leaf` (ptr_addr testing for a constructor itself before decoding a
leaf), which removes a `block_leaf` call from each pointer-equality
test: instructions within 0.4%, cycles +1.0% / +0.4% / +1.1%
(Array.Lemmas / HashMap.Basic / Balancing).

## 2026-12-20 · Branching on comparisons; heartbeat charges are free

182f406 branches on a comparison cased on at once instead of on the
tag of a boxed Bool (2,725 sites): instructions -0.1% to -0.4%, cycles
-0.4% / -2.3% / -0.5% (Array.Lemmas / HashMap.Basic / Balancing).

A scratch runner without the heartbeat charge at constructor
allocations (13,362 of 13,935 `Ir_eval.alloc` sites): Array.Lemmas
instructions and cycles within 0.05%. Heartbeats cost nothing
measurable; they stay as they are.

Uncharged unlimited fuel, recorded on 2026-12-19 as within the 8-domain
noise, measured with tools/ab-front.sh: instructions -1.25% / -0.6% /
-0.45%, cycles -2.7% / -0.4% / -0.75% (Array.Lemmas / HashMap.Basic /
Balancing). Kept (bd8d2d4); `--calls` reports "uncounted steps" for an
unlimited budget.

## 2026-12-20 · Where compiled time goes, by Lean subsystem

A runner generated with `LEANOX_AOT_PROFILE=1` (lib/ir_prof.ml) keeps a
shadow stack of compiled Lean functions per domain (a pool fiber's
frames leave the stack while it awaits) and samples every stack each
millisecond from a sampler domain; time blocked on a task is not
charged. Self time includes the runtime and collector work a function
causes; inclusive time counts each function once per sample. Normal
runners contain none of it. On one domain (`LEANOX_MAX_DOMAINS=1`),
inclusive share of compiled-code samples:

| Subsystem                           | Array.Lemmas | Balancing | HashMap.Basic |
|-------------------------------------|-------------:|----------:|--------------:|
| Kernel check (native LeanOx)        | 13.5% | 19.8% |  4.8% |
| Simp (`simpImpl`)                   | 34.8% | 24.5% |  0.2% |
| isDefEq (`isExprDefEqAuxImpl`)      | 24.2% | 19.6% |  5.6% |
| inferType                           |  6.4% |  7.8% |  3.9% |
| DiscrTree matching                  |  4.5% |  6.0% |  0.0% |
| Typeclass synthesis                 |  4.5% |  1.7% |  6.9% |
| whnfCore                            |  4.3% |  3.2% |  1.2% |
| instantiateMVars                    |  3.5% |  2.6% |  1.1% |
| Name.quickCmp (self)                |  4.2% |  2.9% |  3.2% |
| LCNF compiler                       |  0.7% |  3.7% | 36.8% |
| Parser                              |  2.9% |  0.5% |  3.0% |

The subsystems overlap (simp calls isDefEq). Self time is flat: no
compiled function but the kernel's caller reaches 2.2%, so translating
single functions by hand would not pay; whole subsystems might:
isDefEq with whnfCore and inferType (Lean's Meta core), simp with its
DiscrTree, and the LCNF compiler where code is generated.

The same profile over eight more modules (inclusive %, one domain):

| Module              | kernel | simp | isDefEq | inferType | whnfCore | DiscrTree | synthInst | LCNF |
|---------------------|------:|-----:|------:|-----:|-----:|----:|-----:|-----:|
| BitVec.Lemmas       | 24.9 | 25.3 | 24.6 | 5.1 |  5.0 | 3.5 |  6.9 |  0.2 |
| Int.DivMod.Lemmas   | 22.6 | 16.8 | 21.8 | 4.8 |  4.9 | 2.1 |  7.9 |  0.5 |
| List.Lemmas         |  7.3 | 35.6 | 23.2 | 6.7 |  3.9 | 3.9 |  5.6 |  0.9 |
| Nat.Lemmas          | 24.1 |  7.4 | 18.0 | 4.4 |  3.5 | 0.8 | 10.0 |  1.0 |
| Vector.Lemmas       | 10.1 | 34.9 | 28.6 | 6.5 |  5.5 | 4.8 |  9.4 |  0.2 |
| HashMap.Lemmas      |  6.0 |  2.1 | 39.0 | 6.0 | 14.9 | 0.3 | 10.6 |  0.3 |
| Lean.Elab.App       |  4.5 |  0.0 |  5.0 | 3.0 |  4.9 | 0.0 |  6.1 | 68.2 |
| Lean.Meta.ExprDefEq |  4.8 |  0.0 |  4.1 | 3.4 |  5.2 | 0.0 |  5.0 | 67.6 |

Front-end sources are dominated by the LCNF compiler (its simp and
inliner about half of that), lemma files by simp and isDefEq. The
ratio to stock (`lean -j 1`) is alike for both kinds: Lean.Elab.App
22.3 s / 5.9 s, 212G / 31G instructions; List.Lemmas 22.2 s / 5.3 s,
165G / 29G. So no subsystem runs unusually badly here; a native
translation would pay in proportion to its share: Meta's isDefEq,
whnf and inferType (25–45% of lemma files), simp (up to 36%), and LCNF
(about two thirds of definition-heavy files).

## 2026-12-20 · Start-up is a fixed 2.5 s and 780 MB per process

A file with only `import Lean` and one theorem (one domain, `-j 1`):
stock Lean 1.3 s, 5.5–6.2G instructions, 1.12 GB; LeanOx 3.1–6.3 s, 28G
instructions, 1.86 GB. With no import at all: stock 0.22 s, 1.28G,
251 MB; LeanOx 4.5 s, 13.5G, 1 GB. (Corrected 2026-12-20: the first
stock figures, 0.25 s and 56 MB, came from a run that failed at once,
`lean` resolving to elan's default toolchain outside the repository;
name the 4.37.0 binary.)
Before any elaboration the runner links the front end's IR, the closure
of `Lean`: 2,484 modules (`--root Lean --init Lean --calls` an empty
file: link 1.8–3.0 s, init 0.4–0.6 s, 9–10G instructions, 780 MB).
Every Mathlib module pays it, about 5% of an average module there,
more on small ones, and 16 workers hold 16 copies.

Where link goes (sampled): mapping three files per module (`.ir`,
`.ir.sig`, and the public `.olean` read only for the export and init
attributes): open, mmap and first-touch faults, about 0.8 s; decoding
every declaration's name into an OCaml string for the index
(`Olean_decode.name`), about 0.45 s; the collector for what both
allocate, about 0.35 s. Call-site counts on List.Lemmas also showed
47M generic `Ir_eval.call_site` calls, 25M of them closed constants,
a bound of about 1–3% for a direct path, not pursued.

Kept: the link cache (e829596, lib/ir_link.ml). Link 1.2 s to 0.4 s,
start-up to the first elaboration 2.5 s to 0.85 s and 893 MB to 554 MB;
instructions -2.0% / -14.8% / -1.8%, cycles -0.9% / -12.3% / -0.6%
(Array.Lemmas / HashMap.Basic / Balancing). A trivial `import Lean`
file still takes about 2.7 s (stock 1.3 s): initializing 2,484 modules
(0.4 s), mapping the imports' .olean files, and importing extension
state, where the LCNF specialization cache compares equal keys from
different modules in full (`Ir_expr_compare.equal_node`, about 0.3 s).

Kept: comparing compacted expressions in place (e37e10d). `import Lean`
file: 29.7G to 27.1G instructions. With both changes, LeanOx against
stock (`-j 1`): no import 1.3 s / 10.1G / 800 MB against 0.22 s / 1.28G
/ 251 MB; `import Lean` about 3.1 s / 27G / 1.98 GB against 1.3 s /
5.9G / 1.12 GB. Resident mappings of the import: `.olean.private`
386 MB, `.ir` 314 MB (3,375 mappings for 2,484 modules: the link and
Lean's own import each map a module's `.ir`), `.olean` 235 MB, heap
280 MB.

Kept: UInt8 fields without type dispatch (121eaa4): cycles -1.6% /
-1.6% / -1.0%. Not kept: comparing two compacted names in place
(Region.graph_equal at the top of name_eq): instructions +2.3% / +0.4%
/ +0.7%, cycles +1.1% / +0.3% / +0.3%. Most name comparisons have a heap
name on one side; testing both sides for a compacted region costs more
than the copied components it saves.

## 2026-12-20 · Headline at 8 threads (121eaa4, local Mac)

Stock Lean 4.37.0 (`lean -j 8`, the binary named by path) against the
runner (`-j 8`), one run each; wall, peak resident, instructions:

| Module              | stock               | LeanOx                 | time × |
|---------------------|---------------------|------------------------|-------:|
| Array.Lemmas        | 2.23 s, 414 MB, 41.7G  | 10.95 s, 2.4 GB, 315G  | 4.9 |
| DTreeMap Balancing  | 3.54 s, 450 MB, 47.8G  | 14.98 s, 2.4 GB, 317G  | 4.2 |
| HashMap.Basic       | 0.25 s, 147 MB, 2.1G   | 1.96 s, 900 MB, 19.3G  | 7.8 |
| List.Lemmas         | 1.82 s, 341 MB, 29.6G  | 7.65 s, 1.8 GB, 225G   | 4.2 |
| Nat.Lemmas          | 1.26 s, 283 MB, 18.5G  | 6.52 s, 1.7 GB, 189G   | 5.2 |
| Int.DivMod.Lemmas   | 1.80 s, 363 MB, 28.9G  | 7.62 s, 1.9 GB, 217G   | 4.2 |
| HashMap.Lemmas      | 1.59 s, 290 MB, 19.5G  | 6.13 s, 1.3 GB, 98.7G  | 3.9 |
| Vector.Lemmas       | 2.19 s, 328 MB, 30.2G  | 9.14 s, 1.7 GB, 221G   | 4.2 |
| BitVec.Lemmas       | 6.59 s, 728 MB, 93.3G  | 21.46 s, 3.4 GB, 584G  | 3.3 |
| Lean.Elab.App       | 3.56 s, 441 MB, 30.7G  | 17.51 s, 1.8 GB, 213G  | 4.9 |
| Lean.Meta.ExprDefEq | 2.18 s, 304 MB, 18.0G  | 10.69 s, 1.5 GB, 125G  | 4.9 |

Time 3.3–5.2× stock (7.8× on the smallest, where start-up weighs
most), instructions 5–10×, memory 4–6×.

Memory of Array.Lemmas at 8 threads (vmmap mid-run): 2.1 GB resident,
of which the OCaml heap 1.3 GB, `.ir` mappings 231 MB, malloc 205 MB,
`.olean` 28 MB; stock's whole process peaks at 414 MB. On one domain
the live major heap at exit (LEANOX_ALLOC_PROFILE, mapped files
excluded) is about 0.5 GB and spread out: the unmarshalled link cache
(every declaration name a string, 4.9%), decoded IR names and bodies
(Decode.Make.name, Ir_decl, about 10% together), the kernel's decoded
terms (Decode.Make.expr, about 6%), Varray buffers (about 6%). The rest
of the resident heap is the collector's slack at its default space
overhead, which was measured before and kept for its memory cost.

Kept: memcmpStr comparing in place (a4a4f5a), cycles -2.1% / -0.3% /
-1.1%. Not kept: passing an extern's argument list through when every
argument is kept and none is compacted (Ir_eval's strip), cycles +1.5%
/ +0.1% / +1.9% (List.Lemmas / Array.Lemmas / HashMap.Basic): the extra
walk costs what the saved list cells did. The baseline's List.Lemmas
instructions differed by 5% between two sessions of runs (163.9G,
155.9G), so compare only within one session.

## 2026-12-20 · Compile 773 more functions (4,773)

A temporary counter on interpreted calls (Ir_eval.invoke, Code state)
over Array.Lemmas, List.Lemmas, HashMap.Basic, Balancing and
Lean.Elab.App found a few million interpreted calls per module, thin:
the hottest 36,751 calls on Array.Lemmas, 564,900 on Elab.App. The
original ranking took lemma files only, so LCNF (which a front-end
source compiles) and some `_boxed` wrappers of compiled functions
stayed interpreted. The top 300 of each module, ranked by summed share,
gave 773 functions not yet compiled; frontend.txt now holds 4,773. The
runner grows from 67.8 to 71.1 MB.

tools/ab-front.sh, one domain, against a4a4f5a:

| Module | Instructions | Cycles |
| --- | ---: | ---: |
| Init.Data.List.Lemmas | -2.2% | -3.0% |
| Init.Data.Array.Lemmas | -1.2% | -1.6% |
| Std.Data.HashMap.Basic | -1.3% | -0.5% |
| Lean.Elab.App | -4.1% | -3.7% |

A second count on the 4,773-function runner, over seven modules (adding
Lean.Meta.ExprDefEq and Init.Data.BitVec.Lemmas): 0.17M to 2.8M
interpreted calls per module over about 17,000 functions. The next
1,000 by summed share cover 71–89% of those calls; frontend.txt now
holds 5,773 and the runner is 77.3 MB. Against 09f8c45, cycles -2.2% /
-1.4% / -1.8% / -2.0%, instructions -2.9% / -1.1% / -2.0% / -1.6%
(List.Lemmas / HashMap.Basic / Elab.App / ExprDefEq).

A third round ranked by interpreted steps instead of calls (a
temporary counter in Ir_eval.run on the 5,773-function runner):
interpreted steps were 3.2M (HashMap.Basic) to 91M (Elab.App) per
module, concentrated in LCNF specialization and normalization on the
front-end sources. The next 1,000 by summed step share cover 72% of
Elab.App's and 67% of ExprDefEq's; frontend.txt now holds 6,773 and the
runner is 93.5 MB. Against 4979304:

| Module | Instructions | Cycles |
| --- | ---: | ---: |
| Lean.Elab.App | -5.0% | -4.4% |
| Lean.Meta.ExprDefEq | -4.5% | -3.5% |
| Init.Data.List.Lemmas | -1.2% | -0.8% |
| Std.Data.HashMap.Basic | -0.3% | -1.3% |

## 2026-12-20 · ptrEq without claiming identities

Lean compiles `ptrEq a b` (Name.quickCmp's first test, and 617 other
sites in the compiled front end) as ptrAddrUnsafe of each side and
USize.decEq. Our address gives a heap constructor a fresh identity the
first time it is asked (an atomic compare-and-set), so every name
comparison claimed identities for both names: Ir_value.address and the
atomic took 3.6% of Elab.App. The generator now turns the three
instructions, when the addresses are used for nothing else, into
Ir_value.same_address: physically equal, or neither an unclaimed heap
constructor (whose fresh address would equal no other) and the
addresses equal. test/ir_expr_equal_test.ml checks it against address
over compacted objects, views, fresh constructors and scalars.

| Module | Instructions | Cycles |
| --- | ---: | ---: |
| Lean.Elab.App | -4.0% | -3.6% |
| Lean.Meta.ExprDefEq | -3.5% | -2.3% |
| Init.Data.List.Lemmas | -0.2% | -0.7% |
| Std.Data.HashMap.Basic | -1.0% | -0.7% |

Unpacking a compacted constructor in one allocation (Lean_obj.init_ctor,
fields read from the region and scalar words copied from it, instead of
a field array, a scalar string and the constructor): cycles -0.5% /
-0.7% / -0.8% / -0.2% (List.Lemmas over five rounds / Array.Lemmas /
Elab.App / HashMap.Basic). Small, but it removes two allocations and
map_ctor now shares init_ctor. A three-round List.Lemmas A/B first
showed +2.1%: noise of that module, as the five-round rerun shows.

## 2026-12-20 · Link cache per build; A/B runs no longer relink

The link cache file was named by its roots and search path only, and
its prologue holds the writer's identity (executable and stamp). Two
builds run in turn, as every tools/ab-front.sh comparison does, each
rejected the other's file, relinked (about 4G instructions and 300 MB)
and overwrote it. Every A/B since e829596 paid that in both arms: the
comparisons were fair, but noisier, and on small modules the
percentages are diluted (HashMap.Basic per run: 20.4G with the relink,
16.0G without). The file name now carries the identity; writing one
keeps the most recent other build's file for the same closure and
removes the rest (Cache_io.sweep, which Store_cache's eviction now
uses too). Two copies of one runner, interleaved over five rounds:
16.029G / 16.018G on HashMap.Basic and 146.782G / 146.779G on
List.Lemmas, where the relinking runs had varied by up to 5%.
The compactor's written-object table also moves from the polymorphic
Hashtbl to Ir_value.Addresses (int keys, no C hash or compare).

## 2026-12-20 · Headline at 8 threads (519ece5, local Mac)

The same eleven modules, one run each, after the compiled-function
rounds, same_address, the one-allocation unpack and the per-build link
cache; stock's figures are the 121eaa4 table's. Wall (121eaa4 → now),
stock, ratio; then instructions and peak memory now:

| Module | LeanOx wall | stock | × | instructions, memory |
|---|---|---:|---:|---|
| Array.Lemmas | 10.95 → 8.72 s | 2.23 s | 3.9 | 273G, 2.1 GB |
| DTreeMap Balancing | 14.98 → 15.18 s | 3.54 s | 4.3 | 289G, 2.3 GB |
| HashMap.Basic | 1.96 → 1.81 s | 0.25 s | 7.2 | 17.6G, 0.9 GB |
| List.Lemmas | 7.65 → 6.85 s | 1.82 s | 3.8 | 215G, 1.7 GB |
| Nat.Lemmas | 6.52 → 6.06 s | 1.26 s | 4.8 | 158G, 1.7 GB |
| Int.DivMod.Lemmas | 7.62 → 7.22 s | 1.80 s | 4.0 | 216G, 1.9 GB |
| HashMap.Lemmas | 6.13 → 5.41 s | 1.59 s | 3.4 | 90.9G, 1.3 GB |
| Vector.Lemmas | 9.14 → 8.08 s | 2.19 s | 3.7 | 206G, 1.7 GB |
| BitVec.Lemmas | 21.46 → 19.16 s | 6.59 s | 2.9 | 517G, 3.3 GB |
| Lean.Elab.App | 17.51 → 14.14 s | 3.56 s | 4.0 | 177G, 1.8 GB |
| Lean.Meta.ExprDefEq | 10.69 → 8.84 s | 2.18 s | 4.1 | 105G, 1.5 GB |

Single runs vary about 6% here; Balancing did not move.

Balancing scales like stock: 24.9 / 15.6 / 14.0 s at 1 / 4 / 8 domains
(stock 5.8 / 3.4 / 3.4 s), so the file allows about 2x either way. Our
instructions grow with domains, 248G to 296G (stock flat at 48G); at 8
domains promotion work (oldify_one, try_promote, oldify_mopup) is about
12% of busy samples, twice its single-domain share, since a minor
collection stops every domain. Not kept, a repeat of the earlier
"Replace: keep unchanged nodes out of the cache" entry with the same
outcome: answering Ir_expr.replace's unchanged subterms before its cache:
cycles -1.2% / +1.0% / +0.7% / -0.7% on one domain (Balancing /
List.Lemmas / Elab.App / HashMap.Basic), and no change on Balancing at
8 domains over three interleaved rounds.

LEANOX_ALLOC_PROFILE reads mapped files as allocations: on Balancing
the same 4,695 samples (about 47M words, the mapped .ir and .olean
bytes) appear under Unix.map_file in the allocation, promotion and live
rankings, 11.8% of "promoted" and 36% of "live". It is memprof's
accounting, not heap: Unix.map_file allocates its block with
caml_alloc_custom(.., 0, 1), no memory pressure. Read those rankings
without that line; earlier live-heap shares overstate the heap by it.
Excluding it, promotion on Balancing is Ir_expr.replace (its cache and
the expressions it rebuilds, about 19%), kernel term interning (about
13%, long-lived by design) and Varray buffers (about 8%). A minor heap
of 2M words at 8 domains: cycles 99.6–101.3G against 100.0–100.8G over
three interleaved rounds, memory +3%; no change, as at one domain.

## 2026-12-20 · Compiled code charges steps on calls only

Lean IR loops only through calls: a join point's body is checked
without the join point in scope (IR Checker, `jdecl`), and each
generated join point is a plain OxCaml `let`, so jumps only go forward.
The step at every jump (2026-12-18 entry) therefore bounds nothing that
the step at function entry does not; compiled code now charges entries
only, and a budget still ends any unbounded computation. Suites and
oracle pass (test/aot/check.py's call counts are unchanged).
tools/ab-front.sh on one domain against 519ece5, three rounds:

| Module | Instructions | Cycles |
|---|---:|---:|
| DTreeMap.Internal.Balancing | -1.0% | -2.9% |
| List.Lemmas | -1.0% | -3.6% |
| Lean.Elab.App | -0.5% | -1.8% |
| HashMap.Basic (5 rounds, both orders) | -0.5% | -2.7% |

Cycles fall more than instructions: the check kept the machine live
across branches and lengthened every case arm. Dropping the entry
charge as well would save 4.0% / 5.5% cycles (Balancing / List.Lemmas),
but the per-call budget is a tested feature (`--fuel`), so it stays.

Bounded, not built: `EST.Out` result boxes are 34-36% of compiled
code's fresh constructors (42M of 126M on Balancing, 34M of 92M on
List.Lemmas) but about 2% of minor words, so an unboxed result
convention would save little.

Also bounded: heartbeat counting (`incr m.beats` per fresh constructor,
a store OCaml 5 precedes with `dmb ishld` on arm64). A scratch runner
counting nothing: cycles -0.5% / +0.3% (Balancing / List.Lemmas), so
the barrier is not a cost and the counter stays as it is.

## 2026-12-20 · Direct calls to the hot Expr externs: fewer instructions, same cycles

Compiled code reached Ir_expr's and Ir_mvars' externs (eqv,
instantiate*, abstract*, loose-bvar shifts, instantiateMVars) through a
call site, an argument list, `strip` and an option result. A typed
table (Ir_extern_direct) let 249 call sites call the same functions
directly with a context cached in the machine. tools/ab-front.sh
against 1864a7c, three rounds, one domain: instructions -2.7% / -1.4%
/ -0.5%, cycles +0.5% / -0.9% / 0.0% (Balancing / List.Lemmas /
Elab.App). Reverted: as with strip's pass-through and leaf arguments
(2026-12-20 entries), the call protocol's instructions are not where
the cycles go.

Also not code size: the jump-step change shrank the runner's text 11.5%
(41.8 to 37.0 MB), so a smaller runner was tested alone. Every case's
`fail "%s: missing IR branch"` arm (38,476 of them) and every
unreachable point called one out-of-line function instead of building a
format inline: text -2.8% (35.97 MB), cycles +1.2% / +0.7% / -0.5%
(Balancing / List.Lemmas / Elab.App, three rounds). Reverted.

## 2026-12-20 · Bound on a new value representation

What a redesign (a field read of one load, in-place updates where a
value is unique) could remove, from the single-domain native profiles
(self time; List.Lemmas / Elab.App / Balancing at 8 domains):

| Part | Share |
|---|---:|
| Value runtime, all (Ir_value, Lean_obj, Ctor_shapes, Compact, Varray) | 15.8% / 23.8% / 17.9% |
| of which compacted-view reads (block_leaf, layout, object_at, unpack, packed_*) | ~5% / ~9% / ~5% |
| of which identities (address, known_address, address tables) | ~3% / ~4% / ~4% |
| of which arrays (Varray) | ~1.5% / ~2.5% / ~1.8% |
| In-place reuse (no reset/reuse pairs in the IR; 2026-12-20 entry) | at most 1-2% |

So even removing half of the value runtime and all reuse allocations
would save about 10-15% of time, not the several-fold gap to stock
(cycles 6.1x). That gap is the sum of generated code (25-34% of our
time, itself about twice stock's whole run), the collector (14-24%),
the value runtime and the OxCaml runtime (9-15%): the cost of running
Lean's IR over generic OxCaml values, spread everywhere. Neither 1:1
ports keeping Lean's layout (about 5-10% for the Meta core) nor this
redesign changes the single-thread picture by itself.

## 2026-12-20 · First native port (instantiateBetaRevRange): correct, no win

50da1a7 adds native ports: a table of Lean functions ported by hand
(lib/native_ports.ml), compiled as calls to the port, and a checking
build (LEANOX_AOT_NATIVE_CHECK=1) that runs port and generated body on
every call. The first port, Expr.instantiateBetaRevRange (InferType,
0.4-0.8% inclusive), keeps Lean's cache keyed by Expr.equal and Lean's
argument order (its two traversals share the cache and differ on
bound-variable heads, so both decide results): 0 differences over
131k+ calls on List.Lemmas and Balancing and 65k on Elab.App. Against
1864a7c, five rounds in both orders: Balancing instructions -1.2% both
times, cycles +0.3% / +0.4%; List.Lemmas cycles +0.5% / +1.3%.
Reverted. Like direct extern calls and every instruction-only cut
today, a port over Lean's values removes instructions, not cycles.

## 2026-12-20 · Where cycles go, and the runner's start-up

CPU Counters (xctrace, CPU Bottlenecks) on HashMap.Basic, one domain:
LeanOx useful 38%, processing 19%, delivery 27%, discarded 16%; stock
Lean 4.37 useful 30%, processing 10%, delivery 43%, discarded 18%. We
retire 8x stock's instructions (16.2G vs 2.0G) at better IPC, which is
why removing cheap instructions moved no cycles today.

An empty module with HashMap.Basic's imports costs 2.6G cycles against
stock's 0.17G: about 46% of our HashMap.Basic run, paid by every
per-module process. With a warm link cache, eight domains: closure and
index 0.13 s, the selection check 0.29 s (14,515 entries, each decoding
its declaration and marshalling it for comparison, on one domain), Lean
initialization 0.36 s (0.25 s on one domain).

The selection check now runs on all the run's domains (modules decode
under their own locks). Link on eight domains 0.43 -> 0.20 s; empty
module compile, six alternating runs, 0.89 / 0.89 -> 0.73 / 0.73 s
(min / median). One domain is unchanged.

Bound for one process compiling many modules: 20 Lean library modules
(every 97th under Init, Std, Lean), 8 domains, each compiled in full
and as an empty module with the same header. Wall 37.48 s in all, of
which start-up 16.79 s (45%); a typical module takes 1-3 s with
0.7-0.9 s of start-up. Linking once and compiling modules in turn in
one process would remove most of that 45% for libraries of small
modules (less for Mathlib's larger ones).

## 2026-12-20 · One process compiles many modules: -38% on 20 modules

`aot_run --compile-many FILE` links and initializes once, then runs
Lean's shellMain for each line's SOURCE OUTPUT in turn. shellMain ends
in IO.Process.exit; in this mode that extern raises Ir_os.Exit_requested,
caught per module (Lean code between unwinds without running, as at a
real exit). The same 20 sampled modules, 8 domains: 37.48 s as 20
processes, 23.30 s in one (-38%, against the 45% bound). compare_modules
against stock 4.37: 0 different in 20 modules (1,430 declarations,
2,756 IR declarations). Separate runs are not byte-identical either
(async elaboration order at 8 domains), so byte equality is not the
test. Modules run in turn: module-level parallelism in one process, and
a build driver using it, are next.

tools/build_many.py drives long-lived runners (`--compile-many -`,
reading modules from stdin and reporting `leanox-done STATUS SOURCE` on
stderr) over a module DAG. Std's HashMap, DHashMap and HashSet modules
without lemmas or DecidableEquiv (20 modules, outputs in a symlink
overlay of stock Std), 2 workers x 4 domains: 15.05 / 16.73 / 14.90 s
against 18.70 / 19.41 s with a fresh runner per module (--fresh): about
-15%, less than the 38% of an independent sequence because the chain
through Internal.WF dominates and fresh start-ups overlap other work.
compare_modules: 0 different (1,793 declarations, 2,360 IR).
Lean resolves a package from the first search-path entry holding its
directory, so a partial output tree must overlay the rest of the
package.

Std.Data.Iterators without lemma files (27 small modules, 2,285 lines),
4 workers x 2 domains, --recycle 8, two alternating rounds: 5.01 / 3.69 s
against 8.63 / 8.51 s with a runner per module (--fresh), about -50%.
compare_modules: 0 different (361 declarations, 380 IR) in both rounds.

## 2026-12-20 · Projection-chain fusion for compacted views: no case

Each pointer read out of an imported .olean makes a `Packed` view
(about 4 words). Balancing, one domain, temporary counters: 59.7M views,
47.9M of them from field reads on views; about 6% of its minor words,
matching the 5.7% sampled earlier. Statically, of 41,314 field
projections in the generated front end, 66% read a projection's result,
but only 206 (0.5%) have a result used solely by further reads: nearly
every view escapes into a call, a constructor or a result. Fusing
projection chains in the generator would therefore remove almost none
of them. Removing views means a value encoding for a compacted object
without a host block; Lean's small scalars occupy every OCaml int, so
that is the value-representation redesign bounded at 10-15% above, not
a generator change.

Std without lemma files (402 modules) through build_many.py, 4 workers
x 2 domains, --recycle 8: 197.46 s wall, 402 built; compare_modules
against stock 4.37: 0 different (28,755 declarations, 37,696 IR). The
first try failed 188 modules: a module waited only for the rebuilt
modules it imports directly, not for those imported through prebuilt
ones (the stock lemma files); the driver now follows imports through
modules outside the set by their sources.
The same 402 modules with a runner per module (--fresh), same workers
and nice: 267.53 s against 197.46 s (-26%; one run each, so treat as
indicative).

Lean's own Lean package (all 1,301 modules of src/lean/Lean) through
build_many.py on the development Mac, 4 workers x 2 domains, --recycle
8, nice, over a symlink overlay of the stock package: 690.12 s wall,
1,301 built; compare_modules against stock 4.37: 0 different (102,274
declarations, 331,142 IR declarations).
The same 1,301 modules with a runner per module (--fresh), same
workers and nice: 984.77 s against 690.12 s (-30%; one run each).
Restart interval, same 402 Std modules, one run each: --recycle 2
224.34 s, 8 197.46 s, 32 292.30 s (slower than a runner per module,
267.53 s). The retained imports cost time as well as memory: a runner
slows as its heap grows. 8 stays the default; fixing the leak is worth
more than tuning it.

## 2026-12-20 · Long-lived runners after the leak fix (b46dcf4)

Same 402 Std modules, 4 x 2, nice, one run each, runner at b46dcf4:
--recycle 8 192.27 s, 32 185.82 s, never 210.50 s (before the fix: 8
197.46 s, 32 292.30 s). compare_modules after the never-restarted
build: 0 different (28,755 declarations, 37,696 IR). The large
slowdown is gone; a runner that never restarts is still about 13%
slower than one restarted every 32 modules, so something smaller still
grows with a runner's age. The default stays 8 until that is found.

After 8d8dac8 (kernel caches scoped to one module), same Std run,
interleaved: never restarted 197.56 / 181.53 s, restarted every 32
modules 182.73 / 175.13 s (minimums 4% apart, against 13% before);
0 different from stock. The driver's default interval is now 32.

Promotion ranking rechecked at 8d8dac8 (Balancing, -j1, rate 1e-4):
10.1% of 3.55G minor words promoted; excluding mapped files, the same
three sources as above (Ir_expr.replace and its cache, kernel term
interning, Varray buffers), each already tried. No new lever.

## 2026-12-20 · Std against stock Lean over the same DAG

build_many.py --stock runs stock `lean -j 2 -o` (4.37.0) per module
over the same dependency graph and workers. Std without lemma files,
402 modules, 4 workers x 2 threads, nice, development Mac, interleaved:
stock 37.06 / 36.83 s, LeanOx (runner at 8d8dac8, recycle 32) 178.16 /
177.88 s: 4.8x stock. Stock's outputs match the installed library (0
different, 28,755 declarations). This is the whole-library figure to
improve; the single-module gap (cycles about 6x) is its source, since
start-up is already shared.

Not built: several modules at once inside one runner. Its per-module
state is process-wide (the persistent roots that with_lifetime
restores, the kernel cache generation), and Lean's front end keeps
process-global references and never elaborates two modules in one
process upstream (the server runs a process per file). Worker
processes already fill the cores, and mapped .olean pages are shared
between them by the OS.
The Lean package, 1,301 modules, same setup, one run each: stock
168.24 s, LeanOx 654.63 s (3.9x); LeanOx's outputs 0 different from
stock (102,274 declarations).

Std, 402 modules, by split of the Mac's 8 performance cores between
workers and threads per module (one run each, nice):

| Workers x threads | Stock | LeanOx | Ratio |
|---|---:|---:|---:|
| 8 x 1 | 34.76 s | 145.59 s | 4.2x |
| 4 x 2 | 37.06 s | 178.16 s | 4.8x |
| 2 x 4 | 58.16 s | 251.19 s | 4.3x |
| 1 x 8 | 104.70 s | 545.62 s | 5.2x |

Threads inside a module help LeanOx no more than they help stock: from
8 x 1 to 1 x 8 stock slows 3.0x and LeanOx 3.7x. On this workload the
parallelism is between modules, which both use equally; the gap is
single-module cost, and only lowering it narrows the ratio. 8 x 1 is
the best split for both.

## 2026-12-20 · Where a library build's time goes (30 Lean.Meta modules)

Time Profiler over one runner compiling 30 Lean.Meta modules (-j1,
stock imports, 51k samples). Self time: the collector about 20%
(marking 6%, promotion 5-6%, sweeping 1.4%); compacted-object reads
about 11% (block_leaf 2.4, layout 1.7, object_at 1.5, unpack 1.4,
word 1.1, packed_bits 1.0, packed_field 0.8, u64_of 0.8, packed_tag
0.7); name comparison about 4% (Name.quickCmpImpl 2.0, Ir_expr_compare
name_eq 1.6); the evaluator's call protocol (run, strip, invoke) about
4.4%. The hottest Lean function, Name.quickCmpImpl, already compiles to
one same_address test, two tag tests and two hash-word reads: its cost
is those reads on compacted names, not its code, so a hand port would
not remove it. The lever this points at is the representation of
compacted objects (reads without a view, and the views' share of
promotion), not ports of Lean functions.

Bound on validating compacted regions once instead of at each read: a
measurement-only runner with the per-read checks removed (layout's
tag and size tests, field's bound, locate's alignment; unsound, not
kept), three interleaved one-domain runs against 8d8dac8: InferType
instructions -2.6%, cycles -0.6%; Balancing -2.0%, -0.7%. The checks
are cheap compared with the reads themselves; load-time validation
would not pay for its walk. They stay.
The Lean package at 8 x 1, the best split for both on Std: stock
137.08 s, LeanOx 470.91 s (3.4x, against 3.9x at 4 x 2); 0 different
from stock (102,274 declarations).

## 2026-12-20 · Frozen images, first prototype (LEANOX_IMAGES, off by default)

lib/image_stubs.c translates each compacted region, once, into OxCaml
values outside the collected heap (FROZEN-IMAGES.md); Ir_region reads
roots from the image when every dependency is an image. `import Lean`:
1,288 regions translated, 3 refused, 1.05 s on one thread.

- Correct: InferType 0 different (168 declarations, 415 IR); Std's
  402 modules 0 different (28,755 declarations, 37,696 IR).
- Per module, translation excluded (InferType repeated in one runner,
  -j1, three interleaved rounds): 2.33-2.43 s without images,
  2.05-2.14 s with them, 12-14% faster.
- Whole Std build, 8 x 1, two interleaved rounds: 144.21 / 148.99 s
  without, 141.31 / 138.94 s with (2-7%). Each runner pays about a
  second of translation, and most Std modules are small.

- The Lean package, 1,301 modules, 8 x 1, one run each: 473.77 s
  without, 447.52 s with images (-5.6%; 470.91 s without earlier); 0
  different from stock (102,274 declarations, 331,142 IR).

Translation is not why the whole-build gain is below the per-module
one: at 8 x 1 about 16 runner starts cost about 16 s of CPU out of
about 1,100 core-seconds on Std. Whole libraries spend less of their
time reading imported objects than InferType does. So images give
about 5% on library builds as they stand; the remaining cost of
imported reads, now plain loads, is no longer the lever.
- Memory, InferType, one domain, two runs each: peak RSS 0.97 GB
  without, 1.61 GB with images; footprint 0.57 GB without, 1.01 GB with
  (+0.44 GB private memory a runner, the size the census predicted).
- Several domains reading images: Std with images at 4 x 2 165.84 s
  (178.16 s without, earlier) and 1 x 8 531.72 s (545.62 s without,
  earlier), both 0 different from stock (28,755 declarations, 37,696
  IR). Images stay behind LEANOX_IMAGES until the many-core
  comparison on Morrobay decides them.
- x86_64 (Morrobay, niced, busy machine, correctness only): Std with
  images, 4 x 1, 402 built, 0 different from stock (28,755
  declarations, 37,696 IR). Images hold on both architectures.

## 2026-12-20 · After images: leaf inline, translation by dense index

Profile of the 30 Lean.Meta modules with images on: block_leaf 2.8%
of self time (every non-immediate field read through `leaf` called it,
though only a host block, tag 0, can be compacted or an image leaf),
and the translator's binary searches (`find`, `resolve`) 2.4%.

- `leaf` returns any block whose tag is not 0 after one header read.
  Three interleaved one-domain runs: InferType instructions -1.4%,
  cycles -0.7%; Balancing -2.5%, -1.1%.
- Translation resolves a pointer into the region being translated
  through a dense index by offset (freed afterwards), not a binary
  search. A one-module compile pays the whole translation, so images
  had made InferType's single compile 13.0G cycles against about 10.0G
  before them; with both changes it is 10.56G (12.53G with the leaf
  change alone, three interleaved runs). Output unchanged (InferType 0
  different), suites rc=0.
- Std at 8 x 1, interleaved, images on in both: c98d367's runner
  151.92 / 156.71 s, 03d027e's 144.72 / 150.31 s (about -4%). A Lean
  package run at 03d027e (507.49 s, stock 145.03 s, 0 different) was
  taken with the Mac's load average at 48-64 from other work and is
  not comparable with the earlier 447.52 s.

## 2026-12-20 · Freezing the loaded program: no case

The collector's marking (5.7% of the 30-module profile) mostly walks
the loaded program, which never changes after linking; freezing it out
of the heap like the images would remove that walk. Bound first: one
runner compiling InferType three times, -j1, three interleaved rounds,
OCAMLRUNPARAM o=80 (default) against o=1000 (major collection nearly
off). Second and third modules: 2.15-2.33 s against 2.16-2.38 s (one
3.61 s outlier), no difference. Only the first module, which loads the
program and translates the images, gains (4.01-4.66 s against
3.68-3.89 s), once per runner. Peak RSS 1.8 against 2.0 GB. In a warm
runner marking is not on the critical path, so freezing the program
would not speed library builds. Not pursued.

## 2026-12-20 · Where the time goes with images on

Time Profiler on the 30 Lean.Meta modules, one domain, images on
(before 03d027e), self time by layer: runtime and collector 35%,
AOT-compiled Lean code 33%, value layer 14% (7% of it called from AOT
code), IR evaluator 7%, kernel 3%. Every single item is 1-2.8%.

- Collector about 15% (marking 5.7, minor 5.7 with promotion, sweep
  1.4). Settings are exhausted (minor heap and space overhead earlier;
  freezing the program bounded above at no gain).
- Name comparison about 7% inclusive (quickCmpImpl 3.9, name_eq 3.1).
  Its pointer test (ptrAddrUnsafe on both names) costs about 1.2%
  (address, known_address, unclaimed): too small alone.
- The environment lookup cache (Ir_env.cached) 1.4% inclusive.

Allocation profile, same modules, images on (rate 1e-4): 6.47e9 words
allocated, 6.8% promoted, 6190 minor and 29 major collections.
Varray.store and edit are 13% of allocation and 18% of promotion
(each update allocates a new version record, cell and Root and a Diff
for the old version, about 14 words, where Lean's runtime updates an
unshared array with none); the evaluator's strip 5%. Unix.map_file
shows 18% of promotion and 49% of what lives, but that is the mapped
files' size charged to the custom blocks, once per runner, not heap.

Conclusion: nothing left at the value or collector level is worth a
structural change by itself; the 3.4x gap to stock is spread. The
remaining structural levers are (a) array updates without a version
record when the array is unshared, which needs uniqueness information
the runtime does not have, and (b) one process compiling several
modules on its domains over one set of shared images, which saves
0.44 GB and 1 s of translation per runner but not per-module time.

## 2026-12-20 · Unshared array updates: bounded at about 3%, not built

Varray records every update as a new version (version record, cell,
Root) plus a Diff for the old one, about 14 words, so that an older
version stays readable without reference counts. A measurement-only
build that wrote in place and recorded nothing failed at once on
InferType, Balancing and Elab.App ("expected a constructor, found a
scalar"): the front end does read older versions (saved states it
restores). A counting build, one domain:

| Module | Stores | Full copies | Older versions read |
| --- | ---: | ---: | ---: |
| Lean.Meta.InferType | 4.42M | 0.44M | 0.14M (3.2%) |
| Std...Balancing | 27.5M | 2.15M | 1.08M (3.9%) |
| Lean.Elab.App | 29.5M | 2.89M | 0.99M (3.4%) |

So about 96% of updates are to versions never read again, but the
runtime cannot tell which at the update: that is Lean's reference
count, which LeanOx does not keep. The most any such scheme could save
is Varray's share: 13% of allocation and 18% of promotion with the
collector at about 15% of time, plus about 2% in Varray itself,
roughly 3% in all, under the bar for a change of this size (a sound
uniqueness analysis or reference counts on arrays). Not built.

## 2026-12-20 · The first port again, with images: still no win

The reverted instantiateBetaRevRange port (d92a023 reverted, reapplied
uncommitted on 66f1f14), since images removed the compacted reads that
seemed to swamp it. Against the same tree without it, two runs of three
interleaved one-domain rounds: Balancing instructions -0.3% / 0.0%,
cycles -0.2% / +3.3%; InferType +0.2% / -0.2%, cycles +1.0% / -1.8%.
Noise. Undone. A hand port over Lean's values does not beat the
generated code for a function of this size; the plan's case for ports
(GOAL.md) rests on whole subsystems, and this does not test that.

## 2026-12-20 · Scaling inside one module matches stock

One module, wall time, two rounds each, 1 and 8 threads (stock
`lean -j`, LeanOx `-j` with LEANOX_MAX_DOMAINS), images on (03d027e).
The Mac was loaded (load average 9-30), so single runs vary.

| Module | Stock j1 | Stock j8 | Speedup | LeanOx j1 | LeanOx j8 | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Lean.Elab.App | 5.15 / 4.62 | 3.47 / 3.57 | 1.4x | 16.74 / 17.67 | 12.82 / 13.24 | 1.3x |
| DTreeMap Balancing | 6.09 / 6.08 | 3.53 / 3.58 | 1.7x | 24.25 / 23.90 | 13.34 / 14.57 | 1.7x |

LeanOx gains from threads inside a module as much as stock does; the
module itself limits both (its elaboration is mostly sequential). The
gap is per thread: 3.4-4.0x at one thread, 3.7-3.9x at eight. Winning
on many threads therefore needs the per-thread cost down or more
parallel work than Lean's own task structure exposes (whole-build
parallelism, which build_many already uses).

## 2026-12-20 · The constructor identity word: estimate only, not pursued

Every constructor carries one raw identity word for ptrAddrUnsafe (one
word above Lean's own layout, since OxCaml's header matches Lean's).
Estimate from the allocation profile: constructors are most of the
6.5e9 words allocated on the 30 Lean.Meta modules, and a typical one
(an Expr node: header, two or three fields, the data word) is about
5 words, so the word is at most about 12% of allocation; with the
collector at about 15% of time that bounds the saving near 2%, before
the cost of claiming identities elsewhere (a side table keyed by a
moving object). Under the bar; not measured further.

## 2026-12-20 · Lean package at 8 x 1 with images on by default

Interleaved, two rounds, build_many over the 1,301 modules, runner at
03d027e (images on). The Mac carried other work (load averages 16-68
at the end of each run), so absolute times are high for both:

| Round | Stock | LeanOx | Ratio |
| --- | ---: | ---: | ---: |
| 1 | 153.33 s | 521.94 s (load 68) | 3.4x |
| 2 | 155.38 s | 488.19 s (load 20) | 3.1x |

All 1,301 modules match stock (102,274 declarations). The earlier
idle-machine figures were stock 137 s, LeanOx 471 s without images
and 448 s with them (3.3x).

## 2026-12-20 · One process for many modules: bounded near 2% of time

GOAL.md listed "parallel modules sharing one frozen program" next. What
it could save in time is what each runner pays once: link and selection
check (about 0.2-0.5 s), Lean initialization (0.25 s on one domain) and
image translation (about 1 s for `import Lean`), about 1.5-2 s a start.
build_many restarts a runner every 32 modules, so the Lean package
starts about 41 runners: 60-80 s of work over 8 workers, 8-10 s of the
488 s wall (about 2%). Per-module time does not change (scaling inside
a module already matches stock's). It would save about 0.44 GB of
image memory per worker beyond the first. Against that, Lean's front
end keeps process-wide mutable state (IO.Ref globals) and LeanOx has
its own (the kernel cache generation, the exit flag), and stock Lean
never runs two files in one process. Not pursued for speed; reconsider
only if memory per worker becomes the limit on a many-core host.

## 2026-12-20 · Lean's profiler, stock against LeanOx: simp is the outlier

Lean's own `profiler` option on both sides, one thread, both with
`Elab.async=false` so that every category is timed inline (with async
on, stock reports proof work as "blocked" and LeanOx's suspended
actions keep their clocks running while the worker runs other jobs,
so neither side's categories are comparable). Runner 03d027e.

| Category | App stock | App LeanOx | Balancing stock | Balancing LeanOx | InferType stock | InferType LeanOx |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| simp | - | - | 1.15 s | 11.20 s (9.7x) | - | - |
| tactic execution | 0.03 | 0.13 | 2.34 | 10.20 (4.4x) | - | - |
| type checking (kernel) | 0.07 | 0.14 (2.1x) | 1.48 | 4.41 (3.0x) | - | - |
| compilation (LCNF base) | 1.74 | 5.87 (3.4x) | 0.05 | 0.15 | 0.16 | 0.56 (3.5x) |
| import | 0.16 | 1.00 (6.1x) | 0.03 | 0.18 | 0.07 | 0.58 (7.7x) |
| every other category | | 3.0-4.5x | | 2.8-5.9x | | 2.8-4.9x |

Everything runs at 3-4.5x stock but two categories. Import's excess
is the one-time image translation: three InferType compiles in one
runner pay 580, 74 and 74 ms (stock 70 ms), so in a build it is at
parity. Simp is the real outlier: 9.7x stock on Balancing, 36% of
LeanOx's time there, against about 3.5x for the rest. LeanOx's own
kernel is 2-3x stock. The next structural target is therefore simp
(the approved port order already lists it after the Meta core).

Why simp: a Time Profiler run of Balancing (one domain,
`Elab.async=false`, images on) puts 45% of self time in the runtime
and collector (major marking 11.2%, minor collection and promotion
8.6%, sweeping 2.3%), against 35% on the Lean.Meta modules; the kernel's
term store (Leanox_core.Term) 11.8% inclusive; Ir_expr's cached
traversal (replace) 3.4%. Simp's caches and the proofs it builds keep
many terms alive, which Lean frees by reference count as soon as they
are dropped and LeanOx's collector marks again on every cycle. The
traversal's cache was already tried smaller (keep unchanged nodes out,
no win) and the collector's settings (space overhead, minor heap) move
memory, not time. So simp's excess is collector work over long-lived
terms, not a slow simp algorithm: a hand port of simp would keep the
same terms alive. Shrinking that is the lever (which simp caches hold
what, and for how long), measured with the live-major ranking in
LEANOX_ALLOC_PROFILE on Balancing next.

Balancing's allocation profile (one domain, `Elab.async=false`, rate
1e-4): 3.13e9 words, 10.9% promoted, 26 major collections. Promotion,
setting aside the mapped files Memprof charges at full size (13%):
Ir_expr.replace's cache 20% (table entries 8.0%, its (address, depth)
keys 6.1%, rebuilt applications 3.7%, for_each's seen table 2.2%), the
kernel's term interning 12% (Term.allocate through intern, rewrite,
rebind and apps), Varray 7.5%. What stays live at the end is imports
and the linked program (decoded kernel imports, Ir_decl bodies, the
link cache), not simp's terms. So simp's collector load is promotion
through the traversal cache and kernel interning, each bounded below
the bar on its own (the cache was already tried smaller with no win;
minor collection is about 11% of time, so removing a fifth of what it
copies is about 2%). No single change here clears 5%.

## 2026-12-20 · Many workers on the Mac: estimates, not a new run

Morrobay is skipped (user, 2026-12-20) and the local rerun was stopped:
without the overlay of stock outputs (deleted with the scratchpad), a
module importing an excluded lemma file fails, on both sides alike.
Estimates from the measured runs instead, images on: Lean package at
8 x 1 about 3.3x stock (448 s idle; 3.1-3.4x loaded); at 4 x 2 about
3.7x (3.9x measured before images, images about -5%); Std about 4x.
Scaling inside a module matches stock's, so more cores keep the ratio:
the gap is per-thread cost. For comparison, slean 1.7.0 (tagged for
4.33-4.37) reports 1.74-2.37x faster than stock on its README's
benchmarks, so LeanOx is about 6-8x behind slean.

## 2026-12-20 · Estimate: what reference counts could win

For the strategy decision, from today's measurements, not a build.
LeanOx's busy time on the Lean.Meta modules: runtime and collector
35% (Balancing 45%), value layer 14%, AOT code 33%, evaluator 7%.
Reference counting removes the tracing collector's work but pays its
own: Lean's runtime spends roughly 10-15% on inc/dec and freeing.
Net for a reference-counted LeanOx, generously: the collector's 35-45%
becomes 10-15% (saving 25-30%), in-place updates remove most of
Varray's version records and the copies `isShared` forces today (a
few percent more), so about 30-35% of time, a 1.4-1.6x speedup. That
puts LeanOx near 2-2.5x stock's time, still about 4-5x behind slean
(0.42-0.57x stock). The rest of the gap is the per-operation cost
spread over generated code and the value layer (7.6x stock's
instructions at better IPC). So reference counts are necessary but
not sufficient to pass slean; matching it would also need generated
code close to Lean's C, a different code generator rather than a
runtime change.

## 2026-12-20 · Kernel against slean: LeanOx ahead on Lean at 8 workers

`make bench-references MODULE=Lean JOBS=8 ROUNDS=2` (Mac, load 9 at
the start, 21 at the end), LeanOx 3b13378, slean 9c1d23c11 (main):

| Checker | Wall min/median | Peak MB min/median | Instructions | Result |
| --- | ---: | ---: | ---: | --- |
| LeanOx | 2.580 / 2.690 s | 1235 / 1246 | 115.1B | 224,592 declarations, 0 errors |
| slean-kcheck | 3.460 / 3.475 s | 1876 / 1877 | 104.8B | 216,012 accepted |

LeanOx's kernel checks the whole `import Lean` closure 1.34x faster
than slean's at 8 workers, in 34% less memory, with 10% more
instructions (better parallel use). The declaration counts differ
(LeanOx counts 8,580 more: what each counts as a declaration, to be
reconciled before any claim). Two rounds on a busy machine: an
estimate. This is where the product now competes.

Counts, reconciled as an estimate: LeanOx reports 224,592 declarations
of which 3,200 are inductives or quotients; slean-kcheck checks 216,012
records (246 repeated constants skipped). LeanOx counts every constant,
constructors and recursors included, while slean's record for an
inductive block covers them; at about 1.7 constructors and one
recursor per inductive that is about 8,800 constants, matching the
8,580 difference. Same work, counted differently. Single runs with
both checkers' own timing: LeanOx total 3.23 s (load 1.18, kernel
2.05), slean 3.67 s (open and decode 1.31, check 2.36).

At one worker (same command, JOBS=1, load 10-18): LeanOx 13.94/14.01 s,
872 MB, 108.3B instructions; slean-kcheck 18.33/18.71 s, 1646 MB,
102.8B. LeanOx is 1.31x faster per thread in about half the memory;
from 1 to 8 workers LeanOx scales 5.4x and slean 5.3x. So the lead is
per thread (fewer cycles per instruction: 5% more instructions in 24%
less time), kept on eight.

## 2026-12-20 · Kernel against slean on all of Mathlib

`make bench-references MODULE=Mathlib JOBS=8 ROUNDS=1 OLEAN_PATH=...`
over Mathlib's prebuilt cache (lake exe cache get, 9,217 files, Lean
v4.37.0) and its packages, LeanOx 4d0628a (plus the toolchain -I fix),
slean 9c1d23c11, Mac load 19-21:

| Checker | Wall | Peak MB | Instructions | Result |
| --- | ---: | ---: | ---: | --- |
| LeanOx | 27.12 s | 4525 | 1527.8B | 833,255 declarations, 0 errors |
| slean-kcheck | 31.65 s | 9683 | 778.7B | 815,215 accepted |

LeanOx checks all of Mathlib 1.17x faster than slean in 53% less
memory, but with twice slean's instructions (on Lean's closure it was
1.1x). The lead comes from parallel use and memory, not from doing
less: on Mathlib the instruction gap is the lever, and closing it is
where the kernel's speed work goes next (a profile of where LeanOx's
extra instructions go on Mathlib, against the Lean closure where the
two are even). One round on a loaded machine: an estimate.

## 2026-12-20 · Where the kernel's time goes on Mathlib

Time Profiler on `check` of all of Mathlib at 8 workers (9a310b8),
self time: Nbe.intern_join 15.9%, Nbe.eval_at 15.7%, Nbe.eval 8.1%,
opening files (`__open`) 4.1%, Nbe.infer 3.7%, reading proofs
(Olean_proofs.expr 3.2%, Olean_walk.expr 2.2%, Olean_expr.where 1.7%,
Olean_segment.expr 1.3%), the rest of Nbe each under 3%; the collector
only about 1%. Unlike the front end, the time is in two functions.

intern_join hash-conses application values. Counted on
Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic at one worker
(17.2 s kernel): 64.0M calls, 171M new arguments hashed, only 4.5M old
ones re-hashed (so no quadratic spine building; longest spine 112),
and 48.5M (76%) find an existing value. About 40 ns a call, a cache
miss or two in the value table. Evaluation is already memoized (closed
terms exactly, open terms through a lossy cache), so the repeats come
from eval_at, beta reduction that reads its arguments from stack slots
and has no cache: the same bodies applied to the same arguments build
the same applications again. That is the kernel's first lever: three in
four application values it builds already exist. Next: find which
beta reductions repeat (definitions unfolded again under the same
arguments, recursor rules) and whether a memo keyed by the body and
the argument values pays more than it costs.

Which beta reductions repeat, and where the rebuilt applications come
from (counting builds, same module, one worker, reverted):
- A memo of whole beta reductions keyed by the function value and its
  argument values would hit 23% of 7.6M reductions, but only 2.1M of
  the 64M interning calls (3.3%) happen inside them. Not the lever.
- By call site: applications built in eval_at, inside a body under
  beta, 44.6M calls of which 77% find an existing value; in eval's
  application branch (on a miss of its memo) 19.1M, 73%; elsewhere
  0.3M. So the rebuilt values are subterms of bodies evaluated again
  under different beta keys: parts that do not depend on the argument
  that changed. eval_at reads its variables from stack slots with no
  environment, so its results cannot enter the evaluation memo, which
  is keyed by environment.
The lever is to let eval_at's application subterms reach a memo: for
example by keying on the slots a subterm actually reads (its loose
variables below the slot count), or by giving a body's argument
values an environment id when the body is large, so its subterms hit
the existing open-term cache. Bound: up to the 76% of interning that
repeats, about 12% of the checker's time on Mathlib, less the memo's
own cost.

First attempts at that lever, same module, one worker, two rounds on a
loaded Mac, reverted: routing every application in eval_at through
`bind` (which already keys on the slots a term reads) and eval's
memo: instructions -1.2%, kernel time +10% to +15% (19.6/19.9 s to
21.6/22.8 s). Only spines of four or more: instructions -2%, time
within noise (base 21.9/18.8 s, change 20.3/19.3 s). The environment
intern and the lossy cache cost about what the rebuilt applications
do, so neither comes near the 12% bound. Capturing it needs a cheaper
key than a full environment (the subterm and the few slot values it
reads, probed without building anything) or fewer rebuilt subterms in
the first place (evaluating a body's argument-independent parts once,
when the closure is made).

Third attempt, reverted: a direct-mapped table (65,536 entries, stamped
with the session) keyed by an application, its substitution and the
values of the at most two innermost slots it reads, probed in eval_at
before evaluating the spine. Instructions 183.2B vs 182.6B and 181.7B
vs 185.0B (two rounds, load 18): no effect, so the rebuilt subterms
are not the narrow ones. Three ways of caching eval_at's applications
have now failed. Before a fourth, measure which rebuilt applications
they are (their range, spine length and how far their reads reach)
rather than guess.

Histogram of eval_at's application builds by the term's loose range
(same module, counting build, reverted): range 1: 4.5M calls, 86%
existing; 2: 6.9M, 75%; 3-4: 27.6M, 72%; 5-8: 7.6M, 75%; 9+: 2.4M,
85%; reaching past the slots into the environment: 13.1M, 81%. Ranges
1-2 hold 11.4M calls with 79% existing, yet the table keyed by term
and reads for exactly those changed nothing. So the hits are mostly
not the same term evaluated again under the same reads but different
terms reducing to equal applications: hash-consing deduplicating as it
should. No cache keyed by the term can remove them; the cost to attack
is the lookup itself, about 40 ns, which on a hit touches the hash
table, the value record and the spine pool, three scattered reads.
Next: keep a short spine (one or two arguments, most of them at 2.7 on
average) inside the value record, so a hit on one is two reads, and
measure what that saves.

## 2026-12-20 · macOS: stop reopening every part to give its pages back

The Mathlib kernel profile put 3.5% of time in `open`: Compact.map
opens each part once, and leanox_drop opened it again on macOS to map
it over itself, the only way there to drop a private file mapping's
pages. An open costs about 80 us on this Mac (26,373 Mathlib parts:
2.09 s on one thread, 0.99 s wall on eight). All of Mathlib at 8
workers, two rounds each, load 18 to 55:

| | Wall | System | Peak footprint |
| --- | ---: | ---: | ---: |
| reopen (before) | 40.32 / 33.68 s | 18.20 / 10.88 s | 4.35 / 4.51 GB |
| leave the pages | 34.71 / 31.44 s | 7.46 / 7.20 s | 4.29 / 4.35 GB |

The pages are clean file pages, which macOS leaves out of the footprint
and reclaims under pressure, so the reopen bought nothing there.
leanox_drop now leaves them on macOS (Linux keeps MADV_DONTNEED, no
open) and no longer takes the path. Suites rc=0.

Caveat to the change above: bench-references reports the maximum
resident set, which counts clean file pages. With them left in place,
LeanOx's resident peak on all of Mathlib went from 4.5 GB to 10.8 GB
(slean 9.5 GB), while the footprint, which leaves them out, is
unchanged at about 4.3-4.5 GB. A rerun against slean at load 100-150
(other work on the Mac) is not usable for time (LeanOx 42.7 s, slean
63.9 s). So the "half slean's memory" figure on macOS holds by
footprint, not by resident set: compare footprints on macOS from now
on, or measure memory on Linux, where the pages are still dropped.

## 2026-12-20 · Correction: by footprint, slean uses less memory

With the footprint column (a198304), all of Mathlib at 8 workers, one
round, load 40-85:

| Checker | Wall | Peak footprint | Peak resident | Instructions |
| --- | ---: | ---: | ---: | ---: |
| LeanOx | 27.12 s | 4497 MB | 10885 MB | 1510.8B |
| slean-kcheck | 34.66 s | 2548 MB | 9674 MB | 782.3B |

Init at 8 workers: footprint LeanOx 575 MB, slean 389 MB. The earlier
"34% / 53% less memory than slean" compared resident sets, which count
the mapped .olean pages: slean keeps its files' pages resident and
LeanOx then dropped them, so the resident figures favoured LeanOx while
its own heap is larger. By footprint, the private memory each process
uses, LeanOx takes about 1.5x slean's on Init and 1.8x on Mathlib. The
time lead stands (1.17x and here 1.28x on Mathlib, 1.3x on the Lean
closure, all on a loaded Mac); the memory claim does not.

## 2026-12-20 · Load: reserve segment node buffers; peak footprint -28%

Footprint sampled over time on all of Mathlib (8 workers) peaked at the
end of loading, 4.1-4.5 GB, then fell to about 2.9 GB once collections
ran: most of the peak was dead integer arrays. Of 3.5 GB of Ints made
on Mathlib, 1.77 GB were copies made by doubling: each segment's node
buffer was sized at a guess (bytes/48 ints) that ran short, so it
doubled, and every old copy waited for the collector to finalize it.
Segment node buffers are now reserved at a bound (an expression object
is at least 24 bytes, so bytes/4 ints), take pages only as written,
and are unmapped as soon as assembly has copied them; growth past the
bound still works. Two rounds, load about 20:

| | Wall | Peak footprint |
| --- | ---: | ---: |
| before | 26.51 / 26.54 s | 4541 / 4351 MB |
| reserved buffers | 25.62 / 26.59 s | 3206 / 3212 MB |
| + Gc.compact after load (not kept) | 27.17 / 27.53 s | 2814 / 2808 MB |

Compaction would return another 0.4 GB of free heap for about 0.7 s
of load (3% of wall), so it is left out. Freeing the walk's stamps,
term sets and memo pool explicitly changed nothing measurable (macOS's
small allocator keeps freed pages) and was dropped. Still against
slean's 2.5 GB: the store's arrays (1.13 GB), the heap (0.9 GB at the
end of loading, 0.3 GB of it live) and the workers' tables.

Three rounds against slean (9c1d23c11) at 44cac01, all of Mathlib, 8
workers, load 30-65 (minimum/median):

| Checker | Wall | Peak footprint | Peak resident | Instructions |
| --- | ---: | ---: | ---: | ---: |
| LeanOx | 27.18 / 27.94 s | 3156 / 3237 MB | 9747 / 9824 MB | 1503.8B |
| slean-kcheck | 29.82 / 31.20 s | 2535 / 2540 MB | 9568 / 9688 MB | 777.7B |

LeanOx is 1.10x faster by minimum and 1.12x by median, with 1.27x
slean's footprint and 1.93x its instructions.

## 2026-12-20 · The instruction gap is a few declarations, not the kernel's common case

At one and at eight workers, on the closure of
Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic (373k
declarations), LeanOx and slean execute the same instructions (187.7B
vs 185.4B at -j 1; 191.3B vs 188.3B at -j 8), with LeanOx faster (19.0
vs 33.7 s; 4.45 vs 6.81 s). So the 2x on all of Mathlib is in
particular declarations. LEANOX_SLOWEST=40 on Mathlib: one declaration,
_private.Mathlib.Condensed.Light.Sequence.0.InternalProjectivityProof.aux,
takes 11.4 s of 145 s summed kernel time, and the next 1.7 s. On the
closure of Mathlib.Condensed.Light.Sequence: LeanOx 434B instructions,
17.3 s; slean 224B, 8.8 s. Next: why that declaration is slow here.
The declaration (Mathlib/Condensed/Light/Sequence.lean:259) is a tactic
proof whose kernel cost is definitional unfolding through categorical
pullbacks: `have hσ ... : (π' (σ' x s)).1 = s := rfl` and its twin,
with π' a `pullback.snd` and σ' a `pullback.lift` in LightProfinite.
The profile on its module's closure has the kernel's usual shape
(eval_at 14%, intern_join 14%, eval 8%), so it is not one slow routine
but much more evaluation: likely evaluating far into instances where
Lean's lazy delta, unfolding the greater definitional height first,
meets equal heads early. Next: count unfoldings and evaluations for
this declaration alone, and compare the order in which defeq unfolds
here with Lean's lazy_delta_reduction on the same goal.

## 2026-12-20 · eval_at: a step budget per body keeps a proof's sharing; Mathlib -27% instructions

Checked alone (LEANOX_ONLY), InternalProjectivityProof.aux made 515M
evaluations for 14,604 values and 1,900 unfoldings: eval_at, which
evaluates a body under beta from stack slots with no memo, walked a
proof term whose subterms are shared as the tree it unfolds to. Each
body evaluated from outside eval_at (beta, a matcher's alternative, a
Pi chain) now gets 4096 application steps; past them the rest of the
body goes through eval over bind's environment and the evaluation
memo, the same values with the sharing kept. The declaration: 11.77 s
to 0.09 s (1024 steps: 0.06 s, but +1-1.6% instructions on an ordinary
module; 4096: +1.1% / -0.1%, time equal). All of Mathlib, 8 workers,
two rounds, load 18-66:

| | Wall | Kernel | User | Instructions | Peak footprint |
| --- | ---: | ---: | ---: | ---: | ---: |
| before | 28.48 / 24.29 s | 18.70 / 18.70 s | 159.1 / 158.7 s | 1519.6B / 1502.2B | 3233 / 3276 MB |
| step budget | 20.80 / 20.63 s | 15.07 / 15.14 s | 135.5 / 135.1 s | 1110.5B / 1108.1B | 3354 / 3267 MB |

A third of the instruction gap to slean (778B) was this one pattern.
Suites rc=0.

Three rounds against slean (9c1d23c11) at 0784ef7, all of Mathlib, 8
workers, load 11-50 (minimum/median):

| Checker | Wall | Peak footprint | Instructions |
| --- | ---: | ---: | ---: |
| LeanOx | 20.56 / 20.65 s | 3210 / 3254 MB | 1107.7B |
| slean-kcheck | 27.50 / 27.76 s | 2520 / 2521 MB | 776.7B |

LeanOx 1.34x faster by minimum and median (from 1.10-1.12x), 1.43x
slean's instructions (from 1.93x), 1.27x its footprint.

After the step budget, LEANOX_SLOWEST=15 on Mathlib is flat: the 15
slowest take 2.47 s of the summed kernel time (2%); the former second,
Rep.instMonoidalCategory._proof_14 (1.7 s), had the same cause and is
gone. The slowest now, colimitLimitToLimitColimit_surjective (0.72 s),
still makes 26.2M evaluations, 8.5M of them misses, for 59,974 values:
a smaller case of the same re-evaluation, whether under the 4096-step
budget across many bodies or from the lossy open-term memo losing
entries. Next: count, on that declaration, misses by path (eval_at
steps, eval memo collisions).

Step budget swept on all of Mathlib (8 workers, two rounds each, load
6-23, noisy) and on Trigonometric.Basic at one worker:

| Budget | Mathlib instructions | Mathlib user | Trig kernel, instructions |
| ---: | ---: | ---: | ---: |
| 4096 | 1108-1110B | 135-147 s | 18.89 s, 180.1B |
| 1024 | 1048B | 132-133 s | |
| 256 | 994-995B | 130-139 s | 18.92 s, 179.3B |
| 64 | 948-949B | 133-135 s | 18.07 s, 178.8B |
| 16 | 920B | 134.6 s | |

Below 256 the instructions keep falling but the time does not: the
memo path does less work in more cycles. 64 is kept. The slowest
declaration after the first fix (0.62 s at 4096) is 0.14 s with every
body through the memo.

Three rounds against slean (9c1d23c11) at c6c68a0, all of Mathlib, 8
workers, load 35-67 (minimum/median): LeanOx 19.52 / 22.68 s, 3181 /
3210 MB footprint, 947.2B instructions; slean 27.54 / 28.49 s, 2527 /
2541 MB, 776.6B. LeanOx 1.41x faster by minimum, 1.26x by median (the
machine was busier than in the 0784ef7 rounds), 1.22x slean's
instructions, 1.26x its footprint.

## 2026-12-20 · Per declaration, LeanOx's kernel is not behind slean's

slean --stats on all of Mathlib (8 threads) lists its ten slowest
declarations; LEANOX_SLOWEST on the same run times every declaration.
For slean's ten: LeanOx is faster on six (e.g. 0.047 vs 0.086 s, 0.068
vs 0.095 s), within 10% on two, and 2-3x slower on two
(colimitLimitToLimitColimit_surjective 0.291 vs 0.107 s;
bitblast.goCache_Inv_of_Inv._mutual 0.252 vs 0.132 s). LeanOx's kernel
time summed over declarations is 106.8 s; slean checks in 22.42 s on 8
threads, up to 179 s of thread time. So the remaining 1.22x of
instructions is not a 1.22x of time: LeanOx's kernel retires more
instructions per declaration at a higher rate (ints in flat arrays, no
reference counts), and its time per declaration is lower. Instructions
stay a useful signal for blowups like the eval_at one, not a target.
Next for speed: the two 2-3x declarations above; for memory, the
1.26x footprint.
The two that are 2-3x slower than slean, checked alone at budget 64:
colimitLimitToLimitColimit_surjective 0.32 s (7.1M evaluations, 2.2M
misses, 60k values; 0.14 s with every body through the memo, which
costs ordinary modules 10-15%), and goCache_Inv_of_Inv._mutual 0.27 s
(2.3M evaluations for 223k values, no blowup). Together about 0.3% of
the 107 s of kernel time: left as they are. The kernel's speed against
slean is settled for now; the open gap is memory (1.26x footprint).

Terms repeated across modules (counting build after assembly, reverted):
canonicalizing all 46.0M store terms of Mathlib bottom-up, 1.92M (4.2%)
equal an earlier term (a lower bound: levels were left module-local).
About 46 MB: sharing across modules is not why LeanOx keeps 46M terms
to slean's 34.5M expression ids. The difference is more likely what
each loads eagerly (LeanOx's store holds every term a proof shares with
the module's other declarations; slean's --cold-proofs count may
exclude them). Memory levers left: free heap after loading (Gc.compact,
-0.4 GB for 0.7 s), the term arrays themselves (20 bytes a term).
Terms reachable from declaration types and definition bodies alone
(counting build, reverted): 45.79M of 46.04M (99.5%). Proof-only terms
already stay in the files, so loading less up front saves nothing; how
slean reaches 34.5M expression ids for the same input is not explained
by sharing across modules (4.2%) or by proofs. What is left is the
representation: 20 bytes a term plus 4 of `latest` (1.13 GB), and the
free heap after loading.

Correction to the count above: with universe levels and level lists
canonicalized too (they are module-local, so most constants never
matched before), 12.94M of the 46.04M store terms (28.1%) equal a term
of an earlier module, and 222k of 259k levels repeat. The distinct
terms, 33.1M, match slean's 34.5M expression ids: slean interns its
store across modules, LeanOx keeps each module's copy. Interning
across modules would save about 12.9M x 24 bytes = 310 MB of term
arrays, and could raise the kernel's cache hits, which are keyed by
term id (two modules' copies of a type are two keys today).

The cost is the design question: assembly copies segments in parallel
with module-local translation and no shared table. The counting build's
sequential OCaml Hashtbl took about 20 s for 46M terms. Interning has to
stay parallel: modules in import order, a shared lock-free table keyed
by (header, canonical operands) on 32-bit ids, each module's terms
resolved after the modules it imports. Bound it first: the kernel time
won from shared cache keys (run Mathlib with a store interned by the
counting build, kept as a one-off) against the extra load time.

Bound for interning across modules, kernel side (one-off build that
rewrote every operand, level and level list to its first copy after
assembly; duplicates stay as unreferenced nodes; reverted). All of
Mathlib, 8 workers, two rounds, load 6-22: kernel 13.26 / 13.16 s
without, 13.71 / 13.63 s with; evaluation misses 450.9M vs 457.1M,
inference misses 68.0M vs 70.5M. No kernel win: the kernel's values are
hash-consed already, so two copies of a term meet as one value. So
interning would be for memory only, about 310 MB of term arrays at
the cost of a parallel shared table at assembly (the sequential
rewrite took 20 s). Worth it only if load stays within a few percent.

The Lean closure against slean at 1407d8f (step budget 64), 8 workers,
three rounds, load 7-15: LeanOx 2.26 / 2.29 s, footprint 946 / 955 MB,
107.1B instructions; slean 3.14 / 3.16 s, 693 / 702 MB, 103.8B. LeanOx
1.39x faster (from 1.34x at 2.58 s before today's changes), 1.03x
slean's instructions, 1.36x its footprint.

## 2026-12-20 · Correction: on the same export, slean's and gruszka's kernels are faster

lean4export (cd26dd8, built with v4.37.0) exported the Lean closure to
~/src/lean/exports/Lean.ndjson (811 MB). bench-references on it, 8
workers, three rounds (gruszka a67dc78, slean 9c1d23c11), at 1407d8f:

| Checker | Wall | Peak footprint | Instructions |
| --- | ---: | ---: | ---: |
| LeanOx | 3.83 / 3.85 s | 1648 MB | 150.0B |
| slean-kcheck | 1.30 / 1.36 s | 680 MB | 49.6B |
| gruszka | 1.30 / 1.39 s | 808 MB | 48.4B |

Split by phase (8 workers): slean reads the export in 0.17 s and
checks in 1.15 s; LeanOx reads it in 2.07 s and checks in 1.87 s. From
.olean files slean decodes for 1.05 s and checks in 2.53 s (decoding
cold proofs as it goes), LeanOx loads in 0.99 s and checks in 1.47 s.
So LeanOx's leads from .olean input (1.39x on Lean, 1.26-1.41x on
Mathlib) are leads in reading .olean files and decoding proofs, not in
the kernel: with every term in memory, slean's kernel is about 1.3-1.6x
faster than LeanOx's on this closure, and LeanOx's NDJSON reader is
12x slower than slean's. Next: the kernel on the export input (why it
is slower here than from .olean: 1.87 vs 1.47 s), then the reader.

Exports read from files now go through the store path (run_store, as
.olean files do) instead of check_export: on the Lean export at 8
workers the kernel took 1.65 s that way and 1.24 s through the store
(150.0B to 135.0B instructions), against slean's 1.15 s. Suites rc=0.
The reader is next: 2.05 s to slean's 0.17 s.

The export reader, Lean export (14.2M lines, 13.0M terms), loading only:
one job 5.83 s (decode 5.02 s, Store_pack.of_graph 0.81 s); eight jobs
2.03 s wall, 6.2 s CPU (decode 1.21 s, of_graph 0.82 s). slean reads
it in 0.17 s. Two causes, both structural: Record_stream parses blocks
on the workers but every record is resolved into the Graph on the one
coordinator, in file order (Export_store.term, Graph.make); and the
store is then built by a second, sequential walk (of_graph: a DFS from
every declaration that rebuilds each term). Profile: Record.digits
15%, Record.next 11%, caml_lex_engine 9% and Yojson about 7% (the
fallback path), Export_store.term 9%.

Design for one pass: lean4export numbers each expression after its
children, so the file is already a valid store order. Workers parse
chunks of the mapped file into flat id-indexed arrays (kind, three
raw operands; names, levels and literals in their own id tables); one
pass in id order then writes each store node with its derived header
and support from its children (a few array reads a term), checking
every reference is to an earlier id as the reader does now; then the
declarations. No Graph, no second walk. Bound: the sequential pass is
13M x a few reads, under 0.1 s; parsing on 8 workers at the current
400 ns a line of CPU would still be 0.7 s, so the parser's fast path
(no Yojson for names, levels and literals) is part of it.

All of Mathlib as a lean4export export (6.5 GB, 114.9M lines, 109.8M
expressions), 8 workers, one round, load 16-23:

| Checker | Wall | Peak footprint | Instructions |
| --- | ---: | ---: | ---: |
| LeanOx | 30.11 s | 8946 MB | 1214.8B |
| slean-kcheck | 11.97 s | 3059 MB | 395.4B |
| gruszka | 12.12 s | 2823 MB | 426.5B |

Split: LeanOx loads in 16.10 s and checks in 13.74 s; slean reads in
1.07 s and checks in 10.92 s. With every proof in memory, slean's kernel
is 1.26x faster on Mathlib (1.08x on Lean at 1.24 vs 1.15 s); the
reader is 15x slower, and its graph (peak heap 4.0 GB) plus the store's
2.6 GB of term arrays make the footprint. The reader is the first gap.

The Mathlib export's load, 8 jobs: decode 7.92 s, Store_pack.of_graph
7.99 s (16.5 s wall, 43.5 s CPU). The second walk is a sequential DFS
over 110M terms at about 70 ns each, and it exists for two invariants
that test/export_store_test.ml enforces: the store read from an export
is word for word the store frozen from the same Env.t (DFS order from
declaration roots), and an unreachable term, even one with an invalid
operand (a bvar index of 2^32), never fails a valid file. Writing store
nodes in file order, in parallel, as slean does, gives up both: the
order becomes the file's, and an invalid unreachable term must be
recorded and rejected only when a declaration reaches it. Two ways on:
keep the invariants and cut both phases (parse on more cores, a
tighter walk: perhaps 16 s to 7-8 s), or relax them for one parallel
pass (perhaps 1-2 s, as slean). A choice for the user.

Per declaration on the Mathlib export (slean --slowest, LEANOX_SLOWEST;
slean prints whole milliseconds): summed, LeanOx 110.8 s and slean's
visible 48.7 s, with 709k declarations under slean's 0.5 ms. The 25
largest excesses add only 1.8 s; declarations slean takes 0.5-10 ms
cost LeanOx 50.1 s to slean's 45.0 s, and over 10 ms 5.5 s to 3.7 s.
LeanOx's times for the sub-millisecond ones: median 24 us, 90th
percentile 205 us; under 10 us: 203k declarations, 0.9 s. So no outlier
and no fixed per-declaration cost: the kernel's 1.26x on equal input is
spread over ordinary work, the general per-thread efficiency of the
evaluator (intern_join, eval_at, eval), not a pattern to remove.

Record kinds in 2M lines of the Mathlib export: the fast path takes
90.3% (app 75.3%, lam 8.5%, forallE 6.5%); Yojson takes names (str
3.4%, num 2.5%), const 2.7%, declarations (thm 0.65%, def 0.25%) and
the rest under 0.2%. Moving names and constants to the fast path is
worth perhaps a tenth of parsing; the coordinator's sequential
resolution and the second walk are the structural costs.

Parse-only bound (tools/bench_parse.exe: each domain parses its own
newline-aligned byte ranges with the reader's Record.next, building
nothing). Lean export: 3.13 s on one domain, 0.45 s on eight (6.9x);
Mathlib export: 3.02 s on eight, 6.9M of 114.9M records through JSON.
Against the reader's 16.1 s on Mathlib (decode 7.9 s, walk 8.0 s): the
parsing itself is 3 s of it in parallel, so the rest, about 13 s, is
the single-threaded resolution and the second walk. A one-pass reader
would sit near 3 s plus its sequential pass unless the parser also gets
faster (slean reads the whole export in 1.07 s): names and constants on
the fast path, and fewer bytes touched per record.

Names and constants on the record fast path (plain strings only; an
escape or control character still goes through JSON): records through
JSON on Mathlib 6.9M to 1.07M; parse-only bound on 8 domains 3.02 s to
2.03 s (Lean 0.45 to 0.30 s). The full Mathlib load is unchanged
(16.0-16.6 s), as the bound predicts while resolution and the second
walk are single-threaded; it is kept for whichever reader design
follows, where parsing is on the critical path. Suites rc=0, including
export_store_test's word-for-word comparison with the Env.t path.

One-pass export reader (2026-12-21): Reader.decode's callbacks write
each term into the store in file order (Export_store.one_pass), with
constant names and latest lines patched afterwards; Store_pack split
into a builder, `finish` and the depth-first walk the graph reader and
.olean-free Env path still use. At 8 workers, one run each:
  Lean export:    load 2.02 -> 1.52 s, kernel 1.20-1.40 vs 1.28-1.40 s
                  (noise; 36-43 load average), footprint 1369 -> 975 MB,
                  instructions 124B -> 119B
  Mathlib export: load 17.0 -> 12.0 s, kernel 14.5 -> 14.0 s, total
                  31.5 -> 26.0 s, footprint 9.5 -> 5.4 GB, peak heap
                  4371 -> 1134 MB
Same output with both readers on all 318 exports in the repository,
exit codes included. What remains of the load is the coordinator's
sequential resolution; parsing alone is 2.0 s on eight domains.

Parallel one pass (2026-12-21). Expression ie is store term ie in a
regular export, so workers write every expression where it belongs
(leaf headers, composite children) and seal the composites whose
children are sealed (own block or an earlier batch); the coordinator
seals the rest of each batch right after it joins, then, overlapped
with the next batch, validates the passed records (names, levels,
constants, declarations: ~10%) through Reader.decode, writes leaf
payloads and checks every worker-written term against Reader.decode's.
274 of the 318 repository exports take this path, the rest fall back to
the graph reader; output identical on all 318. Mathlib export, 8
workers, load average 20-140 (approximate): load 12.0 -> 9.0-9.3 s.
LEANOX_STATS phases: read 7.0 (of it consume 2.9, deferred seal 1.3),
fixups 0.45, latest lines 1.1, finish 0.45. Load time is the same with
4 load workers: the coordinator is the critical path. Next: names and
the rest of consume off the coordinator, deferred sealing overlapped,
and the latest-line pass. Specialized (non-polymorphic) interning
tables changed nothing measurable, kept for clarity of key types.

Positioned reads (2026-12-21, dropped): workers reading their own
blocks with pread, cutting them at record starts themselves, instead of
the coordinator filling 16 KB blocks from a channel. Interleaved, 3
rounds on the Mathlib export: channel 16 KB 7.05/7.04/7.89 s read;
positioned 16/64/256 KB blocks all 6.9-7.2 s. No gain, so the channel
stays (patch kept out of tree). Mapping the file and letting the
coordinator find line ends was far worse (16.5 s): it faults every page
in on one thread. Load time against workers: 2: 14.3 s, 4: 9.1 s,
8: 7.0 s, 12: 7.0 s, about 3.9 s serial plus 21 s of parallel work
(parsing is 16 s of it; the rest is workers' sealing, which reads
children's headers from far away). The serial part is consume (2.2 s)
and the deferred seal (1.3 s); after reading, latest lines (1.1 s),
fixups (0.4 s) and finish (0.5 s) are serial too. A larger minor heap
changes nothing.

Overlapping the coordinator (2026-12-21). Timing each part of the
pipeline on the Mathlib export: fill 1.2 s and the post-join seal 1.3 s
ran between batches with every worker idle; the workers' decoding is
23.6 s of CPU (parsing about 14 s of it). Now the coordinator fills the
next batch's buffers (a second set) while workers decode, and seals each
block's leftovers inside consume, overlapped with the next batch: a
worker takes as sealed everything below the previous batch and the
previous batch's terms its workers sealed (a frozen copy of their
flags), and never reads the others. Batch size (64 to 4096 blocks)
made no difference. Unchecked byte reads in the parser's two hot loops,
which check their bounds first anyway: parse-only bound 2.0 -> 1.8 s.
Mathlib export, 8 workers: read 7.0 -> 5.1-5.25 s, load 8.9 -> 7.1 s,
total 20.8 s (slean 12.0). Lean export load 1.11-1.15 s. Output
identical on all 318 repository exports; suites pass.
Latest lines beside finish (independent: finish reads neither latest
nor what the pass writes): 1.55 -> 1.27-1.30 s; Mathlib export load
6.6-7.0 s, total 20.6-21.0 s.

Kernel on equal input (2026-12-21). Lean export, kernel time by
threads, LeanOx / slean: 1: 7.16/6.88 s, 2: 3.78/3.50, 4: 2.05/1.89,
8: 1.22/1.13, a steady 1.04-1.08x: the kernels scale alike. At one
thread LeanOx's kernel takes 19.1B cycles (61.7B instructions) against
slean's ~17.8B. Mathlib export at one thread: 90.7 s against 64.8 s,
1.40x (1.24x at eight). So Mathlib makes LeanOx's kernel do more per
check, not scale worse. Profiles at one thread, Mathlib against Lean:
universe substitution and constants (sub_level, sub_list, sub_of,
mk_const, mk_sort) 9% against 2%, eval_at 15% against 10%,
intern_join 19% against 16.5%. intern_join on the Lean export: 28.1M
calls, 70% found, 1.13 probes each, ~53 ns a call: memory latency on
the value table, values and spines, not probing. Larger front cache
(2^17) and level memo (2^16): instructions -0.2%, time no better;
dropped. Next: why Mathlib's constants are evaluated under a
substitution so often (one level-list substitution and one intern per
closed constant met outside the front cache).
Counts at eight workers, Lean export / Mathlib export: evaluations
116M / 1356M (11.7x; slean's time grows 9.4x), evaluation misses 31M /
466M, inferences 27M / 199M, unfoldings 3.0M / 20.3M, constants
evaluated under a substitution 2.3M / 67M (30x), sorts 3.7M / 43M,
level-list substitution misses 0.48M / 23M (48x), level misses
0.75M / 30M. Mathlib unfolds universe-polymorphic definitions far more
per declaration, and every constant of such a body met outside the
front cache costs a level substitution and an intern. Since larger
caches did not help, the remedy is fewer such evaluations (an
instantiated body per declaration and level list, or levels substituted
lazily), a kernel design change.
Polymorphic bodies (unfoldings under a substitution): Lean export 1.19M
found in the memo, 59K evaluated; Mathlib 10.9M found, 4.19M
evaluated, and the distinct (session, declaration, substitution) among
those are 4.22M: nothing is evaluated twice within a session. Across
sessions it is: larger sessions, A/B twice on the Mathlib export at
eight workers: 2^17 values (2,400 sessions) 13.2/13.1 s kernel, 1070B
instructions, 5.0-5.2 GB; 2^19 (530) 14.4/14.6 s, 1041B, 5.5 GB; 2^21
(117) 15.3/14.9 s, 1032B, 6.6 GB. Fewer instructions, more time: the
larger tables leave the cache. The session size stays. So Mathlib's
extra kernel cost is the instantiation itself: each new (declaration,
levels) in a session evaluates the whole body again with the levels
substituted into every constant and sort. The structural remedy is to
evaluate a polymorphic body once with its levels symbolic and apply the
substitution where levels are compared, a redesign of how values carry
universe levels.
Bound for lazy levels: evaluating a polymorphic body makes about one
value (a closure): 4.19M of Mathlib's 163M values (2.6%), 61K of
Lean's 14.9M. The levels' cost is where the profile puts it, in
substituting the levels of constants and sorts as closures are applied
(sub_level, sub_list, sub_of, mk_const, mk_sort: 9% of Mathlib's
kernel samples, 2% of Lean's). Substituting levels lazily could win at
most about that: 1.40x -> ~1.28x at one thread. The rest of Mathlib's
gap is spread over ordinary evaluation, interning and inference. Not
started: the bound is below the cost of redesigning how values carry
levels until a second cause is found to go with it.

The same work, more instructions per step (2026-12-21). slean built
with its nbe-stats feature (SLEAN_LOG=nbe-stats), Mathlib export, eight
workers, against LeanOx's counters: evaluations 992M / 1356M (LeanOx
also counts front-cache hits), evaluation misses 452M / 466M,
inferences 193M / 199M, unfoldings 32.2M / 20.3M, new values 235M /
163M, sessions 12,862 / 2,400. At one thread on Mathlib LeanOx's kernel
runs 719B instructions in 242B cycles (IPC 2.97), slean's ~370B in
~174B (IPC ~2.1); on the Lean export 61.7B against ~45B. Per declaration
at one thread the gap is broad: 1.26x on slean's 1 ms-plus declarations,
1.61x on the rest. So the algorithm does the same work; LeanOx spends
more instructions per step, and more so on Mathlib.

Four kernel knobs that did nothing (2026-12-21, all reverted). The
spine's hash kept before the spine so a join hashes only new arguments
(slean's mk_apps): Lean export 7.31 vs 7.31 s, instructions +0.2%.
Sessions of 2^15 and 2^16 values at eight workers: 13.2-13.5 s against
13.3 s. Evaluation and inference memos of 2^17 and 2^16: inference
misses 69.5M -> 66.9M, kernel 14.3-14.4 s against 13.3-13.5 s. The
worker's arrays as unboxed int32 arrays in place of Bigarrays (one
dependent load fewer per read): cycles flat, instructions +2.8%.
The profile shares match slean's (evaluation ~39/40%, interning
18/11%, inference 7/8%).

The lead that is left: per evaluation call the two kernels cost the
same on both exports (LeanOx 62 and 67 ns, slean 58 and 64 ns), and
LeanOx makes 1356M calls on Mathlib to slean's 992M, where on the Lean
export it is 116M to 119M. Misses are equal (466M, 452M). The 1.37x in
calls is the 1.40x in time, if the two counters count alike: to check
first, by term kind as slean's evals_by_kind does.
Outliers at one thread (VectorBundle.prod 41x, a getD_flatten proof
28x) sum to about 1 s of the 27 s gap.

The extra evaluation calls are a trade, not the gap (2026-12-21,
temporary counters by term kind, reverted). Mathlib at eight workers,
LeanOx / slean: application calls 629M / 496M and misses 465M / 311M,
constants 534M / 352M and 132M / 56M, sorts 94M / 43M and 60M / 7M,
lambdas 56M / 48M, pis 38M / 37M. 339M of LeanOx's application misses
are eval_at's, which keeps no memo (17 per unfolding on Mathlib, 7.5
on Lean). With body_steps 0 every body goes through bind and the
memo: application misses 270M, below slean's, environments 46M ->
124M (slean 141M), kernel 12.3 s against 11.8 s; body_steps 8 gives
11.9 s and 512 gives 12.7 s. So with slean's counts LeanOx is no
faster: the gap is not in how many evaluations are made. A memo on
the whole beta redex would not pay either: about 36M betas, about 20%
of them an exact repeat of closure and arguments in the session, so
at most ~5% of the work for a probe on every beta.

The export reader's bound (2026-12-21, temporary timers, reverted).
Mathlib at eight workers, read 5.0 s: the coordinator is busy 4.65 s
of it (file reads 0.95, leftover seals 1.2, 4.37M names 0.7, 1.47M
constants 0.45, 1.07M records through JSON 0.85, the rest its loop),
and the workers' decode is about 24 CPU seconds (parse alone 11 at one
domain, 16 on eight; the rest writing 2.6 GB of nodes). So the read is
about 29 CPU seconds; perfectly balanced over eight domains that is
3.6 s, 1.4 s less than now. slean reads the same file in 0.95 s on
eight threads, at most 7.6 CPU seconds, with the same stages (parsers
that read their own ranges, one thread for names, levels and
declarations, fixers per chunk, a builder for cached data): its
advantage is CPU per record, about 4x, more than the staging. Parse
only is 2.0 s on eight domains (Record.digits and Record.next are 75%
of it; the JSON fallback 7%).

Leftover seals beside the next batch (2026-12-21). One domain seals
what a batch's workers could not, while the next batch is decoded and
the coordinator consumes: the coordinator's consume 3.5 -> 2.0 s, the
read ~4.9 -> ~4.2 s, the Mathlib export's load ~6.5 -> ~5.75 s at
eight workers (three runs each, interleaved with the build before).
Larger blocks alone (64 KB) gave 0.3-0.6 s by deferring fewer seals;
with the seals moved, 16-128 KB blocks are within noise, so the sizes
stay.

Installed Mathlib against slean after its 1.7 (2026-12-21). `make
bench-references MODULE=Mathlib JOBS=8 ROUNDS=3` over the Mathlib
cache and its packages, LeanOx 1183991, slean 1f374073a, load 14-27:

| Checker | Wall min/median | Footprint MB | Instructions | Result |
| --- | ---: | ---: | ---: | --- |
| LeanOx | 17.30 / 17.49 s | 3156 | 947.5B | 833,255 declarations, 0 errors |
| slean-kcheck | 25.95 / 26.22 s | 2444 | 787.0B | 815,215 accepted |

1.50x by minimum (1.41x on 2026-12-20). slean's .slean packs are a
separate, prepacked input and were not timed here.

The export against slean rebuilt at 1f374073a (2026-12-21, load 9-90).
Mathlib export, two rounds each: at 8 workers slean 9.71 and 10.00 s
(read 0.90-0.94, check 8.79-9.03), LeanOx 18.30 and 17.82 s (load 5.79
and 5.74, kernel 12.51 and 12.08); at 10 workers slean 9.77 and 10.58,
LeanOx 17.31 and 18.60. The 12.0 s quoted for slean before was an
older build. Record's number parser as a while loop: parse-only on the
Lean export at one domain 1.58 -> 1.54 s (three interleaved rounds),
dropped; 275K of its 14.2M records go through the JSON parser.

Installed Mathlib by phase, and the store cache (2026-12-21, eight
workers, LEANOX_STATS). Cache off, as bench-references runs it: load
4.80 s (open 1.13, names 0.48, decode 2.03, assemble 0.26, choose
0.22, order 0.15, decls 0.26), kernel 11.83 s, total 16.6 s. With the
store cache warm: load 0.65 s, kernel 11.36 s, total 12.0 s (the run
that writes the cache: load 14.6 s, of which write 4.7 s). The kernel
is 71% of the cold run and 95% of the warm one.

The closed-term cache indexed by term and substitution (2026-12-21,
dropped). Constants and sorts miss it 132M and 60M times on Mathlib
(slean 56M and 7M); mixing the substitution into the index took 2% of
the instructions (1051B -> 1030B on the Mathlib export, 106.0B ->
105.1B on Lean at one thread) and nothing measurable of the time or
the cycles in three paired rounds each.

Prepacked inputs (2026-12-21, eight workers, three interleaved rounds,
load 7-10). slean's package pack of the toolchain (v4.37.1 lib/lean),
Mathlib and its packages (`cargo xtask pack-convert DIR TREE` for each
.olean tree, then `cargo xtask pack-package TREE OUT`: 11,893 modules,
3.6 GB, 84 s to merge), checked with `slean-kcheck --olean --pack=OUT
-j 8 --stats`: 14.3-14.7 s (decoded and ordered 4.6-5.0 s, checked
9.6-9.7 s; 844,909 declarations, about 30K more than Mathlib's closure
since the pack holds every toolchain module). LeanOx on installed
Mathlib with its store cache warm: 12.0 s (load 0.65 s, kernel 11.4 s;
833,255 declarations). LeanOx's packed load is 7x faster; slean's
kernel is 1.18x faster.

Many cores on Morrobay (2026-12-21; x86_64, 18 cores, 36 threads,
shared with another build, load 7-84, so approximate). LeanOx dc09da1+
and slean 1f374073a built there from the staged trees.

Lean export, LeanOx load / kernel against slean read / check, seconds:

| Workers | LeanOx load | LeanOx kernel | slean read | slean check |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 5.61 | 12.72 | 0.98 | 15.72 |
| 2 | 3.28 | 7.04 | 0.54 | 6.27 |
| 4 | 1.87 | 3.18 | 0.33 | 3.32 |
| 8 | 1.55 | 2.01 | 0.23 | 1.84 |
| 16 | 1.53 | 1.35 | 0.30 | 1.39 |
| 24 | 1.66 | 1.23 | 0.29 | 1.16 |
| 36 | 1.73 | 1.23 | 0.37 | 1.14 |

Installed Lean closure (cache off), total seconds, LeanOx / slean:
30.7 / 24.5 at 1 worker, 3.91 / 4.99 at 8, 3.13 / 3.76 at 16, 3.01 /
3.60 at 24, 3.25 / 3.27 at 36. LeanOx's load is 1.64-1.73 s from 8
workers on (2.06 at 36) while its kernel goes 2.27 -> 1.18 s; by phase
at 8 and 24 workers: open 0.30 / 0.28, names 0.13 / 0.14, decode 0.65
/ 0.66, assemble 0.12 / 0.23, choose 0.17 / 0.10, order 0.12 / 0.10.

Mathlib export, load alone (LEANOX_ONLY=none), two rounds: read 11.9
and 11.5 s at 4 workers, 7.7 and 8.0 at 8, 7.1 and 7.0 at 16, 9.2 and
12.0 at 36; the coordinator's consume 3.9-4.4 s up to 16 workers and
5.4-7.1 at 36; fixups 0.7-1.1, latest lines and finish 1.8-3.5. With
the kernel (one round, load 16-84, erratic): LeanOx kernel 30.6, 18.0,
25.2, 17.1 s and slean check 21.7, 19.2, 21.4, 11.6 s at 8, 16, 24, 36
workers; slean reads in 1.4-2.2 s.

So the kernel scales with the cores and is at slean's level or better
per thread on this machine, and the load does not scale past eight
workers on either input: at 24 workers it is over half of the Lean
closure's time. The serial parts are the export reader's coordinator
(consume and file reads) and, for .olean files, decode's and the
phases after it.

Stock Lean's checker (2026-12-21, local Mac, load ~10 with a copy
running). `leanchecker --fresh Lean` (Lean 4.37.0: the Lean closure
replayed from an empty environment, one thread): 76.0 s wall, 66.8 s
user, 538B instructions, 1.6 GB resident. LeanOx on the same closure
(GOAL, 2026-12-20): 13.94 s at one worker, 2.26 s at eight. So about
5x stock per thread and about 30x at eight workers on checking.
Elaboration is the other way: Lean's front end on the LeanOx runtime
takes 3.1-3.7x stock's time.

Installed Mathlib on Morrobay (2026-12-21, cache off, one round, the
machine at load 13-110 from another build: only the pairs compare).
Total seconds, LeanOx / slean (--cold-proofs): 79.4 / 80.9 at 8
workers, 42.5 / 75.6 at 16, 49.9 / 67.2 at 24, 39.6 / 49.7 at 36.
LeanOx's load 19.6, 9.3, 17.2, 16.3 s (decode 12.8, 3.7, 6.2, 5.2) and
kernel 59.8, 33.1, 32.7, 23.2 s; slean's decode 12.6-16.0 s at every
count and check 58.9, 53.6, 37.6, 28.8 s. Too loaded to read the
phases; to repeat when the machine is quiet. The .olean files are in
~/src/lean/mathlib-oleans there.

The .olean load's serial floor (2026-12-21, local Mac, Mathlib, cache
off, LEANOX_ONLY=none, load 17-43). By phase at 4 / 8 / 10 workers:
open 1.16 / 1.02 / 1.23, names 0.58 / 0.58 / 0.62, decode 4.30 / 2.53
/ 2.35, assemble 0.23 / 0.25 / 0.30, choose 0.15 / 0.25 / 0.25, order
0.19 / 0.17 / 0.18, latest 0.14 / 0.08 / 0.07, decls 0.54 / 0.30 /
0.29; load 7.5 / 5.4 / 5.5 s. Open is a shared work queue over the
files (Module_files.discover) and decode is per module: both are
parallel work. Serial: names (one table of every constant's name),
choose, order and parts of assemble and decls, about 1.2 s, 7% of the
cold run at eight workers and none of the warm one (load 0.65 s from
the store cache).

The constant-name table sized up front (2026-12-21). Olean_store.load
made the table of every constant's name with room for 262,144 and let
it grow through Mathlib's 833K; sized from the sources' constant
counts, the serial names phase goes 0.62 / 0.54 / 0.57 s -> 0.40 /
0.41 / 0.36 s (three interleaved rounds, eight workers, load 17-80).
Installed Mathlib checks with 0 errors; suites pass.

Installed Mathlib on Morrobay, quieter (2026-12-21, 18 cores / 36
threads, cache off, one round, load 4-20 as another build came back;
LeanOx 00934b5-, slean 1f374073a with --cold-proofs).

| Workers | LeanOx load | LeanOx kernel | LeanOx total | slean decode | slean check | slean total |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 10.84 | 33.67 | 44.50 | 7.33 | 46.75 | 56.26 |
| 8 | 8.50 | 19.78 | 28.28 | 7.46 | 25.97 | 35.83 |
| 16 | 7.82 | 11.99 | 19.81 | 7.69 | 15.77 | 25.98 |
| 24 | 8.15 | 10.36 | 18.51 | 7.73 | 13.27 | 23.43 |
| 36 | 10.49 | 9.57 | 20.06 | 7.64 | 12.19 | 24.07 |

LeanOx is ahead at every count (1.20-1.31x) and its kernel is faster
than slean's at every count on this machine (1.27-1.39x). Neither
load scales: slean's decode is 7.3-7.7 s throughout, LeanOx's 7.8-10.8
s, 44% of its run at 24 workers and 52% at 36. LeanOx's load by phase
at 4 / 8 / 16 / 24 / 36 workers: open 1.30 / 1.45 / 1.62 / 1.44 /
1.57, names 0.71 / 0.76 / 0.81 / 0.80 / 0.80, decode 6.47 / 4.09 /
2.86 / 2.76 / 4.38, assemble 0.58 / 0.70 / 0.99 / 1.49 / 1.88, choose
0.27-0.34, order 0.27-0.44, decls 0.78 / 0.49 / 0.45 / 0.49 / 0.40.
Assemble gets slower with every worker added and decode turns back at
36: these, with open and names, are what holds the total at 18.5 s.

A module by name (2026-12-21). `leanox check MODULE` and `export
MODULE` look the module up in -I, LEAN_PATH and LEAN_SYSROOT/lib/lean,
so `lake env leanox check Mathlib` checks a project as leanchecker
does. The file's own directory now comes after those in the search
path: for a nested module (Mathlib.Data.Nat.Basic) it held another
Init. Suites pass.

The .olean load at many workers waits on the OS (2026-12-21).
LEANOX_STATS now prints each load phase's CPU time, the process's own
and the system's. Installed Mathlib, cache off, 18 cores / 36 threads:

| Workers | open | decode | assemble |
| ---: | --- | --- | --- |
| 8 | 1.54 s, 1.6 + 7.5 system | 4.13 s, 26.1 + 4.2 | 0.69 s, 0.9 + 2.9 |
| 24 | 1.46 s, 2.0 + 22.6 | 3.04 s, 39.8 + 11.9 | 1.61 s, 1.4 + 13.5 |
| 36 | 1.55 s, 2.3 + 24.0 | 3.55 s, 42.7 + 19.8 | 1.94 s, 1.9 + 18.7 |

Open and assemble do 1-2 s of work of their own and spend the rest in
the system: open maps 27.7K files, assemble first touches the store's
~2 GB in one mapping and unmaps the segments, and every domain added
contends for the same memory-map locks. The run faults about 10 GB
(2.6M 4K pages here, 656K 16K pages on the arm64 Mac, where open is
0.9 + 5.5 system at eight workers). A serial script that opens, maps
and touches every page of all 35.7K files takes 1.9 s with 1.5 s of
system time, so the contention costs several times the work.
Fewer domains for these two phases does not buy much (the rest at 24):
open 3.42 / 2.12 / 1.59 / 1.73 / 1.56 / 1.55 s and assemble 1.31 /
1.04 / 0.88 / 1.06 / 0.95 / 1.41 s at 1 / 2 / 4 / 8 / 12 / 24. Not
kept. What would: no second copy of the terms (decode a module where
it will stay, or move a segment's pages into the store instead of
copying them), worth at most assemble's 1.3 s of 18.5 at 24 workers
and 0.2 s of 17.3 at eight on the arm64 Mac; and decode, which has
40 s of CPU at 24 workers and takes 3.0 s where 1.7 would be even.

Decode at 24 workers is even but contended (2026-12-21). Timing each
module: the 11,313 decodes sum to 66 worker-seconds over 2.76 s, the
last begins at 2.76 s and the largest takes 0.33 s, so there is no
tail and nothing to reorder. Of the 66 s, 38 are CPU (26 at eight
workers: two threads a core from 18 up), 11 system and 17 blocked.
Not the minor collector: OCAMLRUNPARAM s=1M / 4M / 16M gives decode
2.88-3.03 / 2.99-3.01 / 3.40-3.46 s against 2.86-3.16 s. The blocked
time is the page faults again, 1.4M of them on the mapped files alone.
So the load past eight workers is bound by the OS's handling of 10 GB
of first touches, on this OS; left there.

Untagged integers bounded on the hottest kernel function (2026-12-21).
At one worker on the Lean export the kernel's self time is intern_join
17%, infer 13%, eval_at 12%, eval 11%. intern_join's hashing loop
compiles to about 21 instructions an element on arm64: 2 are the tag
(shift, or), 8 rebuild two 64-bit constants every iteration, 3 poll
for a safepoint, 1 reloads the array's data pointer. A stand-alone copy
of the loop over the same kind of array, best of five, ns an element
for runs of 3 / 8 / 32: tagged as in the kernel 1.80 / 1.36 / 1.48,
the multiplier held in a register 1.66 / 1.29 / 1.55, the hash as
int64_u 1.66 / 1.07 / 1.08. So untagged arithmetic wins 8% on the
short runs spines have and 21-27% on long ones, in a loop that is a
part of 17% of the kernel beside the table probes that miss the cache:
under 1% of the kernel from this function, and the evaluator proper
has fewer such loops. That agrees with the counts (twice slean's
instructions for 1.39x its cycles: the extra instructions are cheap).
An evaluator over untagged integers is not worth building. Not kept;
nothing was changed in the kernel.

Lazy universe levels, read again (2026-12-21): not worth building.
The 9% of Mathlib's kernel samples counted for levels is five
functions, and two of them stay under any design: mk_const and mk_sort
intern the value. sub_level and sub_list are already one memo probe
keyed by (level or list, substitution) after the first use in a
session, so what a lazy design removes is that probe, and it pays for
it with the kernel's main invariant: a constant carried as (levels,
substitution) no longer has one id for one meaning, and every equality
that is an id comparison today would have to substitute first. The
gain is a part of 9% on Mathlib and of 2% on Lean. Closed without a
prototype.

Assemble at many workers: runs of modules, one release (2026-12-21).
What made assemble slower with every domain was not the store being
one mapping: a C test first touching 2 GB takes 0.20 s with 24 threads
in one mapping (3.9 s system) and 0.30 s with a mapping each. It was
how the work was cut. One module at a time, 24 domains first touch
~80 KB pieces side by side; and each unmapped its segment as it went,
which stops every other domain's faults. Installed Mathlib, 24 load
domains, 18 cores / 36 threads, assemble's wall and system time:

| Cut | Wall | System |
| --- | ---: | ---: |
| a module at a time (before) | 1.28-1.43 s | 13.9 s |
| runs of 64 / 256 modules | 0.91-1.10 / 0.65-0.85 s | 8.2 / 5.0 s |
| runs by terms, 8 / 4 / 2 / 1 a domain | 1.14-1.20 / 0.81-0.83 / 0.69-0.74 / 0.64-0.70 s | 11.0 / 6.4 / 5.6 / 5.5 s |
| one run a domain, segments released after | 0.32-0.50 s | 1.2 s |

Releasing after, alone, did nothing (1.19-1.37 s). Kept: one run of
neighbouring modules a domain, equal in terms, and the release on one
domain afterwards (0.14 s). Holding the segments until then adds 70 MB
to the peak on the arm64 Mac (3.25 -> 3.32 GB). Assemble by workers,
before -> after: 8: 0.70 -> 0.31 s, 16: 0.99 -> 0.27, 24: 1.49 ->
0.32, 36: 1.88 -> 0.63; on the arm64 Mac at eight 0.27-0.47 -> 0.16-
0.19 s. Whole run on the x86 machine, one round, load 6-16: 28.4 /
18.6 / 18.2 / 16.3 s at 8 / 16 / 24 / 36 workers (28.3 / 19.8 / 18.5
/ 20.1 before), load 6.9-7.1 s from 16 up. Mathlib 833,255
declarations, 0 errors at each; suites pass.

Decode: proofless modules unmapped after, on one domain (2026-12-21).
The same cause as in assemble. Each decoding domain unmapped the files
of a module with no proof as it finished it, and an unmap stops the
other domains' first touches of their files. Unmapping them once every
module is decoded, on one domain: decode at 24 workers 2.60-2.78 s
(10.3 s system) -> 2.04-2.17 s (5.7 s), three interleaved rounds.
Decode by workers on the x86 machine, before -> after: 8: 4.1 -> 3.5
s, 16: 2.86 -> 2.27, 24: 3.04 -> 2.1, 36: 3.55 -> 2.07; on the arm64
Mac at eight 2.52-2.59 -> 2.44-2.50 s. Memory unchanged (peak 3.31 ->
3.32 GB, resident 9.7 GB). Whole run, installed Mathlib, x86, one
round, load 5-17, with the assemble change: 26.1 / 17.2 / 16.5 / 15.5
s at 8 / 16 / 24 / 36 workers (28.3 / 19.8 / 18.5 / 20.1 this
morning; slean 35.8 / 26.0 / 23.4 / 24.1), load 6.1-6.3 s from 16 up
(7.8-10.5). Mathlib and Lean 0 errors; suites pass.

Open: mapping every file before reading through any does not help
(2026-12-21). Tried for the reason that worked in assemble and decode:
discovery maps a module's files and at once names its constants, so
maps run beside first touches. Split into discovery (map, imports) and
a parallel pass naming the constants: open on the x86 machine 1.51-
1.62 -> 1.60-1.64 s at eight workers and 1.46-1.47 -> 1.53-1.56 s at
24 (system 23.3 -> 24.4 s), three interleaved rounds; on the arm64 Mac
0.80-1.15 -> 0.90-1.19 s. Reverted. Open's system time is the opening
and mapping of 27.7K files themselves, which more domains do not
speed up (1.55 s from four domains on).

Installed Mathlib on the x86 machine, both checkers interleaved
(2026-12-21 evening, three rounds, load 9-27, LeanOx 3fd630a's loader,
slean 1f374073a --cold-proofs). Whole run, minimum / median:

| Workers | LeanOx | slean | Median ratio |
| ---: | ---: | ---: | ---: |
| 8 | 25.1 / 29.1 s | 34.4 / 37.9 s | 1.30 |
| 16 | 16.8 / 18.2 s | 23.9 / 25.0 s | 1.37 |
| 24 | 15.4 / 16.4 s | 21.6 / 22.5 s | 1.37 |
| 36 | 14.3 / 15.0 s | 19.9 / 20.0 s | 1.33 |

Best kernel at 8 / 16 / 24 / 36: LeanOx 18.1 / 10.8 / 9.5 / 8.4 s,
slean's check 25.0 / 14.5 / 12.3 / 10.9 s. LeanOx's load 5.9-8.0 s,
slean's decode 6.8-8.3 s. LeanOx no longer turns back at 36 workers.

Linux, for the first time (2026-12-21 evening). A debian 13 container
in the x86 machine's Colima VM (16 virtual CPUs, 48 GB, the files on
the VM's own disk; the host's other build paused, host load 4-8), the
same 5.4.0+ox switch, slean 1f374073a --cold-proofs. A VM, so not
comparable with the bare macOS rows. Installed Mathlib, three
interleaved rounds that agree within 1%:

| Workers | LeanOx load | LeanOx kernel | LeanOx total | slean decode | slean check | slean total |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 11.2-11.5 | 40.3-40.6 | 51.6-51.9 | 13.6-13.8 | 57.5-58.2 | 72.6-73.3 |
| 8 | 9.0-9.2 | 24.3-24.6 | 33.5-33.6 | 13.5-13.8 | 33.1-33.8 | 48.1-49.0 |
| 16 | 8.6-8.8 | 16.0 | 24.6-24.8 | 13.2-13.3 | 20.3-20.7 | 35.0-35.4 |

LeanOx 1.40-1.44x ahead, 833,255 declarations, 0 errors. The phases
are not macOS's: open is 0.55-0.84 s (1.5 s there), assemble 0.29 s,
and decode 5.6-8.0 s, flat from 8 to 16 workers with 12 s of system
time. The C allocator's maps were a little of it (MALLOC_MMAP_
THRESHOLD_ at its 32 MB limit: 5.6 -> 5.1-5.3 s; one arena: nothing).
The rest was Compact.drop, which is madvise(DONTNEED) on Linux and
nothing on macOS: each decoding domain gave a module's file pages back
as it finished, and that interrupts every core.

| Linux, 16 / 8 workers | decode | whole run | peak resident |
| --- | ---: | ---: | ---: |
| pages given back beside the decoding (before) | 5.6-5.7 / 5.8-6.2 s | 24.5-24.7 / 32.6-34.3 s | 3.7 / 3.3 GB |
| never given back | 2.5 / 3.9 s | 22.1 / 32.3-32.7 s | 9.6 / 9.4 GB |
| given back after, on one domain (kept) | 2.6-2.7 / 4.0 s | 21.6-21.8 / 32.1-32.4 s | 8.9 / 8.7 GB |

Kept: Olean_store gives the pages back once every module is decoded,
with the unmaps. The peak now counts the mapped files while they are
read, as it always did on macOS (9.7 GB there); they are file cache,
and are given back before the kernel runs. Mathlib and Lean 0 errors
on macOS, suites pass; nothing changes on macOS, where drop does
nothing. With it LeanOx is 1.6x ahead of slean at 16 workers on Linux
(21.7 to 35.2 s) and 1.5x at eight.

The kernel phase on Linux is the VM's cost, not LeanOx's (2026-12-21).
At 16 workers LeanOx's kernel takes 16.0 s in the VM against 10.8-12.5
s on the bare machine, and slean's check 20.3-20.7 s against
14.5-17.2: the same factor, about 1.35. Faulting proof pages back in
after they are given up is not it: with the pages never given back
the kernel takes 16.6-16.7 s. Nothing to change.

The export reader on Linux, and 64 KB blocks (2026-12-21 evening).
Mathlib's export in the Linux VM (16 virtual CPUs, two rounds):
LeanOx load 11.7-11.8 s at eight workers and 14.6-16.0 s at 16,
kernel 21.7-21.9 / 13.4-13.9 s; slean read 1.5-1.8 s, check 16.9-17.2
/ 10.9-11.3 s. So slean is 1.8x ahead at eight and 2.2x at 16 there,
and LeanOx's read got slower with more workers: 9.2-9.6 s at eight,
12.0 s at 16, with consume only 4.0-4.4 s of it. The batches were too
small: a batch is 64 blocks of 16 KB, 1 MB, so the 6.5 GB file is
6,200 joins of every worker, and waking a domain costs more there.
Read at 8 / 16 workers by block and batch (one round, the host busy
again): 16 KB x 64: 9.24 / 11.97 s; 64 KB x 64: 7.39 / 7.85; 256 KB x
64: 7.11 / 7.64; 64 KB x 256: 6.85 / 7.16 with seals and consume up.
Kept: 64 KB blocks. On the arm64 Mac at eight workers, three
interleaved rounds, load 10-35: read 4.93-5.51 -> 4.34-4.96 s, load
6.91-7.37 -> 6.15-6.72 s; the Lean export's load 0.98-1.00 -> 0.94-
0.95 s. (The 16-128 KB trial earlier today showed nothing on a busier
machine.) Both readers agree on all 318 repository exports; the Lean
and Mathlib exports check with 0 errors; suites pass.

The export reader is balanced, not waiting on its coordinator
(2026-12-21 evening). Tried: the next batch's file read moved from the
coordinator to the domain that takes a batch's last block. Mathlib's
export, arm64 Mac, eight workers, three interleaved rounds: read
4.69-4.76 -> 5.06-5.09 s. Reverted. A sample by thread says why: over
the read the coordinator waits 4% of the time (file reads 15% of its
samples) and each of the seven workers 27%, so both sides are close
to full and work moved from one to the other is paid for there. Of the
workers' time nearly half is the text itself: Record.digits 3.5 s and
Record.next 3.1 s of about 14 s of samples, then Export_store's seal
and composite 1.1 s each. The reader's cost is its CPU (about 29
CPU-seconds to slean's 7.6), in parsing decimal numbers a byte at a
time and in placing each expression, not its coordination. Exports
are the like-for-like comparison, not the milestone; left here.

## 2026-12-23 · Review: slean's new kernel, conformance, and what is left

slean ca8239b4c against LeanOx 0.2.0 (c410ecc), arm64 Mac, 8 workers,
load 10-30. Mathlib export: slean checks in 56.9 / 57.0 s (58.0 with
fat LTO), LeanOx 21.3 / 20.2 s in all (kernel 14.4). Lean export: slean
3.3-4.8 s, LeanOx 2.3-2.4 s. On 2026-12-21 slean at 1f374073a checked
Mathlib's in 9 s; its log since then is mostly verdict fixes that make
the kernel remember exactly what stock Lean's does. Installed Mathlib
could not be compared: slean's main refuses 4.37 modules ("incompatible
header"). LeanOx there, cache off: 19.4-19.5 s (load 4.9-5.1).

Default first run (cache on, no valid file): load 14.2 s against 5.0 s
with LEANOX_CACHE=off, so writing the cache costs a cold run about 9 s.
Warm: load 0.71 s, kernel 13.5 s; with nothing to check
(LEANOX_ONLY=none) 0.89 s in all.

intern_join by number of arguments, Mathlib (counting build, reverted):
447M calls, 81% found; 84M with one argument and 171M with two (57%),
89% of those found. Two arguments fit in the value record if the count
moves into its first word. Not tried.

slean's 117 conformance vectors and 11 soundness exports against stock
leanchecker 4.37.0: LeanOx accepts none that prove something false. It
differs from stock in accepting rec_rule_proof_irrel and
rec_type_proof_irrel (a recursor equal to the kernel's own only up to
conversion), and bad_reader_no_metadata; it refuses
num_name_u64_boundary (a name number past 63 bits). Its refusal of
altered primitives is intended. Of closed_variables.lean's cases, added
unchecked to a module, it refuses all that stock refuses, and also five
that stock accepts, each comparing (s3 p).a with (s3 Q).a where s3
recurses on a proof. They fail alone too, so reused variables are not
the cause. two_ways in fast_kernel_many_arguments (60,000 arguments,
one at a time) takes 25 s: each application copies its whole spine.

tools/bench_references.py passes --cold-proofs and test/slean_kernel.py
reads crates/; slean has removed the one and moved the other to ports/.

## Exact recursors, proofs as majors, long applications (2026-12-23)

Three corrections from the review, then random tests against stock.

A recursor must be the term Lean generates. The path that compared only
up to conversion is gone; checking inductive blocks went from 1.0 to 2.5
CPU s on Mathlib. A recursor's major premise that is a proof is no
longer reduced (Lean 4.37's rule); no measurable cost. An application
past 256 arguments links to its earlier part: the 60,000-argument
declaration went from 32.5 s to 1.15 s on the same loaded machine.

Installed Mathlib, 8 workers, cache off, 0.2.0 against this, interleaved
on a loaded machine: 947B against 987-990B instructions (+4%); fastest
of three 18.5 s against 18.9 s in all, kernel 13.6 s against 14.1 s.
833,255 declarations, 0 errors. Exports: Lean 2.27 s, Mathlib 21.3 s.

`make kernel-fuzz` asks LeanOx what slean's generators ask stock Lean.
It found, all fixed: an `opaque` marked unsafe was checked as unsafe,
where Lean checks it as safe; `isReflexive` under `mdata`; universe
levels in a nested family's recursor not simplified as Lean does; and
nested families counted after reduction, not as written (unsafe types).
Left as they are: numbers past LeanOx's 8,000,000-bit budget, and the
`history` family, whose verdicts depend on what stock had cached. A
mutual block whose members disagree on safety or universe parameters is
not compared: an `.olean` file holds its definitions, not the block.

## The cache after the verdict (2026-12-23)

First check of installed Mathlib with no cache, 8 workers, three
interleaved rounds on a loaded machine, minimum: 27.4 s to 20.7 s (load
12.7 s to 5.1 s), peak memory 4.26 GB to 3.37 GB. The process left
behind has the 3.6 GB file in place 14 s later, at low priority on half
the cores; the next load takes 0.7-1.0 s.

## Trusted dependencies (2026-12-23)

`--trust-dependencies` on a two-module project over Mathlib (3 of
833,258 declarations checked): 0.93 s with a valid cache, 5.3 s without,
full check 15.1 s. An edit to the project invalidates the cache of the
whole closure, so the run after it is the 5.3 s one and rewrites all
3.6 GB. A cache of the dependencies with the project's modules decoded
on top would keep that run near 1 s. Not built.

## The cache after an edit (2026-12-23)

The entry above proposed a second cache for the dependencies. Instead
the one cache now survives an edit: the modules that changed and those
that import them are decoded on top of it (ARCHITECTURE, After an edit).
Single runs, arm64 Mac, 8 workers, a cache written before the edit:

| edit | decoded again | before | now |
| --- | ---: | ---: | ---: |
| two-module project on Mathlib, dependencies trusted | 2 | 5.3 s | 1.23 s |
| the same, full check | 2 | 19.6 s | 14.3 s |
| Mathlib.NumberTheory.LSeries.Dirichlet, all Mathlib | 22 | 19.7 s | 15.1 s |

"Before" is a run without a cache, which is what an edit used to cost,
plus a 3.6 GB rewrite in the background; now nothing is written. An edit
to Mathlib.Topology.Basic reaches more than an eighth of the files, so
the run loads everything and the cache is written again.

Proof blocks no longer store `latest`, which an edit could make wrong:
it is computed as terms are placed. The Mathlib file goes from 3.58 to
3.24 GB and a warm full check from 782.6B to 785.8B instructions (+0.4%).

## Arena review 1 · Application construction

A trial fused the traversal for building an application with the
traversal for hashing it. On the verified Init export at eight workers
(five interleaved pairs), minimum/median seconds were 1.3514/1.4099
against 1.3290/1.4162. Median paired candidate/control ratios were
0.999 for time and 0.992 for instructions. At one worker (three pairs)
the figures were 7.5875/9.2172 against 7.0788/8.8437, ratios 1.069
and 0.978. Dropped the change. Fewer instructions here did little
for the many-worker run and every one-worker pair took longer.

## Arena review 1 · Parallel export reader

The reader now proves its workers have disjoint ranges before they
write. A backwards scan of block starts gives each worker a limit.
The cursor enforces it even if the next block starts inside this one.
This uses the same parser as the worker. The next batch cannot touch
this batch until the join confirms all counts. No atomic operation per
term or per-row ownership bitmap. See [the invariants](ARCHITECTURE.md)
and [boundary cases](test/export_store_test.ml).

PluPlu's `23256c7` claims rows in groups. Its duplicate-id cases and
BLean's reordered sort keys informed the tests. LeanOx also compares
fixed grammar strings by words and checks each constructor's children
without allocating a temporary list. BLean's `de1f9ee` goes further
by tracking the text of the next id for a reported 0.7% saving. Keep
one checked decimal decoder here. Following Orleans K2, keep one
representation through checking, with closures and levels in the
worker session. Reusing expected types as inferred types would risk
retaining out-of-scope variables. The reader never makes that decision.

[Interleaved measurements](bench/astra1/reader.txt) on an M1 Max compare
with c16463f, which already includes the conversion repair. On the
838,926-declaration Mathlib export, eight workers used 6.9% fewer
instructions in the median pair. Median load time fell
from 22.85 to 13.24 s. End-to-end paired ratios were 0.984, 0.824 and
1.330. Median peak RSS fell from 5,446 to 5,284 MB. The machine was
busy with other builds and tests. Repeat on an isolated eight-core
Linux host before publishing any speed claim.

Separate stats runs reported 239 M vs 354 M minor words after loading
and 38 M vs 39 M promoted. There were 113,031,998 terms in both.
The comparison on Lean.ndjson includes the 4.37 conversion changes
as well, with 0.962 median paired instructions relative to ca2f12c.

On Init with eight workers the first three pairs all took longer
(median paired time 1.070). The seven-pair repeat won four rounds
(median 0.989) and used fewer instructions in all seven (median
0.923). At one worker all three instruction ratios were 0.914 and
the median time ratio was 0.765. The initial elapsed loss did not
repeat consistently. Keep the change for disjoint ownership and
lower work per export. The elapsed-time goal remains open.

## Decoding an export by the word (2026-12-27)

Parsing the records alone took about a fifth of a check of the Mathlib
export. The decimal loop spent 19 instructions a digit, on lines with 20
to 27 digits, and every fixed piece of the grammar computed string lengths
and bounds for four loads.

- [Record.number](lib/record.ml) reads eight digits from one word; the
  loop remains for longer numbers and the last bytes of a block. Astra's
  trial with four digits at a time had cost 9% more. Parsing Init at one
  worker: 8.32 to 5.47 billion instructions, with the unchecked grammar
  words (one bounds check in front).
- About 1% of the records, those outside the five common shapes, took a
  quarter of the parsing in Yojson's lexer. `Record.plain` reads the JSON
  that the exporter writes and leaves the rest to Yojson. Parsing Lean:
  12.99 to 9.11 billion.
- Sealing read children through a closure; now directly.

| Mathlib 4.38 export | Before | After |
| --- | ---: | ---: |
| Instructions, M1 Max, 8 workers (0.3.4, one run each) | 1,192 G | 1,018 G |
| Wall, x86 Linux VM on Morrobay, 8 workers (0.3.3, median of 4) | 38.9 s | 37.1 s |
| User CPU, same runs | 254.8 s | 237.5 s |

"Before" also lacks the disjoint reader ranges above. x86 ratios by round:
0.995, 0.957, 0.934, 0.936.

**Huge pages.** The large arrays ask Linux for them (`madvise`). On ARM
Linux, checking Lean, 0.92 of the time in five noisy rounds. On Morrobay,
turned off for the process with `prctl`, 0.966 of the old time against
0.947 with them: at most a small gain in that VM. Kept, since it is one
call and costs no memory there.

Tried and dropped:

- Asking for the next 64 MB of the file ahead (`posix_fadvise`): loading
  took the same time, also with the disk held to 700 MB/s, and more system
  time.
- `space_overhead` 400 or 1000 in place of the default: 1.7% fewer
  instructions on Mathlib for 0.5 to 1 GB more memory.
- OxCaml's optional passes over the control flow graph: no change. The
  register allocator `irc`: 0.4% fewer instructions on ARM; on x86 the
  few runs were too noisy to tell.

## Reading: near slots, and seals by every worker (2026-12-29)

Finding the copies had made reading slower than the kernel's gain was
worth. Two causes:

- Each open term looked at a random place of a 2 GB table. Now it looks
  near the place of its latest part's first copy. In file order these
  stand together, for new terms and for copies.
- A worker put off every term with a part in another block of the batch,
  and then all that depends on it: 48 of 113 million terms on Mathlib, 43%,
  sealed by one domain. Now each term says by its last word that it is
  sealed, and a worker returns to its own at the end of the block. 4.3
  million are left.

| Reading Mathlib 4.38, nothing checked | 424fe85 | slots | and seals |
| --- | ---: | ---: | ---: |
| M1 Max, 4 workers, busy, one run: wall | 12.5 s | | 9.7 s |
| the same, user CPU | 33.4 s | | 25.7 s |
| the same, instructions | 184.6 G | | 179.3 G |
| x86 Linux, 8 workers on 4 processors, busy: read step | 17.9-23.3 s | 15.1-19.8 s | 14.3-14.5 s |
| the same, user CPU | 64-80 s | 57-70 s | 54-55 s |

The whole check there, two runs each: 87.9 and 90.0 s against 93.3 and
95.0. To repeat on eight free processors.

The first form of the second change took 792 s of system time on Linux and
none on macOS: a worker that looks whether a term is sealed may be the first
to touch its page. The coordinator now writes to a batch's pages before the
workers start.

Larger blocks do not cure the second cause. `input` never gives more than
64 KB, so asking for more had changed nothing. With blocks really filled,
256 KB x 16 still leaves 34 million terms to one domain, 1 MB x 16 leaves 30.

## Where the instructions go, beside PluPlu (2026-12-29)

One Mac (M1 Max, 4 workers, busy), Mathlib 4.38, one run each:

| | PluPlu 652facb | LeanOx c746519 |
| --- | ---: | ---: |
| Reading | 2.9 s | 11.0 s |
| Checking | 11.2 s | 28.2 s |
| Instructions, all | 231 G | 716 G |
| Steps: values and types not found in a table | 225 M | 190 M |

LeanOx's reading alone is 179 G, so checking takes about 537 G. The kernels
do about as many steps, though they do not count them quite alike. So the
gap is the cost of a step, about three times PluPlu's, and not the work
avoided. The samples are spread out: eval_term 14%, intern_run 11%,
closure_of 8%, infer and compute 6% each, universe levels and constants
about 10%, the collector 8%.

Tried and dropped, on Lean's export:

- Going through a domain and the argument's type side by side before the
  domain is evaluated (PluPlu dd2ceab): 8% fewer evaluations that miss, but
  0.9% more instructions, since the value nearly always exists already.
- A front table for closed terms four times as large: no change.

## Every instruction of a check of Init, counted (2026-12-29)

Callgrind on x86 Linux, one worker, c746519, summed by
[callgrind_sum.py](tools/callgrind_sum.py). 34.6 G instructions, for 37.2 M
evaluations (7.2 M not found in a table) and 11.1 M inferences (2.8 M).

| Part | Instructions | Share |
| --- | ---: | ---: |
| Kernel (Nbe) | 21.0 G | 61% |
| Parsing (Record) | 3.4 G | 10% |
| Copies | 2.4 G | 7% |
| Placing and sealing (Export_store) | 2.3 G | 7% |
| Runtime and C, most of it the collector | 5.0 G | 14% |

In the kernel nothing stands out: eval_term 3.6 G, intern_run 2.0,
infer 1.8, compute and closure_of 1.2 each. 5.9 G of its 21.0 are attributed
to the reads and writes of table words in Ints. One costs about eight
instructions: two loads for the array and its data, the place, the load, and
the tag of an OCaml integer. Loops load the data pointer again each time
round.

OxCaml's builtins for raw pointers (`caml_native_pointer_load_signed_int32`)
compile to a single load, tried in a small file. A guess at what tables
behind such pointers could save is a tenth of all instructions (wrong: see
the next section). It would
give up the bigarray's safety for a pointer whose array must be kept alive.
The collector is at most about another tenth. Neither alone, nor both,
closes a gap of three times to PluPlu.

## Reading without an object for each record (2026-12-29)

Of the 95 million words a check of Init allocated, 78 were allocated while
reading: an object for each of 5.9 M applications and 1.0 M binders, and a
boxed 64-bit key for each term looked for among the copies. `Record.next` now
returns an unboxed `item`, and the key is unboxed. Fields of JSON records are
found by comparing strings, no longer by the polymorphic compare.

| Init, one worker, x86 | c746519 | 9f8afbf |
| --- | ---: | ---: |
| Words allocated while reading | 78 M | 28 M |
| Minor collections while reading | 92 | 44 |
| Instructions, whole check (callgrind) | 34.60 G | 33.21 G |

LeanOx beside PluPlu 652facb on the same export, both counted by callgrind:
33.2 G against 10.3 G (13.4 G when clang compiles PluPlu). Values worked out
7.23 M against 7.31 M, types 2.83 M against 2.07 M, but answers found again in
a table about 38 M against 15 M.

Measured and not built, or dropped:

- Raw pointers under Ints, guessed at a tenth above. The guess was wrong. An
  OCaml integer is tagged, and a bigarray access uses the tag in its address:
  two loads. From a raw pointer the compiler shifts the index first, which is
  two more instructions than it saves (compiled and read, x86).
- The front table asked before anything else in eval_term: 33.09 G, 0.4%.
- Vector instructions for hashing and comparing what a term reads. 23.5 M
  lookups read about three variables each; 75% of them read only the last
  eight of their frame. The loops cost about 7% of all instructions, and
  vectors would leave part of that, need certain processors, and need a second
  path for the other terms.
- Evaluating an argument before it is checked, as PluPlu does to have the
  values of its parts: a term that is not yet known to be well typed could
  run on.
- Reading a slot of Copies before claiming it, where its page is already
  touched. A lookup tries 5.4 slots, each with a locked instruction; this
  halves those, but takes more instructions in all: 33.36 G.
- A larger heap for new objects: OxCaml's default is already 1M words, and most
  of what survives it (11M words of 28M) also survives 2M (9M).

## The first 2 GB of Mathlib, counted (2026-12-29)

Init hides what Mathlib shows, so this piece of its export (264,853
declarations, 36.6 M terms) is now what callgrind counts. One worker:

| | instructions |
| --- | ---: |
| 9f8afbf | 188.6 G |
| Closed values kept by substitution too, tables emptied by memset | 182.4 G |
| Substitutions shared by constants with the same parameter names | 176.1 G |
| Whether a level is zero, without its normal form | 172.8 G |

- The table in front of closed terms was indexed by the term alone. A constant
  at changing universe levels kept putting itself out: 40.8 M of 83.7 M
  questions missed, 24.8 M with the substitution in the index, 17.5 M once
  substitutions are shared.
- A substitution was known by its constant and levels. Only the parameters'
  names matter. Evaluations that miss: 42.1 M before, 37.7 M now.
- 118,868 of 201,245 comparisons of levels failed, most of them against zero,
  through maps and sets of names. That was half of what the kernel allocated.

Two workers take 28.4 s there where PluPlu takes 10.5 s, for 56 M steps
against its 65.8 M. Of the 172.8 G, reading is about a quarter.

Bounded and not built:

- Leaving out of a substitution the parameters a term does not mention: 6%
  fewer evaluations that miss, before the cost of finding out.
- A front table four times as large: 22.4 M misses where there were 24.8 M.
- A lazier collector. With `o=200` 179.5 G and with `o=400` 178.1 G, where
  the default took 182.4 G; the heap grows by 60 and 150 MB. Better to leave it
  less to do: 49 M words are promoted while reading, and 17 M are live after.

All of Mathlib, 8 workers, Morrobay's Linux container alone on the machine, six
rounds, medians:

| | wall | load | kernel | user | memory |
| --- | --: | --: | --: | --: | --: |
| 424fe85, on the Arena's board | 35.43 s | 15.26 | 19.73 | 207.5 | 6.49 GB |
| f14843e | 30.57 s | 10.29 | 19.93 | 192.7 | 6.50 GB |
| 7c622ee | 29.35 s | 10.32 | 18.77 | 184.2 | 6.52 GB |

By round, 7c622ee took 0.823 to 0.835 of 424fe85's time.

PluPlu 652facb takes 48.2 G instructions for the same
piece on one thread, reading included, where 8c67149 takes 172.8 G. About 9 G
of its count is reading, against about 42 G here. Two of its habits, tried:

- It keeps the checked type of an argument on the argument's value, and takes
  the values of arguments from the application they belong to. A trial without
  the care that would need (a value forgets what beta leaves out, and an
  unchecked term may run on) skipped 15 M of 43 M lookups of types, but only
  2.6% of the inferences that miss: 170.1 G, 1.6% less. Not worth a new
  argument about soundness.
- It forgets what it knows 8 times on this piece, LeanOx 153 times:

| values in a session | instructions | evaluations that miss | values | kernel, 4 workers |
| --- | ---: | ---: | ---: | ---: |
| 2^18, now | 172.8 G | 37.7 M | 40.1 M | 14.9 s |
| 2^20 | 168.9 G | 35.8 M | 35.3 M | 15.3 s |
| 2^22 | valgrind failed | 34.1 M | 31.4 M | 16.8 s |

  Medians of three. Eight times larger caches for open and closed terms save
  4% of the misses and take 12% more time.

So sessions now hold 2^20 values. On all of Mathlib with 4 workers, three
rounds: kernel 39.2, 38.5 and 38.7 s against 40.4, 40.6 and 38.2 with 2^18, and
6.5 GB against 6.1. A lazier collector as well (`o=400`): 39.6, 38.5 and 37.2 s
and 7.5 GB. Not worth the memory.

## Tables the collector does not count (2026-12-29)

The first 2 GB of Mathlib took 35 major collections, 15 of them while the
kernel ran, though it promotes little. OxCaml's runtime counts the bytes of
every Bigarray it allocates as "dependent memory", and collects faster for each
of them. (`M` and `m` in OCAMLRUNPARAM change nothing here.) But a worker's
table is in use until a larger one replaces it or the run ends.

A trial left every `Ints` array uncounted. The version kept is more careful, for
programs that make many workers in one process: the tables a worker starts with
are counted as before, and only the ones it grows are not. An outgrown hash
table is freed at once, and all the tables that grow when a run has its results.

| Trial | 2^20 sessions | nothing counted |
| --- | ---: | ---: |
| 2 GB of Mathlib, one worker, callgrind | 168.9 G | 164.8 G |
| of this, marking and sweeping | about 9 G | 6.4 G |
| Mathlib, 4 workers, three rounds | 53.8, 49.3, 50.3 s | 50.2, 44.1, 48.6 s |
| Peak memory | 6.5 GB | 7.2 GB |

| Mathlib, 4 workers, three rounds | Total | Peak memory |
| --- | ---: | ---: |
| 2^20 sessions | 51.4, 51.8, 50.7 s | 6.4 to 6.6 GB |
| nothing counted, outgrown hash tables freed | 51.2, 49.8, 47.4 s | 6.6 GB |
| **the version kept** | 48.5, 49.4, 51.0 s | 6.6 to 6.7 GB |

The gain in time is about 3%, close to the noise of these runs. callgrind counts
164.8 G for the version kept, as for the trial.

Not kept: a minor heap of 4M words in place of 1M. It saves another 1.7 G on the
piece, but Mathlib takes 1 to 3% longer.

Looked at and left alone: `Record.number` takes 69 instructions for a number of
up to eight digits, and its code has nothing to spare. Of the 114 M words the
kernel allocates on the piece, 73 M are for inductive types, spread over the
building of their recursors.

## Compiler options (2026-12-29)

LeanOx is compiled with `-O3` and nothing else. callgrind on the first 2 M lines
of the Mathlib export, one worker:

| Added to -O3 | Instructions |
| --- | ---: |
| nothing | 8.423 G |
| `-regalloc irc` | 8.423 G |
| `-regalloc gi` | 9.432 G |
| `-vectorize` | 8.422 G |
| `-O4` | 8.448 G |
| the `-cfg-…` passes (peephole, shrink-wrap, merge, layout, propagation) | 8.386 G |
| `-experimental-optimizations` | 8.400 G |
| inline threshold 40, small functions 30 | 8.767 G |

With `-flambda2-join-points` and `-flambda2-result-types-all-functions`, with or
without the n-way join and deeper limits, the build fails; with them all the compiler (5.4.0-ox9) stops with a fatal error in ir_eval.ml. 0.4% is
not worth a list of options.

## Reading applications directly (2026-12-29)

Four lines of five are applications, written in one way, and their ids count up.
On the first 2 GB of Mathlib reading took about 42 G instructions where PluPlu
takes 9. callgrind on the first 2 M lines, one worker, each on top of the last:

| | Instructions |
| --- | ---: |
| 13cfd46 | 8.423 G |
| `Record.application`: a line compared with the text it must have, its id counted up as text and not read | 8.350 G |
| a term whose parts are ready is sealed from the values at hand, not written and read back first | 8.229 G |
| which variables a part reads, by one instruction (PEXT; a loop on ARM) | 8.084 G |

The first idea is PluPlu's, and so is PEXT for this. An inner function that captured the counter
allocated for every term and cost more than all of it saved: 8.514 G.

## Names outside the heap (2026-12-29)

After the first 2 GB of Mathlib are read, 17 M words are live. Some 13 M of them
were the file's 1.66 M names: a string, a block that says it is one, and three
slots of growing arrays each. The collector copied and marked them, though few
are ever spelled. Now a worker writes the names of its block as numbers and text
outside the heap (lib/export_names.ml), and the coordinator adds blocks together.
A constant's name waits in its own term, no longer in a pair beside it.

| | f5252ee | names outside |
| --- | ---: | ---: |
| first 2 M lines, callgrind | 8.084 G | 7.806 G |
| Mathlib, 4 workers, two runs: load | 15.3, 14.0 s | 12.8, 12.7 s |
| the same: total | 53.3, 51.6 s | 49.9, 50.5 s |
| the same: largest heap | 1.51, 1.36 GB | 1.29, 1.30 GB |

## One field and not the whole instance (2026-12-29)

Counted by what asked for them, on the first 2 GB of Mathlib: 4.2 M unfoldings of
definitions made 11 of the 35 M new values. Half of the unfoldings are of
projection functions, whose stuck projection is made only to be taken apart, and
another 0.7 M are of instances, of which all fields were evaluated for one. The
store now knows both kinds of definition (`Store.shapes_of`): a projection
function gives the field at once, and of an instance only that field is
evaluated. The idea is lojok's.

| The piece, 4 workers, two runs each | names outside | one field |
| --- | ---: | ---: |
| evaluations that miss | 37.0 M | 34.0 M |
| values | 35.6 M | 31.0 M |
| unfoldings | 4.25 M | 3.74 M |
| kernel | 13.6, 12.5 s | 12.6, 11.7 s |
| first 2 M lines, callgrind | 7.806 G | 7.676 G |

Tried and dropped: a partial application that several applications share, inferred
on its own so that the others find its type (also lojok's). 7.799 G, no gain.

## Exact masks up to variable 60 (2026-12-29)

The store's mask of what a term reads was exact below variable 30. Past that the
evaluator found the set itself, kept it in a table, and gave the term a closure in
place of an entry of the cache. On the first 2 GB of Mathlib that was 2.8 M of the
3.9 M evaluations of large terms, and 2.4 M of those read 13 values or fewer. The
mask now takes two words and is exact below 60. A term has seven words, not six:
450 MB more for Mathlib's 113 M.

| The piece, 4 workers, two runs each | 30 | 60 |
| --- | ---: | ---: |
| evaluations that miss | 34.0 M | 33.1 M |
| values | 30.9 M | 28.7 M |
| inferences that miss | 14.6 M | 14.1 M |
| kernel | 12.1, 12.4 s | 11.8, 11.7 s |
| callgrind, 1 worker | 149.0 G | 144.0 G |

(158.0 G for f5252ee, before names outside the heap and one field of an instance.)

Tried and dropped: inference results shared by declarations with the same universe
names in another order. The counts stay the same.

## A new value costs less (2026-12-29)

29 M values are made on the piece. Two changes: the words that remember facts about
a value are -1 before it is made, filled for the whole table at once and not one by
one, and an application with all its arguments on the stack, the usual case, has a
copy of `intern_run` to itself. 144.0 G to 140.4 G (2.6%).

Tried and dropped: finding whether an argument is open in the loop that copies it
(0.05%).

## Known answers found for less, and larger caches (2026-12-29)

Of 149 M evaluations on the piece 116 M are found again. Three changes there:

- What a frame holds is compared with a cache entry to the end, collecting the
  differences, with one test after the loop. The loop with a test on the way took
  24 instructions a variable, and nearly always went to the end all the same.
- Whether a term is closed is decided before the call. 68 M calls went through the
  function for open terms first.
- A session holds 2^21 values, not 2^20, and the caches have one size, where with
  more than two workers they were halved. The one for the types of closed terms has
  2^16 entries, not 2^13.

The first two: 7.531 to 7.444 G on the first 2 M lines (1.2%). All three, one worker
on the piece: 140.4 to 137.0 G. The sizes, on Mathlib
with 4 workers, by turns, on a machine with other work:

| Value cache, type cache, closed types, session (powers of two) | misses | types | values | user time, two rounds |
| --- | ---: | ---: | ---: | ---: |
| 14 13 13 20 (before) | 110.0 M | 43.2 M | 98.1 M | 174, 224 s |
| 14 13 16 20 | 109.6 M | 41.0 M | 97.9 M | 181, 214 s |
| 15 14 16 21 (now) | 104.8 M | 39.9 M | 93.6 M | 189, 219 s |
| 16 15 17 22 | 100.2 M | 38.4 M | 89.1 M | 189, 227 s |

So less work, and no less time that this could show. The largest sizes take more
memory still for nothing in time. Caches that never forget would leave 12.2 M of the
14.1 M types to work out on the piece.

## The collector looks less often while an export is read (2026-12-30)

What is read stays until the end, so looking for garbage finds little. While reading,
`space_overhead` is 1000 (`Export_store.patiently`); before the kernel starts it is
as before.

| Mathlib, 4 workers, two rounds by turns | before | now |
| --- | ---: | ---: |
| major collections while reading | 17, 17 | 6, 6 |
| load | 17.6, 15.3 s | 17.2, 15.4 s |
| load, while other jobs filled the processors | 42.2, 35.3 s | 26.0, 25.3 s |
| memory | 6.31, 6.35 GB | 6.41, 6.40 GB |
| first 2 M lines, callgrind | 7.401 G | 7.292 G |

So 1.5% fewer instructions for 0.1 GB, and no less time on a quieter machine.
An earlier comparison showed no difference in collections: both builds had the
setting by mistake.

## Recursors, bounded, and a polymorphic maximum (2026-12-30)

Skipping the comparison of recursors with those Lean would generate, in a trial build,
saves 0.80 of 7.29 G on the first 2 M lines, which are rich in structures: 1.4 M
instructions an inductive type, half of them the collector's. By the number of types
that is 4% of the piece and 2 to 3% of Mathlib, the most that a faster way could save.

Part of it was the runtime's polymorphic comparison: `max` on two integers in
`Term.allocate`, and `=` on levels where terms are interned. Both are typed now:
7.292 to 7.237 G.

## Latest lines only where they matter (2026-12-30)

After an export was read, one thread gave each of Mathlib's 113 M terms the last line
it depends on. A term is written before what uses it, so this matters only between the
first term of a constant and that constant's declaration: 18,729 ranges with 0.67 M
terms, 0.6% (`Export_store.latest_lines`). The rest of the array is never written; it
no longer asks for huge pages, since with them these few places kept 424 of its 432 MB.

Mathlib, 4 workers, 6 runs of each in turns, on a busy machine: loading 15.0 to 13.4 s
(means), peak memory 6.40 to 6.01 GB, the kernel's time the same within its spread
(42.8 and 43.7 s, single runs 40 to 46). Instructions on 2 M lines: 7.237 to 7.174 G.

## Every worker fetches a file's blocks: time with 8 processors (2026-12-30)

c86fbdc against 3a9e566, all of Mathlib 4.38, 8 processors in Morrobay's Linux
container during a quiet turn, four rounds by turns:

| round | 3a9e566: wall, load, kernel | c86fbdc: wall, load, kernel | ratio of wall |
| --- | ---: | ---: | ---: |
| 1 | 30.59, 11.74, 18.62 s | 25.42, 7.71, 17.51 s | 0.831 |
| 2 | 26.73, 9.07, 17.46 s | 24.84, 7.68, 17.01 s | 0.929 |
| 3 | 26.23, 9.19, 16.89 s | 24.60, 7.56, 16.89 s | 0.938 |
| 4 | 26.39, 9.25, 16.99 s | 24.82, 7.49, 17.17 s | 0.940 |

Round 1 began while other short jobs were ending and is disturbed for 3a9e566.
Loading falls from 9.2 to 7.6 s. The kernel's time is the same, and so is the
processor time (172 to 175 s against 171 to 173). Peak memory 7.9 to 8.2 GB
against 7.5 to 7.9. Busy threads on average: 6.55 against 6.95 of 8.

## Review: where a check of Mathlib spends its instructions (2026-12-30)

**The board** (LeanOx at 7beb6b6, read at 21:16 PST). Threads busy is the
processor time over the wall time.

| Mathlib | instructions | wall | processor time | threads busy | memory | instructions a processor-second |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| lojok | 64.0 G | 24.42 s | 117.0 s | 4.79 | 7.3 GB | 0.55 G |
| lean-meat | 66.6 G | 54.96 s | 54.2 s | 0.99 | 14.5 GB | 1.23 G |
| bee-lean | 74.0 G | 65.27 s | 64.6 s | 0.99 | 11.7 GB | 1.15 G |
| Diesis | 83.2 G | 13.32 s | 59.3 s | 4.45 | 9.6 GB | 1.40 G |
| doppio | 99.1 G | 60.68 s | 59.8 s | 0.99 | 11.4 GB | 1.66 G |
| PluPlu | 155.7 G | 5.10 s | 39.2 s | 7.68 | 3.9 GB | 3.97 G |
| sieve | 156.6 G | 11.11 s | 64.5 s | 5.81 | 3.3 GB | 2.43 G |
| Orleans | 165.0 G | 6.00 s | 43.9 s | 7.32 | 5.4 GB | 3.76 G |
| BLean | 210.0 G | 9.56 s | 52.6 s | 5.51 | 4.3 GB | 3.99 G |
| corn | 291.2 G | 5.74 s | 35.7 s | 6.23 | 0.7 GB | 8.15 G |
| LeanOx | 484.4 G | 18.26 s | 95.9 s | 5.25 | 7.0 GB | 5.05 G |

The checkers with the fewest instructions are not the fastest: theirs are
slow instructions, 0.55 to 1.66 G a processor-second, in 7 to 14.5 GB. LeanOx
runs 5 G a second, so its instructions are cheap ones, and it runs too many of
them. Of its 95.9 processor-seconds about 73 are the kernel's 9.33 s on 8
threads, which leaves about 23 for 8.67 s of loading: 2.6 threads busy.

**By kind of work.** The first 2 GB of Mathlib on one worker, callgrind,
137.0 G (3b5ac72), summed by [callgrind_sum.py](tools/callgrind_sum.py) and
then by function:

| Part | Instructions | Share |
| --- | ---: | ---: |
| Kernel (Nbe) | 84.7 G | 62% |
| of which evaluation: lookups, new values, closures, calls | 49.1 G | 36% |
| of which inference and the check of arguments | 18.6 G | 14% |
| of which conversion, reduction and the rest | 12.9 G | 9% |
| of which universe levels and constants | 4.1 G | 3% |
| Runtime and C: the collector 8.2 G, copying 2.3 G, the reader's seals 1.1 G | 17.3 G | 13% |
| Parsing (Record) | 12.5 G | 9% |
| Placing and sealing (Export_store) | 10.9 G | 8% |
| First copies (Copies) | 7.4 G | 5% |
| Terms of the substitution checker | 1.9 G | 1% |
| The kernel's exact tables (Int_table) | 0.8 G | 1% |

Reading is about 34 G, a quarter. The largest functions: the lookup of an
open term's value 15.0 G, the lookup of its type 7.7 G, interning an
application 7.2 G, the reader's loop 7.1 G, evaluating an application 6.6 G,
closures 5.6 G, numbers in the export 5.6 G.

**By question.** 149 M evaluations, of them 68 M of closed terms; 116 M find
their answer. About 43 M questions about types, of which 29 M find theirs.
The lookup of an open term costs 186 instructions for its value (15.0 G over
81 M) and 179 for its type; that of a closed term 42. Each value an open term
reads adds about 31 instructions, 14 to hash it and 17 to compare it (compiled
and read), and about 90 are the same for every lookup. All the questions
together, answered or not, cost 25.5 G, 19% of the piece. If they were free,
the piece would still take 111 G, more than twice PluPlu's 48 G.

**What other checkers do** was read in PluPlu, Orleans, lojok and Diesis,
whose licences allow it. Their kernels have LeanOx's design. The differences
found, and LeanOx's own bounds for them:

| Their way | Bound here |
| --- | --- |
| A reader with no coordinator, no heap objects and no second decode | reading is 34 G of 137 G; aim below 20 G |
| An exact table by term and environment in front of the lookup by values (lojok, Diesis) | pays from about one answer in nine found in the frame that stored it; to count |
| One entry for value and type, and the checked type on the value (PluPlu, Orleans) | 1.6% in part on 2026-12-29; the whole of it is to count |
| Keys compared as vectors or windows | the loops over what a term reads are about 8% of all; a window over the last eight slots would save about 4% |
| Light declarations ordered by the types of their binders (Orleans) or by name (lojok) | to count: one run on one worker |
| A kernel that only accepts, before an exact one | the exact table of closed applications is 0.6% |
| Recursors compared, not generated (lojok) | 2 to 3% of Mathlib (above) |
| No collector | 8.2 G of 137 G, 6%; the reader and the substitution checker allocate most of it |
| Layout by hand, and builds guided by a profile | closed above (raw pointers, untagged integers), or not to be had for OxCaml |

bee-lean and lean-meat were not used: their licence (MIT with a "No Claude"
clause) excludes it.

**OxCaml 5.4.0+ox, tried in small files outside the tree.**

- *Unboxed arrays are no lever.* The loop that hashes what a term reads, over
  a Bigarray of `int32` as `Ints` has it and over an `int32_u array`: 14
  instructions a round in both. The array saves the load of the Bigarray's
  data pointer and pays an addition for it. Reading two fields of a value: 8
  instructions with the Bigarray, 10 with the array. Two of the 14 are the
  poll that OCaml 5 puts in every loop.
- *The compiler can check the parallel design.* `Domain.Safe.spawn` takes a
  portable closure. It refused a worker that increments a counter of its
  parent ("this value is contended"), and one that reads a plain Bigarray of
  its parent. It accepted a table behind an abstract type declared
  `value mod portable contended` with `[@@unsafe_allow_any_mode_crossing]`,
  each worker with a counter of its own, and immutable arrays and atomics
  with no assertion at all. Uniqueness does not fit a builder that many
  domains write.
- `[@zero_alloc]` and its checker are part of this compiler
  (`-zero-alloc-check`).

**What follows** is in [GOAL](GOAL.md): the reader first, since it is the
one large part with a known remedy; then the kernel's lookups, by count.
