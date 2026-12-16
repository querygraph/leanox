# Working on LeanOx

The active goal, current status and next milestone are in `GOAL.md`;
keep it current.

## The goal

All of Lean in OxCaml: the fastest and the most beautiful version of Lean
at the same time, built on OxCaml's parallelism and ML's architecture
(modules, functors, types, immutable data shared freely across domains).
It proves itself and interoperates with Lean.

**Beauty that enables performance.** The speed should come from the shape
of the design, not from tricks layered on top of it. A frozen store that
every domain reads without locks, a scheduler that keeps every core busy,
an evaluator whose data layout makes the common case one read: these are
both the beautiful version and the fast one.

## What wins

- **Many threads are what count.** LeanOx is meant to run on many cores,
  and it is judged there. Losing to another checker on one thread is fine
  if we win on many. Parallelism is designed in from the beginning, not
  bolted on.
- **Sound first.** A kernel optimization that adds a failure mode, an
  overflow, a fixed limit or an unstated invariant is not an optimization.
- **DRY.** One implementation of each idea. An experiment lives beside the
  real thing only while it is being compared, then one of them goes.
- **Write OxCaml for human readers.** Review the code you touch for
  clarity, duplication and misplaced responsibilities. Keep files small
  enough to review in one sitting. Give each module one coherent job and
  a narrow interface. Use ML types and functors to express what is shared
  and what varies. Keep invariants beside the code that enforces them.
- **Preserve performance in every refactor.** Measure the affected paths
  before and after, including many domains, allocations and memory where
  relevant. Investigate noisy results. Rework or drop any abstraction
  that costs performance.
- **No thousand small cuts.** A change worth 1% that makes the code harder
  to read, removes a diagnostic, or packs bits where a field would do is
  not worth keeping. Prefer one structural change worth 5% to five tricks
  worth 1% each.

## How to work

- Keep the reference clones in `~/src/lean/{slean,gruszka}` current.
  `tools/pull-references.sh` runs several times a day on the development
  Mac. It fast-forwards clean main branches only. Record the revisions
  used in comparisons and rebuild binaries after upstream changes.
  `make bench-references MODULE=Lean JOBS=8` does both. For an export,
  pass its `.ndjson` path as `MODULE` so all three checkers read the
  same input. Report any prepacked Susz timing separately.
- Measure before building: bound what an idea can win before spending days
  on it (see `SHARED.md`, where the bound came in far below the estimate).
- Compare like with like: interleaved runs, minimum and median
  (`tools/ab.sh`); a single run on a busy machine varies by about 6%.
  Inspect the paired time and instruction ratios too. Each ratio
  compares the two builds in the same round.
- Each checkpoint is a code commit and a separate `HANDOFF.md` entry; keep
  `ARCHITECTURE.md` current.
- Keep a current resume section at the top of `HANDOFF.md`. Refresh it
  at every checkpoint, when a long run starts, fails or finishes, before
  a context or usage limit, and before ending a work turn. Record the
  verified baseline, live handles and log paths, uncommitted experiments,
  outstanding failures and the next reproducible check. Preserve earlier
  checkpoint history below it. Verify live processes before restarting.
- Never enable IR during proof checking; no logical fallback bodies for
  runtime externs.
