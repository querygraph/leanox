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
- **No thousand small cuts.** A change worth 1% that makes the code harder
  to read, removes a diagnostic, or packs bits where a field would do is
  not worth keeping. Prefer one structural change worth 5% to five tricks
  worth 1% each.

## How to work

- Measure before building: bound what an idea can win before spending days
  on it (see `SHARED.md`, where the bound came in far below the estimate).
- Compare like with like: interleaved runs, minimum and median
  (`tools/ab.sh`); a single run on a busy machine varies by about 6%.
- Each checkpoint is a code commit and a separate `HANDOFF.md` entry; keep
  `ARCHITECTURE.md` current.
- Never enable IR during proof checking; no logical fallback bodies for
  runtime externs.
