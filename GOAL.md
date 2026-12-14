# The active goal

Implement the whole of Lean in OxCaml as LeanOx, with the most beautiful,
DRY, parallel-native architecture: as fast as slean on one thread or close
to it, and faster than slean on many threads.

This file is kept current. When the goal, the status or the next milestone
changes, update it in the same commit.

## Principles

- **Parallel-native.** Every subsystem is designed to run across domains
  from the start: immutable data shared freely, private state per domain,
  work scheduled so every core stays busy. Many threads are where LeanOx
  is judged.
- **Beauty that enables performance.** Speed comes from the shape of the
  design (data layout, sharing, scheduling), not from tricks layered on
  top of it.
- **Generalize, don't special-case.** When optimizing, look for the general
  mechanism that covers the cases, not a fix per case. Do not fragment the
  code into a thousand pieces.
- **DRY.** One implementation of each idea. An experiment lives beside the
  real thing only while it is being compared.
- **Sound first.** No optimization that adds a failure mode, an overflow,
  a fixed limit or an unstated invariant.
- **Open to the community.** Extensibility and maintenance come first:
  clear module boundaries, documented invariants (`ARCHITECTURE.md`), code
  a newcomer can read and extend.
- **Proves itself and interoperates with Lean.** LeanOx reads and writes
  Lean's `.olean` files and checks Lean's own libraries.

`AGENTS.md` has the working practices (measurement, checkpoints).

## Where we stand (2026-12-14)

**Kernel: done to the bar.** `leanox check` verifies Lean's `Init`, `Std`
and `Lean` libraries from their `.olean` files (212,552 declarations, 0
errors), with an evaluation kernel over a frozen store shared by all
domains.

| Kernel, seconds | 1 thread | 8 threads | 16 threads |
| --- | --- | --- | --- |
| Lean, M1 Max: LeanOx / slean | 10.94 / 9.20 | 2.51 / 2.89 | |
| Lean, Xeon 18-core: LeanOx / slean | 13.19 / 11.52 | 3.81 / 3.68 | 2.93 / 3.02 |
| Std, Xeon 18-core: LeanOx / slean | 9.80 / 8.22 | 2.52 / 2.61 | 1.80 / 2.24 |

About 1.2x slean on one thread; ahead at eight threads on the M1 Max and
at sixteen on the Xeon. Charts: `bench/compare.png`, data
`bench/morrobay.json`. Remaining kernel ideas are worth a few percent each,
so kernel speed is a regression guard now, not the focus.

**Coverage: the main gap.**
- Front end: `leanox native` elaborates a Lean subset with a small built-in
  prelude; it cannot yet import `Init` and elaborate real Lean source.
- Runtime: 237 runtime externs are still open (726 covered natively or by
  family, 66 by exported Lean code); Lean's own front end reaches 46 of
  them (`tools/ir_reach`). Apart from sockets (18), the SAT solver (10) and
  Windows time zones (2), they are the bridge to Lean's front end:
  metavariable instantiation, the kernel, environments, initializers,
  `.olean` regions and `Expr.dbgToString`. Pointer identity and the
  expression and level operations are done.
- Instance search lacks Lean's full discrimination tree, default instances
  and source declarations with `extends`.

## Next milestone

Elaborate `Init` from source, in parallel, producing `.olean` files that
LeanOx and Lean both accept. It is the largest coverage step and the
largest parallel workload, so it tests the architecture where it matters
next.
