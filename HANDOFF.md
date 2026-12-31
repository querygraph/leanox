# LeanOx development handoff

**2026-12-30 resume · 23:00, on Morrobay.** Goal: a beautiful Lean on OxCaml, among
the top in the Lean Kernel Arena. At most 4 processors for leanox-arena until Rat
says otherwise. Scripts, profiles, logs: ~/work/leanox (its rules:
~/work/README.md), not /private/tmp.

**The owner said yes to the plan (22:07): step 1 of GOAL, "One reader, on every
worker", is in work on checkpoint/simp-index.** Time with 8 threads leads over the
instruction count; bee-lean and lean-meat stay unread; whether the native front end
leaves main waits for step 2. Nothing of step 1 is committed yet.

What step 1 has to remove, measured on Mathlib with 4 workers on a busy machine
(~/work/leanox/tools/tail.sh, tail2.sh; tree /w/next/tl is pf with marks): reading
14 to 20 s, held back by the coordinator's 5.1 s of its own work; then a serial tail
of 2.6 to 3.0 s: the table of constants by name 0.7, each constant's declaration by
its spelling 0.8, the declarations' array 0.6, cases, operations, matchers and shapes
0.5 together, latest lines 0.1 (18,729 ranges, 668,622 terms). The piece has
38,507,022 lines: 80.9% applications, 7.4% lambdas, 4.8% function types, 4.3% names,
1.5% constants, 0.9% declarations (~/work/leanox/tools/kinds.py). Reading costs
about 880 instructions a line there.

The design being built (not yet in ARCHITECTURE):
- A run is 16 blocks of 64 KiB, taken by one worker. Before the scan every run's
  first term id is read from its first lines, so each worker knows its range, and
  the pages of all rows are written to once.
- Scan, by all workers: terms as now; names into the worker's own rows and text;
  a constant's row at once, with its name's id and its levels in the worker's
  numbers; every other record's line kept as text, with how many terms, names and
  levels came before it. Nothing is boxed for a line.
- A run is complete when all its terms are sealed. A worker seals what waited in
  its run once all runs before are complete. So nobody seals for others and
  nobody waits at a batch's end.
- Then, serially and briefly: the runs' counts must follow each other; levels in
  file order; each constant's list of levels.
- Then by all workers again: the kept records through the exact reader's own
  decoder (Reader.decode, split into a consumer and its driver), run by run;
  constants find their declaration through a table by name id, by spelling only
  where that fails.
- Gate as in GOAL. With one worker every word must equal today's.

**On the board: 7beb6b6.** Everything right; Mathlib 484.4 G instructions, 18.26 s,
7.0 GB: 23rd of 36 by instructions, 12th by time, 26th by memory.

**Pull request 677 has c86fbdc since 21:57** (commit 78afa08 in the fork, title
"Update LeanOx to c86fbdc"), for the merge at 00:17. Its CI passed at 22:17. After the
merge: read the board
(`python3 -I ~/work/leanox/tools/rank.py board.json`), record it here and in GOAL.

**c86fbdc with 8 processors** (Rat's quiet turn, 21:52 to 21:56, four rounds by
turns, ~/work/leanox/check-c86fbdc/timing8/pk8-2152.log): 24.6 to 25.4 s where 3a9e566
takes 26.2 to 30.6; 0.93 to 0.94 of its time in rounds 2 to 4; loading 9.2 to 7.6 s,
the kernel the same (FASTER).

**pause5.sh** runs again since 21:56 until 31 December 12:00. It pauses the container
whenever ~/.bench-turn/who does not begin with "LeanOx": Rat's "rat for leanox" paused
it in our own turn. For a turn of our own, stop the script first (by its process id),
unpause, and start it again afterwards.

**Licences of the checkers that were read.** PluPlu, Orleans (Apache 2), lojok (MIT)
and Diesis (Apache 2) may be read for ideas; pointers into them are in
~/work/leanox/studies/2026-12-30-leaders.md. **bee-lean and lean-meat are under "MIT +
NO CLAUDE": do not read them and take nothing from them** unless the owner decides
otherwise. A study of the two was made before the licence was seen; its clones in the
scratchpad are removed and nothing of it is in the plan.

Small files that try what OxCaml 5.4.0+ox checks and compiles (modes, unboxed arrays):
~/work/leanox/probes, built in the container with build.sh and modes.sh there. The
profile of the piece by function: ~/work/leanox/profiles/ck.txt (137.0 G).

Asked and open:
- Rat, for 31 December: can a worker's or a checker's state be started or reset twice
  here, as one long record in a small file did in PluPlu? To read and answer.
- Rat: may Capitola's stopped container leanox-linux-dev go? Answered "keep" until the
  owner says.

**Earlier on 2026-12-30, 19:50.** Goal: among the top in the Lean
Kernel Arena. At most 4 processors for leanox-arena until Rat says otherwise;
pause5.sh runs until 31 December 12:00. Scripts, profiles, logs: ~/work/leanox (its
rules: ~/work/README.md), not /private/tmp.

**On the board: 7beb6b6** (pull request 666). Everything right; Mathlib 484.4 G
instructions, 18.26 s, 7.0 GB: 23rd of 36 by instructions, 12th by time. Before it
8c67149: 594.1 G, 17.35 s, 6.7 GB; in turns here 7beb6b6 is 8% faster (PluPlu's runs,
not to be published). The next ahead: 480.8, 457.3, 431.8, 418.2, 385.0 G. Ranks:
`python3 -I ~/work/leanox/tools/rank.py board.json`.

**Pull request 677, opened 17:33 for the merge at 00:17, has 3a9e566**, checked in full
(~/work/leanox/check-3a9e566/log-fx). main is at it and notes.

Threads that wait: the kernel keeps all busy; loading does not. Since 3a9e566:
- 772c8a3, an export's latest lines only where they matter: loading 15.0 to 13.4 s with
  4 workers, 0.4 GB less (FASTER, last section).
- c86fbdc, every worker fetches a file's blocks, and the tables by constant are made by
  all. The gain shows only with 8 workers: NOT measured yet. Before it the coordinator
  had 6.9 s of its own work in 12.4 s of reading, now about 4.7 (takes in 1.5 M
  constants 1.8 s, 1.2 M other records 3.4 s, both on a busy machine).

**c86fbdc is checked in full** (finished 19:33; ~/work/leanox/check-c86fbdc/log-pf), and
main is at it. Only ir_plugin and ir_eval fail, as always on Linux. Pull request 677
gets it if the slot below shows no loss by about 23:15; else a new one before 07:15.

memcheck with 4 workers reported invalid writes this time, in caml_c_call. They are
false: valgrind takes a jump of less than 2 MB between two stacks for growth of one,
and a fiber's stack from malloc may lie 134 KB from a thread's. By chance, and with
3a9e566 too: 5 of 12 runs with the usual threshold, 0 of 13 with
`--max-stackframe=80000` (tools/mcswitch.sh). Give that option from now on.

**Rat gives a slot of about 6 minutes with 8 processors** at the end of tonight's quiet
time (from 19:00 at the earliest). Then: `docker update --cpus 8 leanox-arena`, Mathlib
with -j 8 in turns, /w/next/fx (3a9e566) and /w/next/pf (c86fbdc), then back to 4.

In this order on checkpoint/simp-index:
- c746519, near slots and seals by every worker. Checked in full.
- 9f8afbf, reading without an object for each record. Checked in full.
- f14843e, closed values by substitution, memset. Checked in full.
- 7c622ee, shared substitutions. Checked in full (/w/next/log-ps3). In the
  suites ir_eval stopped earlier than usual, once: stock Lean's event loop had
  not settled in the 5 ms loopActivity gave it. LeanOx's answer was right. The
  test now waits 50 ms.
- 8c67149, whether a level is zero asked directly. Checked in full
  (/w/next/log-lz). lake-codegen and ir-family ran out of time in the suites,
  because the container was paused meanwhile; both pass when repeated.
  **Arena pull request 663**, opened 09:58, for the merge at 16:17.
"Checked in full" always leaves ir_plugin and ir_eval, which fail on Linux as
they did before (lean_initialize is undefined).

The timed turn of 29 December, 08:45: 7c622ee takes 29.35 s for Mathlib with 8
workers, where 424fe85 takes 35.43 (FASTER, last section). pause5.sh pauses the
container in the others' turns, until 30 December 00:00.

- Sessions of 2^20 values where they had 2^18 (the commit before this note):
  2.3% fewer instructions, 350 MB more on Mathlib. Checked in full
  (/w/next/log-s20). Not in pull request 663.

- 13cfd46, a worker's grown tables are not counted by the collector and are given
  back (FASTER, last section): about 3% less time on Mathlib. Checked in full, and
  valgrind's memcheck finds nothing (/w/next/log-ug). test/eval_command.py
  --oracle takes 9.6 GB with any version, so the suites need a limit of 14 GB.

callgrind on the first 2 GB of Mathlib: 164.8 G for 13cfd46, 172.8 G for 8c67149
(/w/next/cgm/r_ug). Compiler options gain at most 0.4% (FASTER, last section).

In work: reading costs 42 G of 165 on the piece, PluPlu's 9. The commit with this
note reads applications directly (FASTER, last section): 4.0% fewer instructions
on 2 M lines, 513 Arena files right, Mathlib and Cslib without errors, reader and
store tests pass. callgrind on the piece: 158.0 G, was 164.8 G.
pause5.sh is stopped since 18:48; start it again after the quiet time.
Next in reading: Copies tries 5.4 slots a term, PluPlu follows a link from the
newest part.

After it, "Keep an export's names outside the heap" (tree /w/next/nm; FASTER, last
section): 3.4% fewer instructions on 2 M lines, 0.1 to 0.2 GB less heap on Mathlib.
Reader, store and Arena files pass. NOT yet checked in full; that comes with what
follows it tonight, for a pull request before 07:15 (merge at 08:17).

Three more since (FASTER, last sections), all on checkpoint/simp-index:
- dc2d688, one field of an instance and not all of them (`Store.shapes_of`).
- ba398e7, exact masks up to variable 60; a term has seven words. The cache format is 9.
- b88c2f5, new values cost less. test/evaluator_test.ml covers these; each fault
  put in on purpose makes it fail.
callgrind on the piece: 158.0 G for f5252ee, 149.0, 144.0, 140.4 G for b88c2f5.
Mind the script: /w/next/cgp.sh TREE counts that tree's own build, and the log's
"Command:" line names it.

Dropped: type and value of an argument in one lookup (lojok: 0.7% worse); universe
names in another order sharing their types (no change).

The direct reader itself: checked in full by 20:28 (/w/next/log-ap): only ir_plugin and ir_eval fail, as
always on Linux. main is moved to it, and pull request 666 now names f5252ee
instead of 13cfd46 (moved 20:30, for the merge at 00:17). If its CI fails, put
13cfd46 back before 23:15.
Looking first at the slot of a term's newest part saves 0.25%: dropped.

Rat's comparison of four checkers, 29 December 19:00, 8 threads: Mathlib PluPlu
6.65 s, Orleans 8.01, BLean 10.50, LeanOx (8c67149) 29.70 with 183 s of CPU, so
about 6 of 8 threads busy; Cslib 2.56, 2.86, 3.93, 11.15. The Arena's machine takes
17.35 s for LeanOx. Times: ~/src/pluplu/build/keep/dev/slot77.log. Again on 30
December 08:30 to 08:50: at 08:25 `docker update --cpus 16 leanox-arena`, stop
pause5.sh before, back to 4 when Rat says so, nothing heavy from 08:25.

Later pull requests: clone ~/.cache/leanox-check/arena-pr, remote `alexy`
is the fork; only `version` and `rev` change.

Not possible until Capitola is back: tests on Apple silicon, the Mac arm64
package. The packages of 0.3.5 for it are built.

What is left in the kernel is spread out (FASTER, the last three sections).
Raw pointers, vectors and a front test were tried or bounded: not worth it.
Next candidates: one entry for a term's value and type, so that checking an
argument looks once and not twice; less left for the collector while reading.

0.3.5 is released (29 December 19:14): tag v0.3.5 at e93457d, three packages,
CI run 52666683550. main is at 9fe6e94, the last commit checked in full. CI may be
started without asking when it is needed (Alexy, 29 December); it stays manual.

False proofs others found, all refused by 9d00de8 and 71056b7: PluPlu's
false_get_zero, a polymorphic Bool.true (lean4 #16780), an index called a
parameter (#16730, test/block_claims.py), an unsafe Eq under Quot (#16646).
The last two were tried on exports only, not on .olean files.

All builds and tests run in leanox-arena on Morrobay: 4 processes, nice
10, a memory limit each, the whole process group killed at a timeout, and
nothing while ~/.bench-turn exists there. On the Mac only editing.

Every release up to 0.3.4 has the gap for huge files; main does not.

## 2026-12-28 · Reading was slow on Linux

The timed turn on Morrobay (Mathlib export, 8 workers, 7 rounds, medians):

| | wall | load | kernel | user | system | memory |
| --- | --: | --: | --: | --: | --: | --: |
| 9d00de8 | 36.4 s | 11.0 | 25.1 | 234 | 5.5 | 5.1 GB |
| ff5fd47 | 46.3 s | 25.9 | 20.2 | 219 | 61.1 | 6.5 GB |
| ff5fd47, `o=400` | 45.4 s | 25.5 | 19.7 | 213 | 61.7 | 7.5 GB |

The table of Copies was read before it was written. Linux maps a shared
page of zeros on a first read, and the first write must replace it and
interrupt the other processors. 424fe85 claims first. CSLib on 4
processors: system 11.2 to 2.6 s, load 10.5 to 7.7, wall 24.7 to 21.8,
where 9d00de8 takes 23.1. Mathlib there: system 6.9 s; no fair wall time
yet. Huge pages were suspected first; turning them off changed nothing.
The second timed turn, 424fe85 against 9d00de8, 8 rounds, medians: wall
40.9 s against 40.6, load 18.2 against 13.3, kernel 22.4 against 27.1,
memory 6.5 GB against 5.1. Ratio by round 1.009. On the Mac, 4 workers,
one run each: 714 G instructions against 990, 36.7 s against 42.8. So the
next thing to win is the 5 s that finding the copies adds to reading.
macOS did not show it, so new shared tables must be timed on Linux too.

## 2026-12-28 · Three repairs

A warning from Orleans led to all of them.

- Lines past 2^30 were clipped on one side of a comparison, so two
  theorems could prove each other. Shown with the limit at 255. A real
  file would need about 40 GB. In every version since 3e49252. e9e331e.
- The frames kernel (ea3fd45 to ab879a6, never on the Arena) read a loose
  variable of a declaration not yet checked from outside the stack: SIGBUS
  in about 3% of runs of loose-bvar-value with 4 workers. 9d00de8 is not
  affected. All such terms now go through Nbe.eval_root. After it: 0
  crashes in 6,000 runs with 4 workers, and in 6,000 more of two bad files
  with 2, 4 and 8. test/malformed.py shows it with one worker.
- A block could claim 2^32 fields (8.6 GB) or 2^40 parameters (no end).
  Store.bounded limits these numbers to 2^20. 903 altered files: no
  verdict but refusal, and the crash above was found by them.

Types that take the names outParam, semiOutParam, optParam and autoParam
were refused all along (test/marker_names.py).

- An operand of native arithmetic that came out as the constant Nat.zero
  was not taken as 0, so Nat.zero * (2^64 - 1) = 0 was counted out one by
  one: no end, and memory without limit. No wrong verdict. All operands are
  now read by Nbe.numeral. Found by PluPlu's numerals.py; ours is
  test/numerals.py. The main kernels of 9d00de8 and 71056b7 have it.

An early form of the 903-file test left checkers running after a timeout,
and probably caused the Mac's restart at 02:31.

## 2026-12-28 · Frames on the stack, first copies

ea3fd45, then the near path of closures split from the far one. The three
perf tests that 20e0751 made dearer are fixed in 6055bd6. All 54 perf
files together, one worker, before the split: 293.8 to 269.1 G. Dearer:
app-lam 0.2 to 8.1 G, let-ladder 0.2 to 1.9, discarded-argument-chain
29.7 to 31.1. Not fixed. In app-lam thousands of nested binders each
read nearly all variables outside them, and every closure copies them.

Against 9d00de8, 8 workers, one or two runs on a Mac with load above 100:

- Mathlib 4.38 export: 1,021 to 745-751 G, 0 errors.
- Installed Mathlib 4.38: 1,053-1,070 to 896-910 G, and no faster: in the
  one close pair the kernel took 28.5 and 28.7 s, processor time 146 s
  both. The larger tables probably miss the cache more; not measured.
- Installed Lean 4.38: 128-136 to 128-142 G, no clear change in time;
  memory 2.0 to 2.6 GB. First copies are not searched for .olean yet.

The split on x86 (callgrind, first 1.5 M lines of Init): 6.95 to 6.80 G.

Checked with the split in: 614 histories at 1 and 8 workers, the Arena's
514 files with the expected verdicts, installed Lean 224,592 and 237,565
and Mathlib 833,255 and 845,099, the export's 838,926, all 0 errors, and
seed 7 of the 15 fuzz families, 0 differ. An earlier run of the Arena set
found beta-ladder refused, which the closed body type fixes.

## 2026-12-27 · Read digits and plain JSON by the word

9d00de8. Measurements and dropped trials: FASTER, last section. Checks on
that commit, all rc=0: dune runtest and @oracle with the AOT tools; the 614
histories at 1 and 8 workers; the Arena's 514 files on macOS and on x86
Linux, 502 of 502; seed 7 of every fuzz family, 1,000 cases, 0 differ;
installed Lean 224,592 and 237,565 and Mathlib 833,255 and 845,099, 0
errors. The number and JSON readers are compared with what they replace in
test/reader_test.ml. gitlab.inria.fr answered 404 for Menhir, so
tools/arena-build.sh and CI let opam use opam.ocaml.org/cache; the Arena's
CI has run the former from start to finish.

## 2026-12-27 · Compare captured syntax, and end a cyclic beta reduction

Seed 1 on slean's shapes found six valid theorems that LeanOx refused at
--fuel 500 (stock-shapes.log): one side of a large recursion captures the
step function, the other has it written out. `alike` and `copied_args` now
compare the substituted syntax without evaluating binder bodies. A local is
its type and its rank among the live locals of that type, which removes a
quadratic scan (bs-base.log, bs-depth.log). `deep_body` recognizes a beta
call that is still open, so the anonymous Quot case ends in a refusal and
not in an exhausted stack (neg-beta.log).

Release build ke, SHA-256 86b1c24b1091…, all rc=0: dune runtest, @oracle,
the 614 histories at 1 and 8 workers with first failures, the Arena's 502
of 502 with no resource error, and all seed 1 families with 2,000 cases, 0
differ (ke-*.log in `/tmp/leanox-next.uLJUn4/`). Cost against q2 on Init:
instructions 1.002 at one worker, 1.017 at eight; times too noisy to use.

## 2026-12-27 · Preserve syntax in kernel query results

Baseline `make slean-kernel` failed on fast_kernel_queries (queries.log).
Old ir0 also fails the new Queries.lean test (qcontrol.log). The query
checker now keeps typed let locals, abstracts them from the inside out,
and drops dead lets after Lean's limited beta reduction. A symbolic sum
exposes its actual recursor. A neutral local needs no declaration until
the kernel asks for its type. Proof checking still has no IR evaluator.

The first version passed the slean fixtures but failed the no-op
traversal in ir_expr_test. Stopped that oracle, split constructing a
let from preserving an unchanged one and rebuilt. Release q2 passed
dune runtest (tests-q2.log), the new regression (qtest2.log) and all
20 slean kernel fixtures at 302d8b49c0 (qfixtures2.log).

## 2026-12-27 · Exercise all three kernel modes of numbers

At slean 302d8b49c0 the generator without flags gives zero twice and
records nothing (test-NONE.log). With one kernel flag at a time and
seed 1, CASES=2000, stock recorded 3,596 product, 4,400 division and
6,400 gcd verdicts. All 14,396 match LeanOx at 1 and 8 workers.
Zero skips. Reproduce with `make kernel-fuzz FAMILY=numbers CASES=2000`.
The driver now indexes refusals by name prefix, isolates each mode and
accepts the Makefile's option order on Python 3.9.6 as well. The
numeric tests ran with that Python and the same slean generator tree
as 5c16663855. The reference runner's Meta and compiled arithmetic
digests are separate from this kernel comparison.

**2026-12-27 resume · Reader verified.** The reader checkpoint is
the current candidate. Corrected baseline c16463f. No live jobs or
uncommitted experiments. Logs and binaries in `/tmp/leanox-astra.0fAz9v/`.
Next run the remaining seed 1 families with
`python3 -B tools/kernel_fuzz.py --seed 1 --cases 2000 _build/default/bin/main.exe equations inductive long proofs shapes variables`.
The unrecorded numbers family and fast_kernel_queries normal form
difference remain open. Repeat seven paired Mathlib runs on isolated
Linux cores before submission. No release or Arena update.

## 2026-12-27 · Disjoint reader ranges and fixed-arity placement

The first fuzz run stopped for memory pressure (fuzz.log). The serial
retry with slean 5c16663855, seed 1, cases 2000, matched 12,000
arithmetic and 2,583 rare verdicts at both worker counts (fuzz2.log).
Rare skipped 114 unloadable, 209 refused and 18 over the generator
limit. No skipped arithmetic cases.

On the release build (OxCaml 5.4.0+ox) both dune runtest and @oracle
passed (tests2.log, oracle2.log). Repeated runtest with expanded
overlap cases (overlap2.log, tests3.log). The initial oracle failure
in final-oracle.log is fixed. The workspace executable SHA-256
`c610cbc1bf67612b1d1648a74213c641ccc37b96edfc1a121c1cb1d48b4fa8ac`
matches 614 histories including first failures at 1 and 8 workers
(tree-hist.log) and all 502 scored verdicts (268 accept, 234 reject)
plus 12 either (tree-arena.log). The anonymous Quot case still reports
stack exhaustion on bad after two negative occurrence errors.
Reproduce with the two replay commands in ASTRA-REVIEW1.md.

[Measurements](bench/astra1/reader.txt) from bench2.sh and repeat8.log.
The comparison builds used the same release compiler in a separate
tree. Source under lib/ matches the workspace for fast2. Fixed2 has
the conversion and recursion fixes without the reader. The reader
prevents overlapping writes and reduces work. Median paired Mathlib
instructions 0.931, elapsed 0.984. Recheck on quiet Linux before
submission. See FASTER.md for the discarded application trial
(spine-init.log and spine-one.log) and the noisy Init repeat.

## 2026-12-27 · Keep unsafe recursive calls finite

The PartialBlock oracle imports DiscrTree.Basic. Its generated
mergeTries._unsafe_rec exhausted the budget on d5f3ab4. Reproduce
with `sh /tmp/leanox-astra.0fAz9v/quickmerge BINARY` on Lean 4.37.
The original baseline passes with 5,000 steps. A late comparison
in the delta loop still failed. An early probe confined to partial
and unsafe heads passes at that budget on fixed2. No change to the
rules for exported safe declarations.

## 2026-12-27 · Preserve legacy proof projections and conversion order

The original build accepted the new Acc negative control. The first
repair (conv) matches all 614 book histories including failure names
and all 502 scored Arena cases (conv-hist.log, conv-arena.log).
The anonymous Quot test still reports stack exhaustion after rejection.
Legacy Lean export 184,136 declarations, zero errors. The repository's
recursor_test caught a fuel regression when comparing two copies of a
million-step iteration. The staged version recognizes copied lambda
arguments structurally. That test and the new reader boundary test pass
on check2. The first reader test had no declaration (tests.log), fixed
by adding an axiom. Reproduce the conversion controls from test/ with
`sh conversion37.sh ../_build/default/bin/main.exe`. The five cases share
one prefix and come from the review's stock-checked 4.37 inputs.

**2026-12-27 resume · Arena review.** No review jobs running. Baseline
`ca2f12c` (checker as released in 0.3.4), published Arena `5a43965` (0.3.3).
Mathlib 4.38.0-rc1 export, 838,926 declarations, zero errors. No kernel
or reader edits. See [ASTRA-REVIEW1](ASTRA-REVIEW1.md) and its replay
and diagnostic patch in `bench/astra1/`. First reproduce with
`python3 -B bench/astra1/replay.py _build/default/bin/main.exe` after a
release build. Exit 1 today. Minimize `b37-acc-chain-prefix` and
`b37-proofType-cold` against stock 4.37 before touching the hot path.
Also open from 0.3.4 are the unrecorded `numbers` fuzz family and the
`fast_kernel_queries` normal form discrepancy. Keep Arena submission on hold.

## 2026-12-27 · Review 1 and the comparison with the books

Local 0.3.4 got 502/502 on snapshot 2c1a9450, plus 12 either.
The anonymous Quot lift case also reports stack exhaustion after two
independent rejections. The new harness completed all 614 histories at
both 1 and 8 workers. Only 4.37 differed, 15 extra accepts and 23
different first failures at each width. The diagnostic variations
left disagreements. No change tried in the scratch tree is a fix.
Next speed experiments after conformance are application lookup, then
decoding into disjoint store slices. No paired speed comparison yet.

Temporary evidence in `/tmp/leanox-astra.0fAz9v/` includes stats.log,
phases.log, census-depth.log, check-histories.log, check-arena.log,
toggles.log, deltas.log, results.json, retained/ (the generated cases)
and probe/ (diagnostic build only). The repeat with saved inputs
reproduced all differences. The last census found structurally matching
contents on all sampled hits with different ids, including nested
closure environments. No additional cache is enabled. The older
handoff below reports an earlier snapshot of the same day.

**2026-12-27 resume point (0.3.4 released; user approved).** Built from
e25c587: Mac in a clean clone, ARM Linux in the container
leanox-linux-dev (mine, stopped), x86 Linux by CI run 52183349893. It corrects
the wrongly refused inductive type below. Finished by an unattended
script. The guide's 0.3.4 edition is published (FIRSTPAIR.md). The arena
entry stays at 0.3.3: the user said it will wait.

## Handoff for review, 2026-12-27

Written for a reader who has not followed the work. Everything below this
section is the older log, newest first.

**What LeanOx is.** An independent checker for Lean, written in OxCaml: it
reads Lean's compiled `.olean` files, or text exports (NDJSON), and checks
every declaration with its own kernel on many threads. The kernel is the
product (decided 2026-12-20). The repository also runs Lean's own front end
on a LeanOx runtime; that works, at 3.1 to 3.7 times stock Lean's time when
last measured, and is no longer a target for speed.

**State.** 0.3.4 is released. The working branch
`checkpoint/simp-index` and `main` were level at 0.3.4, which fixes the wrongly refused
inductive type (below). The guide
(https://firstpair.org/read/leanox/) and the arena post
(https://querygraph.ai/leanox-in-the-lean-kernel-arena/) are published.
Nothing is running and nothing is uncommitted.

**The decision to review: where the next speed work goes.** These are the
Lean Kernel Arena's results for its Mathlib export, 838,926 declarations,
board of 2026-12-27 08:48 UTC, one run each:

| Checker | Threads | Wall | CPU | Instructions | Peak memory |
| --- | ---: | ---: | ---: | ---: | ---: |
| pluplu (C++) | 8 | 7.5 s | 52 s | 272 G | 4.4 GB |
| AITP (Rust) | 8 | 8.5 s | 50 s | 238 G | 0.9 GB |
| slean (Rust) | 8 | 10.8 s | 81 s | 326 G | 3.8 GB |
| BLean (Blood) | 8 | 11.1 s | 70 s | 468 G | 5.3 GB |
| diesis (C#) | 8 | 13.5 s | 60 s | 86 G | 10.3 GB |
| **LeanOx** | 8 | **21.6 s** | **132 s** | **1,051 G** | 5.1 GB |
| lojok (Mojo) | 1 | 45.5 s | 45 s | 54 G | 11.1 GB |

LeanOx has 502 of 502 scored verdicts right, as do 13 of the 36 checkers.
It is 11th of 31 by time and 22nd by instructions. Its own log splits the
run into 8.1 s of reading and 13.1 s of checking.

What follows from that:

- **Reading alone is not enough.** Earlier entries recommended the export
  reader as the next step. Checking alone takes 13.1 s, longer than the
  whole run of pluplu, AITP, slean or BLean. The reader's floor with
  today's design was put at about 3.5 s on the Mac (FASTER, 2026-12-21), so
  perfecting it might save 4 to 5 s of the arena's 21.6.
- **The gap is work done, not threads.** LeanOx uses about six of its eight
  threads on average, but 1.6 to 2.6 times the CPU time of the other
  eight-thread checkers in the table. Better scheduling cannot close that.
- **Our comparison of kernels is out of date.** FASTER (2026-12-20/21)
  concluded that slean's kernel and ours do the same evaluations at about
  the same cost. slean's kernel has changed since, and lojok checks
  Mathlib with a twentieth of our instructions. Nobody here has yet read
  how lojok, diesis, pluplu or AITP do it.
- **Installed `.olean` files are a different contest.** There LeanOx was
  1.3 to 1.5 times faster than slean when last compared (2026-12-21), mostly
  through faster loading. That has not been repeated against slean's
  current kernel or against any of the newer checkers.

**Recommendation.** First a study, before any code: read the kernels of
lojok, diesis, AITP and pluplu, then count the same operations in each and
in LeanOx on one export. The aim is to name the work they avoid and bound
what each idea would save. Start on the kernel if that finds something
worth 20% or more; otherwise take the reader's 4 to 5 s. This replaces the
earlier recommendation to do the reader first.

**Questions for the review**

1. Is the milestone still installed `.olean` files, or now the arena's
   board, where people compare checkers?
2. The arena's own ranking counts instructions; its board can also be
   sorted by time. Which do we aim for? Some layouts that lower one raise
   the other.
3. Is a second, simpler kernel that tries each proof first acceptable, with
   today's kernel deciding what it leaves? Orleans gained most of its speed
   that way. It adds code that must be sound, and AGENTS.md asks for one
   implementation of each idea.
4. How much memory may speed cost? lojok and diesis use 10 to 11 GB.
5. Should OxCaml's modes guard the parallel code? Today `Domain.spawn` is
   used with its warning silenced, and that shared data stays frozen rests
   on review and tests.

**Known problems**

- 0.3.3 wrongly refuses one kind of valid inductive type (`Fuzz.516.T`):
  LeanOx dropped an annotation that Lean 4.37's rule for large elimination
  sees. Fixed on the working branch: ARCHITECTURE, "Annotations count
  once"; tests `test/data/Annotated.lean` and the two
  `*annotated-result.ndjson`. The next release's notes should drop it from
  the known differences. The store cache's format is now 7, so the first
  run after an update writes the cache again. Evidence: suites rc=0; Lean
  224,592, Mathlib 833,255 (4.37) and 845,099 (4.38), 0 errors; random
  comparison with stock Lean, `inductive` at seeds 500000 (which found it)
  and 900000, 2,000 cases, and seven more families at 900000, 1,000 cases:
  0 differ. Same instructions and time as 0.3.3 (Lean export, 12 pairs).
- `make kernel-fuzz` stops at slean's new family `numbers` (added
  2026-12-27): nothing in it reaches our recorder, so it tests nothing
  here yet. Name the other families, or teach `tools/fuzz` about it.
- `make slean-kernel` differs on 1 of 20 fixtures
  (`fast_kernel_queries`): equal terms come back in another form. No
  verdict changes.
- The older kernel (`LEANOX_KERNEL=subst`) runs out of steps on some valid
  proofs.
- An oracle test comparing resource counters failed once on macOS and then
  passed four times.
- The checker has no proof of its own correctness.

**Evidence for 0.3.3.** Tests and oracles passed in CI (run 51728635880).
The Mac package checked Lean and Mathlib for 4.37.0 and 4.38.0-rc1, up to
845,099 declarations, with 0 errors. Random comparison with stock Lean:
2026-12-27, on the working branch (above).

**Where to look**

| Question | File |
| --- | --- |
| How a declaration is checked | `lib/nbe.ml` (2,389 lines, the evaluation kernel) |
| What is checked, and the verdicts | `lib/kernel.ml`, `lib/inductive.ml`, `lib/primitive.ml` |
| How terms are laid out | `lib/store.ml`, `lib/store_node.ml`, `lib/ints.ml` |
| How exports are read | `lib/record.ml`, `lib/record_stream.ml`, `lib/export_store.ml` |
| How work is divided | `lib/parallel.ml`, `lib/kernel_schedule.ml` |
| Design, measurements, goal | `ARCHITECTURE.md`, `FASTER.md`, `GOAL.md` |

**Checks to run**

```sh
make test && make oracle                  # the suites; oracle needs Lean
make kernel-fuzz SEED=1 CASES=2000        # random declarations against stock Lean
make bench-references MODULE=Lean JOBS=8  # against slean and gruszka
LEANOX_STATS=1 leanox check -j 8 Mathlib.ndjson  # phases and operation counts
```

**Needs the user's word:** a push to `main`, a release, a cloud CI run (it
is started by hand only), publishing, and time on the Morrobay machine. The
idle container `leanox-arena` there stays for now, as the user asked.

---

**2026-12-25 resume point (in the Lean Kernel Arena).** PR #586 is merged:
502 of 502 scored tests right, one of 8 perfect checkers of 32. Mathlib
21.6 s (load 8.1, kernel 13.1; 5.1 GB; 1,051 G instructions). The table is in
PREVIEW.md, guide/9-fooling-it.md and blog/leanox-0.3.3.md, which replaces
the 0.2.0 post (never published). Next, if the user agrees: the reading of
exports, then the kernel's instructions.

**2026-12-24 resume point (0.3.3 released; user approved).** Built from
86b7fa4, whose code is that of the arena entry (5a43965): Mac in a clean
clone, ARM Linux in the container leanox-linux-dev (mine, stopped), x86
Linux by CI run 51728635880. The Mac package checked Lean and Mathlib of
4.37.0 and 4.38.0-rc1, 0 errors. The guide's 0.3.3 edition is
published (FIRSTPAIR.md). The Rat session, which owns
https://rattle.fast/leanox, has the page's changes: check them there. Next: the arena's answer (PR #586).

**2026-12-24 resume point (towards the Lean Kernel Arena; user approved the
preparation, not the submission).** After 0.3.2, on the working branch:
stack overflow in the kernel refuses a declaration (OxCaml raises it
asynchronously, so no handler saw it and the process died); a definition
may have the empty name; malformed exports exit 1, unknown formats 2; an
attempt at equal arguments may take a sixteenth of the declaration's steps
so far (Nbe.probe_args; arena perf/unit-like-eta-fail, 20,000 nested
additions, ran out of steps). The arena's 492 small tests of today: all
right, with exact exit codes. Full suites rc=0.
Mathlib 4.38 as an export (~/src/lean/exports/Mathlib-4.38.ndjson, 6.7 GB):
838,926 declarations, 0 errors, 1,156 G instructions on the Mac at eight
workers, 1,121 G at one. The arena (29 entries): slean 326 G, aitp 238 G,
bee-lean 74 G, official 7,245 G; three have every verdict right.
tools/arena-build.sh builds from source with its own opam root. The user
asked for the x86 run on Morrobay: container leanox-arena there (mine, low
priority; the others there are not). It builds there in 26 minutes; the arena's flake.nix needs
autoconf, rsync and which, and a bare container GNU time as well. Right on
x86: init, std, con-leche, cslib (13.7 s). cedar (Lean 4.36) and
reachability (4.34) were refused because only the Init of 4.37 and 4.38 was
pinned; lib/primitives-4.34 and -4.36.ndjson add the older ones, and both
pass on the Mac. Suites rc=0, Mathlib 4.38 845,099 with 0 errors.
Built from 5a43965 on x86 with the arena's own tool: every scored test right
(501, Mathlib and navier-stokes-euler included), 12 where either answer
counts. Median of three quiet rounds, 8 workers, 16-core VM: mathlib 39.4 s
(4.9 GiB), cslib 14.8, navier-stokes-euler 9.5, cedar 5.0, con-leche 4.1, std
3.6, reachability 2.6, init 2.1. The VM cannot count instructions, and its
clock can step back: time with a monotonic one. Morrobay is given back; the
idle container leanox-arena is kept there for one more check, and is mine to
remove. The entry is submitted, with the user's word:
https://github.com/leanprover/lean-kernel-arena/pull/586 (rev 5a43965 on
`main`; branch add-leanox of the fork alexy/lean-kernel-arena). Next: its
checks and what the maintainers say. The page https://rattle.fast/leanox is
live; the Rat session owns that site and wants to hear of each new release.
The LeanOx Guide (guide/, FIRSTPAIR.md) is
published: https://firstpair.org/read/leanox/. Rerun guide/check.py and
publish again with each release.

**2026-12-24 resume point (0.3.2 released).** Built from c744120: Mac in a
clean clone, ARM Linux in the container leanox-linux-dev (mine, stopped),
x86 Linux by CI run 51697334535 (all jobs passed). The Mac package checked
Lean and Mathlib of 4.37.0 (224,592; 833,255) and 4.38.0-rc1 (237,565;
845,099), 0 errors. The Linux source archive is the published one (same
tar, other gzip).
Mathlib v4.38.0-rc1 is in ~/src/lean/mathlib-4.38 (8 GB). Next, towards the
Lean Kernel Arena: export that Mathlib with 4.38's leanexport and count
instructions; exit 1 for malformed input; a build recipe tested on clean
Linux (no entry there uses opam); show the user the entry before
submitting it.

**2026-12-24 resume point (Lean 4.38; user approved).** Exports in
format 3.2 are checked by Lean 4.38's rules (lib/edition.ml), 4.37 files
by 4.37's. All 483 small arena tests get the right verdict, by the
default reader and by LEANOX_DIRECT=0, and the refusals name the fault
each test is about; LEANOX_KERNEL=subst gets three valid ones wrong (out
of steps: nat-lit-open-op, discarded-argument-chain,
unit-like-eta-nested). Lean export 184,136 and Mathlib 833,255 with 0
errors by the new binary, instructions on the Lean export unchanged
(117 G).
Found on the way, in 0.3.1 too: a nested occurrence whose type mentions
the block (`Fam T : T -> Type`) was accepted; Lean refuses it. Also a
refused container could send the check of its user into an endless
expansion; the kernel's numerals had a tighter limit than Lean's
128 MB; the evaluator had no eta for a constructor short of arguments.
All fixed for both versions.
4.38's .olean files are read too (Compact.releases; bignums are byte
arrays there, OLEAN_VERSION 5): Lean 4.38.0-rc1 237,565 and its Std
export by leanexport 117,797 declarations, 0 errors.
The random comparison (make kernel-fuzz) with slean's new `rare` family
showed 38 valid proofs refused for want of steps, by 0.3.1 too: the
evaluator ignored `eagerReduce`. Fixed (Nbe.computes, is_eager;
test/data/eager-reduce.ndjson; cache format 6); Mathlib 833,255, 0 errors,
same time. Then 2,000 cases at seed 1: 0 differ. At seed 500000 (rare,
inductive, equations): one differs, in 0.3.1 too. Fuzz.516.T of the
inductive family has a constructor index under mdata, so Lean does not
see the field there and makes a recursor into Prop only; LeanOx drops
mdata when reading and wants the large one. A wrong refusal, not yet
documented as a known difference. The full suites pass (rc=0).
On 4.37's Lean closure at one worker the time and the evaluations are
those of the 0.3.1-era binary (43.3-43.7 s, 31,455,773 misses).
Not done: (a) Mathlib for 4.38: the arena uses mathlib4 tag v4.38.0-rc1
(59eeb892afd0); the disk has 53 GB free, so ask before fetching it;
(b) its instruction count against the arena's ranking; (c) an older Init
in a 3.2 export that has ByteArray.size is refused, as the 4.37 pins lack
it; (d) front end and .olean writer stay 4.37.
Arena tests: curl https://arena.lean-lang.org/lean-arena-tests.tar.gz.
Entering the arena needs the user's word.

**2026-12-24 resume point (0.3.1 released).** Built from 78b9fbc: Mac in a
clean clone, ARM Linux in the container leanox-linux-dev (mine, stopped),
x86 Linux by CI run 51642307266 (all jobs passed). Each package checked
Lean (224,592), the Mac one Mathlib too (833,255), 0 errors. The source
archive has the same tar on each system, but gzip differs by zlib: the
Linux file is the published one. Make preview.py's output independent
of zlib before the next release, or keep doing that.
Lean Kernel Arena (user asked whether to enter; advice: after 4.38): of
its 483 small tests 224 come out wrong. 212 valid ones need export
format 3.2.0 ("missing isReflexive"), 9 of good/renovation need 4.38's
level comparison, and 3 are accepted but must be refused:
bad-prelude/nat-as-axiom-lit, other/name-invalid-byte,
other/name-utf8-surrogate. Most right refusals were only failures to
read. Its rank goes by verdicts, then Mathlib instructions over all
threads. Next, the user's call: those three, then Lean 4.38.

**2026-12-24 resume point (Linux: suites and package pass on arm64 and x86).**
The first CI run (51526008147) passed runtest and failed oracle and the
packaging. Found and fixed:
- OxCaml 5.4.0-ox9 on x86 loses the expected value of an inlined
  compare-and-set that fails (oxcaml#8009, fixed on its main, in no
  release). runtime/arrays.ml reused it, so programs from `leanox
  compile` on x86 could get wrong arrays. Now a call, not inlined. The
  other uses were read: none, the checker's included, needs the value
  after a failure. Confirmed on x86 by the second CI run. The 0.2.0 Intel package and
  0.3.0 built from source on x86 have the bug in `leanox compile`.
  Until a fixed compiler: never reuse the expected value of an inlined
  compare-and-set after it fails.
- Lean's one NaN (macOS too), writes after a read as glibc places them,
  ETXTBSY when a dropped handle is still open, the error for an
  interface of the other family, OpenSSL's version, libgcc_s allowed.
- The timer probe doubles its window up to seven times, not three.
Suites rc=0 on the Mac and in a local arm64 Ubuntu 22.04 container
(image and container leanox-linux-dev in Docker Desktop, mine, stopped;
/home/lx/run.sh runs everything). The Linux package checks Lean, 0
errors. Once there stock Lean itself died of SIGSEGV running the probe;
not seen again in 17 runs. CI is manual and can start only from main.
With the user's approval main is now 137edb1, and CI run 51634394714 was
started there by hand: all four jobs passed (36 min), so the x86 fix is
confirmed and the x86 Linux package builds (artifact leanox-linux-x86_64,
kept until 2027-03-24). Ask before another run. Next, the user's call:
release 0.3.1. Nothing is running.

**2026-12-23 resume point (CI, manual only).** .github/workflows/ci.yml
runs the suites on Ubuntu 22.04 and packages a Linux x86_64 binary
(tools/preview.py now does both systems; the macOS package was rebuilt
and passes). The user does not want a cloud build on every push, so it
runs only by hand. GitHub shows a manual workflow only once it is on
main, which it is not. The first run, 51526008147 on 44394fe, was
started by the push before that change; its result is not yet known.
Nothing is running locally but a watcher of that run.

**2026-12-23 resume point (the cache survives an edit).** After 0.3.0
the user said "continue building". lib/store_update.ml keeps the cached
modules whose files and imports did not change; Olean_store.extend
decodes the rest on top. Trusted check of a project on Mathlib after an
edit: 5.3 s to 1.23 s, with no rewrite. Verified: suites rc=0;
test/store_update.sh (new) compares verdicts with uncached runs over a
series of edits; cache_compare on Init the same; Mathlib uncached and
with 22 modules decoded again, 833,255 declarations, 0 errors. On
checkpoint/simp-index only: main and v0.3.0 do not have it. Known
failure unchanged: `make slean-kernel` on fast_kernel_queries. Possible
next, none requested: one and two arguments inline in the value record;
a separate checker package and a split of nbe.ml; CI and a Linux binary.
Nothing is running.

**2026-12-23 resume point (0.3.0 released).** The user approved the
release: version, notes, arm64 package, push to main, tag v0.3.0 and the
GitHub release. The package was built by `make preview JOBS=8` in a
clean clone of c944d45; the packaged binary checked Lean (224,592) and
Mathlib (833,255) with 0 errors. No Intel binary: it needs a build on
Morrobay, which the user has not asked for. Next: a cache of the
dependencies alone, so that an edit to a project does not cost a full
decode and a 3.6 GB rewrite. Known failures are those of the entries
below. Nothing is running.

**2026-12-23 resume point (proposals 1-3 done; 0.3.0 not released).**
`check --trust-dependencies` checks the library of the module named and
lists the others as TRUSTED, NOT CHECKED (lib/trust.ml). Two modules
over Mathlib: 0.93 s with a valid cache, 5.3 s without, full 15.1 s.
Full checks are as fast as before. Suites rc=0; Lean and Mathlib,
installed and exported, 0 errors. Known failures are those of the entry
below. Everything is on checkpoint/simp-index; main and v0.2.0 are at
c410ecc. Waiting for the user: release 0.3.0, and push to main, or not.
Possible next: a cache of the dependencies alone, so that an edit to a
project does not cost a full decode and a 3.6 GB rewrite. Nothing is
running.

**2026-12-23 resume point (proposal 2 done: the cache after the
verdict).** A check that finds no cache decodes directly, gives its
verdict and leaves `leanox cache --background` to write it; `leanox
cache FILE` writes it and waits. First check of Mathlib 27.4 s to
20.7 s, peak 4.26 GB to 3.37 GB (minimum of three, loaded machine).
Suites pass, but one oracle failed once and then passed four times:
ir_eval's resourceQueries compares getrusage counters, which on macOS
can step back when domains exit (test/data/ir/Probe/System.lean).
Known failure, older than this work: `make slean-kernel` differs on
fast_kernel_queries, which slean extended on 2026-12-20. Kernel.whnf and
Kernel.check return equal terms in another form (lets substituted, a
recursor left folded); 9f551e3 gives the same difference. The other 19
fixtures match. A third seed of kernel-fuzz (700000) agrees too.
Next: proposal 3, `--trust-dependencies`, written and being tested.

**2026-12-23 resume point (proposal 1 done: exact kernel, random
tests).** The user said "do 1-3 in order": 1 the three correctness
problems and random tests, 2 the cache written after the verdict, 3 a
mode that checks only your own library. Ask before releasing 0.3.0 and
before any push to main. Done here: recursors must be Lean's own terms
(Store_recursor is gone), a proof is never evaluated as a major premise,
applications past 256 arguments are linked, `max`/`imax` simplify as
Lean's do (proved in proofs/Kernel.lean), nested families are found in
the written type, `make kernel-fuzz` runs slean's generators against
stock. Suites rc=0; Lean and Mathlib, installed and exported, 0 errors;
2,000 cases a family at seeds 5000 and 100000 agree with stock but for
the numeral budget (FASTER, last entry). Cost: 4% more instructions on
Mathlib. Next: proposal 2, then 3.

**2026-12-23 resume point (review).** The user asked for a review and
proposals; no code changed. Findings and numbers are the last entry of
FASTER.md. main and v0.2.0 are at c410ecc. Known failures to fix:
recursors accepted up to conversion, five refused theorems about
recursion on proofs, quadratic spines, the 9 s cache write on a cold
run, and two tools broken by slean's new layout. Nothing is running.

**2026-12-21 resume point (0.2.0).** The user asked to call the
release 0.2.0, to update the manual and to write a blog post delivered
as a textpack to iCloud Drive's blogs folder. Done here: VERSION 0.2.0,
README (cache, options, module by name) and PREVIEW as the manual,
release/0.2.0.md, blog/leanox-0.2.0.md. Packages built from clean
clones of bb4f77e: arm64 here, x86_64 on Morrobay (a short build the
user approved); the source archive is the arm64 clone's, the trees are
identical, and both packaged binaries checked Lean (224,592) and
Mathlib (833,255) with 0 errors. `make preview` in a working tree picks
up ignored generated files (tools/aot/gen): build releases from a clean
clone. v0.1.0-alpha.2 stays published. Textpacks are made with
~/src/omnighost/scripts/textpack.py.

**2026-12-21 resume point (0.1.0-alpha.2 published).** The user said
"publish". Tag v0.1.0-alpha.2 on checkpoint/simp-index (not merged to
main), a GitHub pre-release with the source archive, the arm64 macOS
binary, its .sha256 and SHA256SUMS; notes in release/0.1.0-alpha.2.md.
The packaged binary checked the Lean 4.37.0 closure (224,592
declarations) and Mathlib (833,255) with 0 errors. No Intel binary:
Morrobay's cores are Aurox's; `make preview JOBS=8` there would make
one to attach. Working tree clean. No run live.

**2026-12-21 late addendum.** The user said to remove the Linux
container: `leanox-linux` is gone from Morrobay's Colima (32 GB free in
the VM again), with my scripts in /tmp there. The other containers are
untouched. To measure on Linux again it has to be rebuilt (FASTER,
"Linux, for the first time", has the recipe's outline: debian 13,
opam switch 5.4.0+ox from the ox repository, elan 4.37.0, sources and
.olean files copied in with tar over docker exec).

**2026-12-21 resume point (work on the local Mac; Morrobay is
Aurox's again).** The user gave Morrobay's cores back to Aurox and said
to work here: no timing runs on Morrobay. Record_stream.block_size is
64 KB (was 16): on Linux the export read went 12.0 -> 7.9 s at 16
workers, on the arm64 Mac 4.9-5.5 -> 4.3-5.0 s at eight. All 318
exports agree under both readers, Lean and Mathlib exports 0 errors,
suites rc=0. On the export on Linux slean is ahead 1.8-2.2x (its read
is 1.5-1.8 s): the reader is the gap, and it is CPU in the workers
(parsing numbers, placing), not coordination: moving the file read off
the coordinator was tried and reverted (FASTER). Container `leanox-linux` is idle
on Morrobay with both builds and both inputs (~16 GB of the VM's
disk, 17 GB left there): ask before removing. Working tree clean. No
run live.

**2026-12-21 resume point (Linux measured; drop moved after decode).**
Linux in the Colima container works: Mathlib 0 errors, LeanOx
1.40-1.44x ahead of slean at 4-16 workers before the fix. Found there:
Compact.drop (madvise DONTNEED, Linux only) beside the decoding cost
3 s; now done once after decode in Olean_store: decode 5.7 -> 2.6 s
and the run 24.6 -> 21.7 s at 16 workers (slean 35.2), peak resident
3.7 -> 8.9 GB (file cache). Suites rc=0, Mathlib and Lean 0 errors
locally. Container `leanox-linux` is still up with both builds
(/work/leanox has this commit's lib/, /work/run.sh runs both
checkers); remove it with `docker rm -f leanox-linux` when done.
Colima default is now 16 CPUs / 48 GiB. The Linux kernel phase is
the VM's cost (slean slows by the same 1.35x). Open: whether to keep
the container; a checker release (the user's call). Working tree clean. No run live.

**2026-12-21 17:15 addendum.** The user had the Colima VM restarted
with 16 CPUs (approved by them; it stopped the other containers, which
were started again). The first start came up with ~3 GB in the guest
and thrashed; restarted as `colima start --cpu 16 --memory 48`, which
is healthy (49 GB seen). The setup's current log is /work/setup9.log
in `leanox-linux`; earlier attempts failed on a 502, the restart and
the out-of-memory VM. Do not run `pkill -f setup.sh` through `docker
exec sh -c`: it kills its own shell. The user is pausing Aurox for the
timing runs: wait for their word before timing.

**2026-12-21 resume point (Linux measurement being set up).** The
user has no Linux machine; Colima on Morrobay is allowed. Its default
VM (8 CPUs, 48 GB) runs other people's containers (antt-*, rattle-
build, vox-*): leave them and do not restart the VM. Mine: container
`leanox-linux` (debian:13.8), started 16:35. Inside: /work/setup.sh
(log /work/setup.log, markers INPUTS-DONE, SLEAN-DONE, SWITCH-DONE,
LEANOX-DONE) builds the 5.4.0+ox switch, Lean 4.37.0, LeanOx in
/work/leanox and slean in /work/slean; Mathlib's .olean files are in
/data/mathlib/.lake (copied in, not mounted: the VM does not see
~/.cache). Check: `ssh morrobay 'PATH=/usr/local/bin:$PATH docker exec
leanox-linux tail -5 /work/setup.log'`. Next: both checkers at 1-8
workers on Linux with LEANOX_STATS=1, into FASTER; then `docker rm -f
leanox-linux`. `make preview JOBS=8` passed locally at 2c4c68a.

**2026-12-21 resume point (evening comparison recorded).** Installed
Mathlib on Morrobay, three interleaved rounds, medians LeanOx / slean:
29.1 / 37.9 s at 8 workers, 18.2 / 25.0 at 16, 16.4 / 22.5 at 24, 15.0
/ 20.0 at 36 (BENCHMARKS and FASTER). Open stays OS-bound (mapping
before reading tried and reverted). Nothing bounded is left to try
alone; waiting on the user for a Linux host and a checker release.
Working tree clean. No run live.

**2026-12-21 resume point (no unmaps beside parallel work).** Two
loader changes, one cause: an unmap stops other domains' page faults.
Assemble: one run of modules a domain, segments released after.
Decode: proofless modules' files unmapped after, on one domain.
Installed Mathlib on Morrobay: 26.1 / 17.2 / 16.5 / 15.5 s at 8 / 16 /
24 / 36 workers (slean 35.8 / 26.0 / 23.4 / 24.1), load 6.1-6.3 s.
Mathlib and Lean 0 errors, suites rc=0. Left in the load: open (~1.5
s, system-bound, 27.7K maps), names 0.8 s serial on x86. Waiting on
the user: a Linux host, a checker release. Working tree clean. No run
live.

**2026-12-21 resume point (assemble fixed at many workers).**
Olean_store.assemble gives each domain one run of neighbouring modules
and releases the segments on one domain afterwards: 1.49 -> 0.32 s at
24 workers and 1.88 -> 0.63 s at 36 on Morrobay, 0.27 -> 0.17 s on the
arm64 Mac, +70 MB peak. Mathlib 0 errors at 1 and 8 load domains
locally and 8-36 on Morrobay; Lean 0 errors; suites rc=0. FASTER has
the path there (a C test showed one mapping is not the problem; small
interleaved pieces and parallel unmaps are). Still OS-bound: open
(~1.5 s, 27.7K maps) and decode's blocked time. The entry below lists
what is closed. Working tree clean. No run live.

**2026-12-21 resume point (agreed three-step plan finished).** (1)
Morrobay many-core table: LeanOx ahead of slean at 4-36 workers. (2)
`make install`, `lake env leanox check Mathlib`, README and BENCHMARKS.
(3) Untagged integers bounded on intern_join's hashing loop: under 1%
of the kernel, not worth building; nothing changed in the kernel. Also
closed: the .olean load past eight workers is page-fault bound (open,
assemble, and decode's 17 blocked worker-seconds); capping domains and
larger minor heaps gain nothing. Lazy universe levels closed on
reading (FASTER, last entry). Left, both waiting on the user: a Linux
measurement (no Linux host known) and a checker release. Scratch
micro-benchmark: /private/tmp/claude-501/s/465792776742/scratchpad/
untag/bench.ml. Working tree clean. No run live.

**2026-12-21 resume point (plan steps 1 and 2 done; load diagnosed).**
Step 2: `make install` and `lake env leanox check Mathlib`; README has
the usage and BENCHMARKS a "Checking Mathlib" section. The many-worker
.olean load is OS-bound: open and assemble spend 10x their own CPU in
the system on memory-map locks (FASTER, last entry; LEANOX_STATS now
prints CPU per phase). Capping their domains gains little and was
dropped. Next choices: (a) step 3, the untagged-integer prototype of
one hot kernel function; (b) decode's imbalance at 24 workers (3.0 s
for 40 CPU-s); (c) terms without a second copy, at most 1.3 s of 18.5
at 24 workers. The Morrobay tree (~/.cache/leanox-ZLz3dWw9/
scale-rDscl5uk/leanox) has this commit's lib/ and bin/ by rsync.
Working tree clean. No run live.

**2026-12-21 resume point (agreed plan, step 1 done).** The user
confirmed: the kernel is the product, judged on .olean files. Plan in
order: (1) clean many-core run: done, FASTER has the table (Morrobay,
installed Mathlib: LeanOx ahead of slean at 4-36 workers, 18.5 vs 23.4
s at 24; kernel faster than slean's there; load 7.8-10.8 s does not
scale: assemble grows with workers, decode turns back at 36); (2) the
checker as a drop-in for leanchecker: `leanox check MODULE` under
`lake env` now works (LEAN_PATH, LEAN_SYSROOT); still to do: README
with the numbers, an install target; (3) a prototype of one hot kernel
function over untagged integers. Also open: the .olean load at many
workers (assemble, decode). Working tree clean. No run live.

**2026-12-21 resume point (.olean load's serial floor).** Open and
decode are parallel work; serial are names, choose, order and parts of
assemble and decls, ~1.2 s cold on Mathlib and none with the store
cache warm. The name table is now sized up front (names 0.58 -> 0.39
s). Morrobay still saturated by another build at 12:33; a clean
many-core run waits for it. Open with the user: kernel as the product
or the front end again. Working tree clean. No run live.

**2026-12-21 resume point (stock Lean; Mathlib on Morrobay).** Stock
leanchecker --fresh Lean: 76.0 s on one thread; LeanOx 13.9 s at one
worker, ~2.3 s at eight. Installed Mathlib on Morrobay under load
13-110: LeanOx ahead of slean at 16-36 workers (42.5/75.6, 49.9/67.2,
39.6/49.7 s), tied at 8; phases unreadable at that load, repeat when
quiet (oleans in ~/src/lean/mathlib-oleans, builds in
~/.cache/leanox-ZLz3dWw9/scale-rDscl5uk). Open with the user: keep the
kernel as the product or reopen the front end, given that checking is
a small part of Lean's work. Next engineering step either way: the
loads' serial parts (FASTER, many cores). No run live.

**2026-12-21 resume point (many cores: the load is the limit).**
Morrobay (18 cores/36 threads, shared, approximate; FASTER has the
tables): the kernel scales (Lean export 12.7 -> 1.23 s at 24 workers,
slean 15.7 -> 1.16) and the load does not past 8 workers (export 1.5-1.7
s, .olean 1.65-2.1 s; Mathlib export read 7-8 s at 8-16 workers and
9-12 s at 36, consume ~4 s). Prepacked Mathlib locally: LeanOx warm
cache 12.0 s, slean's package pack 14.3-14.7 s. Staged on Morrobay:
~/.cache/leanox-ZLz3dWw9/scale-rDscl5uk (leanox, slean, both built with
rustup and the 5.4.0+ox switch), exports in ~/src/lean/exports. The
slean pack is in the session scratchpad (pack/mathlib-all.slean, 3.6
GB). Next: make the loads scale: the export coordinator's consume and
file reads off the serial path (slean's stages: fixers per chunk), and
.olean decode at 16+ workers. No run live.

**2026-12-21 resume point (kernel is the cost on both inputs).**
Installed Mathlib at eight workers: load 4.8 s cold, 0.65 s with the
store cache warm (total 12.0 s); kernel 11.4-11.8 s either way. The
closed-term cache indexed by (term, substitution) saved 2% of
instructions and no time: dropped. Kernel levers with a bound left:
lazy universe levels (at most ~9%). Open with the user: which input
the milestone is judged on; a many-core run. Working tree clean. No
run live.

**2026-12-21 resume point (export against rebuilt slean).** Mathlib
export at eight workers: slean 1f374073a 9.7-10.0 s (read 0.9, check
8.8-9.0), LeanOx 17.8-18.3 s (load 5.75, kernel 12.1-12.5); -j 10 the
same for both. Installed Mathlib: LeanOx 17.3 s, slean 26.0 s. Tried
and dropped: Record.number as a loop (parse-only 1.58 -> 1.54 s on the
Lean export). Reader pieces left are each under 0.5 s. Open: which
input the milestone is judged on; a many-core run. Working tree clean.
No run live.

**2026-12-21 resume point (installed Mathlib against slean 1.7+).**
make bench-references MODULE=Mathlib JOBS=8 ROUNDS=3 OLEAN_PATH=(the
mathlib cache's build/lib/lean and packages/*/.lake/build/lib/lean),
LeanOx 1183991, slean 1f374073a, load 14-27: LeanOx 17.30/17.49 s,
slean 25.95/26.22 s (min/median), footprint 3.2 vs 2.4 GB, 947B vs
787B instructions. GOAL has the standing summary. Next: coordinator's
names and declarations, then many cores. No run live.

**2026-12-21 resume point (seals off the coordinator).** A batch's
leftover seals run on one domain beside the next batch's decoding
(Record_stream.pipeline ~aside, Export_store.seal_rest). Mathlib export
at eight workers: consume 3.5 -> 2.0 s, read ~4.9 -> ~4.2 s, load ~6.5
-> ~5.75 s, total 18.1 s (kernel 12.3). Identical output under both
readers on all 318 repo exports; Mathlib and Lean 0 errors; suites
pass. Block and batch sizes 16-128 KB x 16-64 are within noise now.
Coordinator still busy ~2.9 of the 4.2 s (file reads 0.95, names 0.7,
JSON records and declarations 0.85, constants 0.45). Next: declaration
and name records off the JSON path or off the coordinator, then parse
cost. No run live.

**2026-12-21 resume point (reader bound).** The export read is ~29
CPU seconds against slean's ~7.6: the coordinator is busy 4.65 of the
5.0 s and decode is 24 CPU seconds (FASTER). Balancing the stages is
worth at most 1.4 s; CPU per record is the larger gap. Next, in order:
(1) cheaper parse (Record.digits/next are 75% of parse-only, 2.0 s on
eight domains; tools/bench_parse.exe JOBS FILE is the check), (2) move
file reads, leftover seals and constants off the coordinator, (3)
re-measure the .olean path against slean 1.7. Working tree clean. No
run live.

**2026-12-21 resume point (kernel counts are not the gap).** Counted
evaluations by term kind against slean's evals_by_kind (FASTER): the
extra calls are eval_at's memo-less bodies, and trading them for
environments (body_steps 0) matches slean's counts with no gain in
time. A beta-redex memo is bounded at ~5%. The kernel gap on Mathlib
(about 1.2x at eight workers, 1.4x at one) has no known single cause.
Next: bound a demand-driven export reader (load is 6.7 s of the 20 s,
slean reads in about 1 s by indexing lines and decoding in workers).
Working tree clean. No run live.

**2026-12-21 resume point (kernel, per-call parity).** Four knobs
tried and reverted with no gain (spine hash prefix, smaller sessions,
larger memos, unboxed worker arrays; FASTER). slean with nbe-stats
(SLEAN_LOG=nbe-stats, built into the session scratch directory) does
the same work on Mathlib. Per evaluation call both kernels cost the
same; LeanOx makes 1.37x the calls on Mathlib and not on Lean. Next
check: count LeanOx's evaluations by term kind and hit or miss, as
slean's evals_by_kind, and find the extra 364M calls. Per-declaration
times of both at one thread: leanox_j1.txt and slean_j1.txt in
/private/tmp/claude-501/s/256696845666. No run live.

**2026-12-21 resume point (kernel on Mathlib).** Kernels scale alike
(Lean export 1.04-1.08x slean at 1-8 threads); on Mathlib LeanOx is
1.40x at one thread (90.7 vs 64.8 s). Mathlib-specific cost: universe
substitution and constant interning (9% vs 2%) and eval_at. Larger
front/level caches and larger sessions did nothing useful; level
substitution is at most ~9% (bound in FASTER). No single structural
cause found yet for the rest; decision pending with the user.
No run live.

**2026-12-21 resume point (overlapped reader).** Record_stream.pipeline
fills the next batch while workers decode; leftover seals run in
consume, overlapped (horizon in Export_store). Mathlib export load
~6.8 s (read 5.1, fixups 0.4, latest lines beside finish 1.3), total
20.6-21.0 s vs slean 12.0. Coordinator consume (incl. seals) 3.6 s is the
read's critical path with decode at ~24 s CPU. Next: parser CPU, the
serial latest-line pass, fixups. Positioned pread source tried and
dropped (patch in scratchpad). No run live.

**2026-12-21 resume point (parallel one pass).** Workers write and
seal expressions in place (Export_store.place/one_pass); coordinator
validates the ~10% passed records via Reader.decode and checks the
workers' terms. Mathlib export load 12.0 -> ~9.1 s (machine load
20-140). LEANOX_STATS prints one-pass phases: consume 2.9 s and
deferred seal 1.3 s on the coordinator, latest lines 1.1 s after.
Next: move name building off the coordinator, overlap deferred
sealing, parallel latest lines. No run live.

**2026-12-21 resume point (one-pass reader).** Export files are read
straight into the store (Export_store.one_pass; graph reader kept as
the fallback for unwritable terms and for the syntax test;
LEANOX_DIRECT=0 forces it). Mathlib export: load 17.0 -> 12.0 s, total
31.5 -> 26.0 s, footprint 9.5 -> 5.4 GB; Lean export load 2.02 -> 1.52 s.
Identical output under both readers on all 318 exports in the repo
(incl. _ref/arena). Suites pass. Next: make the remaining sequential
resolution in Reader.decode parallel (parse alone is 2.0 s on 8
domains), then kernel ideas from slean (Apache 2.0: code may be
borrowed with attribution; user 2026-12-21). No run live.

**2026-12-20 resume point (Mathlib export).** ~/src/lean/exports/
Mathlib.ndjson (6.5 GB). On it: LeanOx 30.1 s / 8.9 GB, slean 12.0 s /
3.1 GB, gruszka 12.1 s / 2.8 GB. LeanOx reader 16.1 s vs slean 1.07 s;
kernel 13.7 vs 10.9 s. Next: reader writes store nodes directly (no
Graph, no of_graph), then the parallel parse. Push after each
checkpoint (user, 2026-12-20). No run live.

**2026-12-20 resume point (export reader).** 47a2e76: exports from
files go through the store path (kernel 1.24 s vs slean 1.15 s on the
Lean export). Reader is the gap: 2.03 s vs slean 0.17 s; design for a
one-pass parallel reader in FASTER ("The export reader"). Not started.
Exports at ~/src/lean/exports/ (Lean.ndjson); no Mathlib export yet.
No run live.

**2026-12-20 resume point (export comparison).** lean4export built
(~/src/lean/lean4export, toolchain set to v4.37.0 locally);
~/src/lean/exports/Lean.ndjson. On it: LeanOx 3.83 s, slean 1.30 s,
gruszka 1.30 s at 8 workers. LeanOx reader 2.07 s vs slean 0.17 s;
kernel 1.87 s vs slean 1.15 s. The .olean-mode leads were loading.
Next: kernel on export input, then the NDJSON reader. Mathlib export
not yet made. No run live.

**2026-12-20 resume point (gruszka pending).** The milestone also names
gruszka, which reads only NDJSON exports. lean4export is cloned at
~/src/lean/lean4export (cd26dd8, builds on 4.38 and keeps 4.35-4.37);
building it with leanprover/lean4:v4.37.0 (Mathlib's toolchain) was
blocked by the permission classifier pending the user. Then: export the
Lean closure and Mathlib, and `make bench-references MODULE=<export>.ndjson`.
Memory choice (shared-term store ~310 MB / Gc.compact ~0.4 GB for 0.7 s)
awaits the user. No run live.

**2026-12-20 resume point (interning bounded).** Sharing store terms
across modules gives no kernel speed (13.7 vs 13.2 s kernel on Mathlib);
it is a memory-only change, about 310 MB, needing a parallel shared
table at assembly. Open to the user: that, and/or Gc.compact after load
(-0.4 GB, +0.7 s). No run live.

**2026-12-20 resume point (memory lead).** 28.1% of Mathlib's 46M store
terms repeat an earlier module's (levels canonicalized): the distinct
33.1M match slean's 34.5M interned ids. Interning across modules: about
310 MB and possibly more kernel cache hits; needs a parallel shared
table at assembly. Bound the kernel win before building (FASTER).
Open question to the user: adopt Gc.compact after load (-0.4 GB, +0.7 s)?
No run live.

**2026-12-20 resume point (speed settled).** Per declaration LeanOx's
kernel is not behind slean's (FASTER); the two 2-3x outliers are 0.3%
of kernel time and are left. Open: memory, 3.2 vs 2.5 GB peak footprint
on Mathlib. Levers measured: Gc.compact after load (-0.4 GB, +0.7 s),
store term arrays 1.13 GB (46M terms vs slean's 34.5M expression ids:
see why LeanOx keeps more terms). No run live.

**2026-12-20 resume point (c6c68a0).** eval_at step budget 64. Mathlib
against slean, 3 rounds: 19.52/22.68 s vs 27.54/28.49 s, 947B vs 777B
instructions (1.22x), footprint 3.2 vs 2.5 GB. Remaining: the last 1.22x
of instructions (find per-declaration ratios to slean: needs an NDJSON
export for slean's --slowest, or LEANOX_ONLY counts on suspects), and
memory (store term arrays 1.13 GB, free heap after load). No run live.

**2026-12-20 resume point (0784ef7).** eval_at step budget: Mathlib
1510B -> 1109B instructions. Against slean, 3 rounds: 20.65 vs 27.76 s
(1.34x), 1.43x its instructions, 1.27x its footprint. Next: rerun
LEANOX_SLOWEST=40 on Mathlib and take the next outliers the same way
(LEANOX_ONLY=name LEANOX_STATS=1, compare evaluations to values). No
run live.

**2026-12-20 resume point (instruction gap located).** Three rounds on
Mathlib: LeanOx 1.10-1.12x faster than slean, 1.93x its instructions.
On ordinary closures the instructions are equal; the gap is particular
declarations: InternalProjectivityProof.aux in
Mathlib.Condensed.Light.Sequence takes 11.4 s (rfl through pullbacks).
Repro: LEANOX_SLOWEST=3 main.exe check -I ... -j 8
Mathlib/Condensed/Light/Sequence.olean (434B instr vs slean 224B).
Next: per-declaration counts and defeq unfolding order. No run live.

**2026-12-20 resume point (reserved segment buffers).** Peak footprint
on Mathlib 4.35-4.54 GB -> 3.21 GB, wall unchanged; slean 2.5 GB.
LEANOX_STATS now prints the peak heap and term arrays. Remaining memory
levers: free heap after load (compaction, 0.4 GB for 3% time, not
kept), the store's 1.13 GB of term arrays. Instruction gap (2x slean)
still open. Suites rc=0. No run live.

**2026-12-20 correction (a198304).** By footprint slean uses less memory
than LeanOx (Mathlib 2.5 vs 4.5 GB, Init 389 vs 575 MB); the earlier
"less memory" figures compared resident sets. Time lead stands
(1.17-1.34x). GOAL and FASTER corrected. No run live.

**2026-12-20 resume point (2147244).** macOS no longer reopens parts to
drop their pages: system time on Mathlib 18/11 s -> 7.5/7.2 s, footprint
unchanged, but resident peak 4.5 -> 10.8 GB (clean file pages), which is
what bench-references reports as memory. Compare footprints on macOS.
Kernel profile lever still open: the cost of a hash-consing hit (three
scattered reads). No run live.

**2026-12-20 resume point (after the three eval_at attempts).** Three
caches for eval_at's rebuilt applications gave no win (FASTER). Next:
histogram the rebuilt applications (range, spine length, reads) before
designing a fourth. lib/nbe.ml is the committed version; no run live.

**2026-12-20 resume point.** Kernel lever located (FASTER, "Where the
kernel's time goes on Mathlib"): 77% of eval_at's 44.6M application
builds on Trigonometric.Basic already exist; a whole-beta memo would
reach only 3.3%. Next: a memo for eval_at's application subterms keyed
by the slots each reads, bounded at about 12% of the checker on Mathlib.
No run live; lib/nbe.ml is the committed version.

**2026-12-20 resume point.** Kernel profile on Mathlib (FASTER, same
date): intern_join 15.9% and eval_at 15.7% self; 76% of 64M interning
calls on Trigonometric.Basic find an existing value, from beta
reduction in eval_at (uncached). Next: which beta reductions repeat,
and a memo keyed by body and argument values. No run live; lib/nbe.ml
restored after the counting builds.

**2026-12-20 resume point.** Kernel vs slean: Lean closure 1.34x (8
workers) and 1.31x (1 worker) faster; all of Mathlib at 8 workers 27.1
vs 31.7 s, 4.5 vs 9.7 GB, but 1528B vs 779B instructions (FASTER).
Mathlib's cache is in ~/src/lean/mathlib/.lake (7.5 GB, v4.37.0);
OLEAN_PATH = its build/lib/lean and packages/*/.lake/build/lib/lean.
Next: profile LeanOx's checker on Mathlib for the 2x instructions. No
run live.

**2026-12-20: the kernel is the product (user's decision, 3b13378).**
First kernel comparison: Lean closure at 8 workers, LeanOx 2.58 s vs
slean-kcheck 3.46 s, 1235 vs 1876 MB (FASTER). Next: reconcile the
declaration counts (224,592 vs 216,012), then the same comparison on a
Mathlib export with gruszka, and at 1 worker to see per-thread speed.
No run live.

**2026-12-20 resume point.** Morrobay skipped (user); the local rerun
was stopped (no overlay script after the cleanup; 205 Std modules fail
on both sides without it). Estimates in FASTER: 3.3-3.7x stock; slean
1.7.0 reports 1.7-2.4x faster than stock. Open with the user: strategy
(reference-counted runtime, kernel as the product, or changed goal).
No run live.

**2026-12-20: disk cleanup (user's request).** Deleted every
`_build` tree but `default` and `install` (old bootstrap-*, bench,
mathlib436, probe and resume trees), `~/Library/Caches/leanox` (store
and link caches, rebuilt on demand) and the session scratchpad. Scratch
paths named in earlier entries (aot*.exe runners, tp_*.trace, allocprof_*,
leanb/stdb overlays, std_srcs.txt, lean_srcs.txt, overlay*.sh, profrun)
no longer exist: rebuild runners from the named commits and regenerate
module lists before rerunning a comparison. Morrobay's
~/src/leanox-bench and /tmp/leanox-bench are untouched. No run live.

**2026-12-20 resume point (after deb0fb4).** Lean's profiler, stock vs
LeanOx with Elab.async=false on both: every category 3-4.5x stock except
simp (9.7x on Balancing); import's excess is one-time image translation.
Simp's excess is collector work (45% runtime on Balancing): promotion
through Ir_expr.replace's cache (20%) and kernel interning (12%), each
under the bar alone. Morrobay comparison not run (user stopped polling).
No run live.

**2026-12-20 resume point.** Lean package at 8x1, interleaved on a
loaded Mac: stock 153/155 s, LeanOx 522/488 s (3.1-3.4x), 0 different
(FASTER). GOAL updated. The Morrobay 16-worker comparison is the one
open measurement; the user stopped polling there. No run live.

**2026-12-20 resume point (after 159293c).** Measured since: unshared
arrays bounded at ~3% (not built); the first hand port again with
images, noise (undone); scaling inside one module matches stock (1.3-1.7x
from 1 to 8 threads on both), so the gap is per thread, 3.4-4x. The
Morrobay comparison is not run (user stopped polling). No run live.

**2026-12-20: unshared arrays bounded at about 3%, not built** (FASTER,
same date). In-place updates break the front end (it reads older
versions, 3-4% of updates); a sound scheme would need reference counts.
Remaining structural option: one process compiling several modules over
shared images (memory, not per-module time). No run live.

**2026-12-20 resume point (41be630, all local, nothing pushed).**
With images on, the profile is flat (FASTER, "Where the time goes with
images on"): collector about 15%, name comparison 7% (its pointer test
already compiles to same_address in the runner; tools/aot/gen is an
older benchmark tree), Varray updates 13% of allocation. No single
item over 3%. The AOT selection is saturated (earlier note). Open
choice for the user: unshared-array updates without version records,
or one process compiling several modules over shared images. No run
live. Profiles: scratchpad tp_img.{trace,xml}, allocprof_img30.txt.

**2026-12-20 resume point (a862b36, all local, nothing pushed).**
Images on by default (47016c4); 03d027e inlines leaf for non-host
blocks and resolves image pointers by a dense index (a one-module
InferType compile back to 10.56G cycles; Std 8x1 about -4%
interleaved). Bounded and set aside: freezing the loaded program
(marking is off the critical path in a warm runner). The 30-module
profile's remaining items are each 1-2% (name comparison, evaluator
call protocol, Varray stores, Ir_env lookups) or already tried
(FASTER). Morrobay polling stopped by the user; ~/src/leanox-bench
there is at 7dfce99 (before images were default). No run live.

**2026-12-20: frozen images on by default (user's decision).**
`LEANOX_IMAGES=0` reads regions in place. Suites rc=0 with images on
(996 lines). Morrobay polling stopped at the user's request; the timed
16-worker comparison is not run (~/src/leanox-bench is built there).
No run live.

**2026-12-20 08:10 resume point.** Verified: 59a01c9 (all local,
nothing pushed). Images (LEANOX_IMAGES, off by default) correct on
ARM (Std at 8x1, 4x2, 1x8; Lean package 8x1) and x86_64 (Morrobay,
Std 4x1); Lean package 8x1 -5.6%, +0.44 GB a runner. Morrobay: branch
copied by bundle to ~/src/leanox-bench (commit 7dfce99, runner built
there); its own ~/src/leanox untouched. Waiting for Morrobay's VM and
Lean jobs to finish (load ~13 at 08:09) before the timed comparison:
from ~/src/leanox-bench, tools/build_many.py with an absolute runner
path, --stock vs LeanOx vs LEANOX_IMAGES=1, 16x1 and 8x2, on Std
(/tmp/leanox-bench/std_srcs.txt, overlay.sh) and the Lean package.
Live: a local watcher (task bmq3vdhbz) polls Morrobay every 5 min for
up to ~9 h. Open decision for the user: images default, flagged or
removed.

**2026-12-20 c98d367: frozen images prototype (LEANOX_IMAGES, off).**
Std and the Lean package match stock with images on. Per module
12-14% faster after translation; Std 8x1 2-7%; Lean package 8x1 473.8
-> 447.5 s (-5.6%). Translation 1.05 s per runner. Morrobay still busy.
Decision for the user: make images the default (cost ~470 MB private
memory per runner), keep them flagged, or drop them. No run live.

**2026-12-20: Lean package at 8x1: stock 137 s, LeanOx 471 s (3.4x),
matching.** FROZEN-IMAGES.md (c7d1639) drafts imported objects as
out-of-heap OxCaml values; prototype awaits the user's decision (risk:
collector invariants, +470 MB per process until shared). Morrobay
polled for the 16-worker run. No run live.

**2026-12-20: Std against stock over the same DAG.** build_many.py
--stock: stock 37.1/36.8 s, LeanOx 178.2/177.9 s (4.8x), 402 modules,
4 x 2, Mac; Lean package 1,301 modules: stock 168 s, LeanOx 655 s
(3.9x), matching. Splits of 8 cores on Std: 8x1 4.2x, 4x2 4.8x,
2x4 4.3x, 1x8 5.2x; threads inside a module do not narrow the gap.
Parallel modules inside one runner not built (FASTER: its
per-module state is process-wide; Lean upstream runs one module per
process). Promotion ranking unchanged. Next: single-module cost, the
source of the 4.8x; Morrobay still busy (no perf runs). No run live.

**2026-12-20 8d8dac8: kernel caches scoped to one module.** A census of
the heap by module global showed globals reach only ~25 MB; the growth
was the worker domain's Ir_kernel_env cache (0.3 -> 248 MB over four
large modules). A generation counter, advanced by --compile-many after
each module, gives each module empty caches. 24 Std modules: live
757 -> 507 MB, RSS 2.93 -> 2.53 GB. Std 402: never restarted 198/182 s,
every 32 183/175 s; build_many default recycle 8 -> 32. Suites rc=0.
The runner leak is closed. Next: AOT speed (single-module compile
cost), Morrobay still on hold for performance runs. No run live.

**2026-12-20 b46dcf4: runner leak fixed.** A C heap walk from every
unit's globals (caml_globals; temporary, removed) found the holders:
Ir_dropped kept filled promise cells until its list doubled, and
Ir_env.by_tree kept every ImportedConsts. Live heap over four empty
modules 347/391/434/477 -> 335/337/337/337 MB. Suites rc=0 (996 lines).
Std 402 modules: recycle 8 192 s, 32 186 s, never 210 s, matching
stock. Next: find what still slows a never-restarted runner (live heap
and per-module time over a long sequence of real modules), then drop
--recycle if nothing remains. No run live.

**2026-12-20 done: Lean package through build_many: 1,301 modules in
690 s, 0 different from stock (102,274 declarations, 331,142 IR);
fresh runner per module 985 s (-30%). Std restart interval: 2 ->
224 s, 8 -> 197 s, 32 -> 292 s (worse than fresh): the leak costs time.
No run live.**
Was live: All 1,301 modules
of src/lean/Lean through tools/build_many.py (4 x 2, recycle 8, nice),
overlay of stock Lean in $K/leanb, script $K/lean_run.sh, logs
$K/lean_build.log, $K/lean_cmp.txt, $K/lean_cmp_ir.txt
(K=/private/tmp/claude-501/s/256696845666/scratchpad). Started
~03:15 local. Open question to the user: value-representation redesign
(bounded 10-15%) or parallel modules in one runner (needs the leak and
a Morrobay measurement). Morrobay still busy (VM 356%): no perf there.

**2026-12-20 verification note.** Suite runs for 0a2e891, eb3b2a1 and
the first try of 30348be printed `rc=$?` after `| tail`, i.e. tail's
status. Rerun at 30348be with dune's own status: rc=0, no errors
(`dune build --profile release @test/runtest @test/oracle` with
LEANOX_AOT=1), covering all three. Capture dune's status directly.

**2026-12-20: one cause found.** Runtime.markPersistent and
Runtime.forget add their value to Ir_primitive.roots for the process
lifetime; Lean's front end marks each imported environment and the
snapshot tree that way. `--compile-many` now runs each module in
Ir_primitive.with_lifetime, which drops the roots the module added when
it returns (those from initialization stay). InferType six times:
357 -> 483 MB live instead of 369 -> 728 MB. Still open: an empty
module importing Lean grows 43 MB a run with roots empty between
modules; also ruled out Ir_value.leaves (7 entries) and Ir_env.by_tree
made weak (no change, reverted). --recycle stays.
The interpreter runner (ir_run) leaks the same 43 MB a run, so it is
not generated code. Gc.Memprof started on both the main domain and the
pool's worker (earlier probes sampled only the main domain, which is
why they saw almost nothing): of 3,057 samples surviving four runs,
most were allocated by Lean's import itself:
EnvExtension.modifyStateImpl and setImportedEntries (extension states
filled from imported entries), ImportedConsts.mergeLazy expansion and
findEntryAux in ConstTrie (forced through Ir_env's lookup cache),
Namespace and ScopedEnvExtension registration. So each run's imported
environment stays reachable from something not yet found. The holders
ruled out so far are listed above. Next: compare Obj.reachable_words
of each initialized constant and of every DLS value before and after
a run with the roots scoped, and check Ir_env's Lookup_cache values
created for an environment (line 201) and whatever holds them.
Done since: Lookup caches are per ImportedConsts (ConstTrie.lean:303),
not shared. With roots scoped, Obj.reachable_words of (machine,
kernel cache, Ir_region.regions, Ir_env.by_tree, roots) grows 333 ->
346 MB over four runs while live grows 347 -> 477 MB: about 39 MB a
run is held outside them. Also flat or empty: the worker domain's
machines, current task and streams; the main domain's streams;
Ir_blocking and Ir_prof. Remaining roots not measured: other modules'
top-level values (including generated units), domain stacks and C
roots. Stopped here; --recycle bounds it.

**2026-12-20 open: a long-lived runner keeps each module's imports.**
`--compile-many` live heap after a full major GC grows per module: the
same InferType six times 369 -> 728 MB; an empty module importing Std
+5 MB a run, `import Lean` +43 MB a run, so it scales with the imported
environment. Not held by program.initialized (every Lean builtin ref's
reachable size is flat), Ir_region.regions, the kernel's per-domain
caches, the machine's fns and sites, or Ir_env.by_tree (made weak: no
change, reverted). Gc.Memprof recorded almost nothing (13 surviving
samples where about 2,800 were expected), so the holder is still
unknown. Also ruled out (one domain, `import Lean` six times): the pool
is idle after each module; Ir_loop alarms, readers and writers are
empty; the thread count stays 4; worker-domain kernel caches and
machines are flat; Ir_dropped tracks 7 promises, none pending. Since
the program (reachable from every machine) is flat at 330 MB, the
holder is outside all of these: next, a heap census of the live
blocks' tags and sizes before and after a module. Meanwhile
tools/build_many.py replaces a runner after --recycle N modules
(default 8). Stock Lean never repeats runFrontend in one process, so
this is ours to bound.

**2026-12-20 checkpoint: one process compiles many modules.** Start-up
is 45% of compile wall time over 20 sampled Lean modules. `aot_run
--compile-many FILE` (lines SOURCE OUTPUT [-D...]) links and initializes
once and runs shellMain per module; IO.Process.exit raises
Ir_os.Exit_requested in this mode only. 20 modules: 37.48 -> 23.30 s,
compare_modules vs stock 0 different (decls and IR). Suites and oracle
pass. Next: a build driver feeding --compile-many in dependency order,
then modules in parallel within one process. Nothing pushed.

**2026-12-20 checkpoint: parallel selection check.** Runner start-up
dominates small modules (empty module 2.6G cycles vs stock 0.17G). The
compiled-IR selection check now runs on all domains: empty compile at
8 domains 0.89 -> 0.73 s. Suites and oracle pass. First native port
(instantiateBetaRevRange) correct but no cycle win, reverted; the port
machinery stays (50da1a7). Next: Lean initialization (0.25-0.36 s; minor
GCs stop all domains), measured on an idle machine. Nothing pushed.

## Resume here · 2026-12-20 (after 4979304)

**Mathlib v4.37.0 on Morrobay (d00ccdc) is complete:** all 8,793
modules match stock's compiler output. The main run matched 8,731
(32,793 s on 16 processes); 2 hit ENFILE (RingTheory.Flat.Equalizer,
AlgebraicGeometry.EllipticCurve.Weierstrass) and matched on a niced
rerun ($N/rerun); the 60 behind them were built by $N/rest.py (only
modules missing from $N/full2, in dependency order) once the host's
file table had room, and match: 2 from rest.log and 58 from rest2/3.log,
3,805 declarations and 4,037 IR declarations. The only IR differences
are the known Finset.uIcc proof and Echelon.Cert (reference-count
sharing). The kernel audit checked 511,259 declarations through 4,314
modules, 0 errors. Earlier "object file ... does not exist" failures of
rest.py were its own race (readiness tested module names against the
futures, fixed with `running.values()`), not ENFILE; only 3 errors in
rest.log were "Too many open files". $N/full3, $N/leanox-cur, repro437
and repro-imp are deleted.

**Native ports approved (2026-12-19, GOAL.md).** Generated-code
overhead a port would avoid is measured first: steps at jumps dropped
(this commit, -1.8% to -3.6% cycles). Bounded since, no win (FASTER.md):
heartbeat counting, direct Expr extern calls, smaller code (out-of-line
missing-branch failures). The per-operation instructions left are not
where cycles go; the user was told (2026-12-19) that the remaining large
lever is the value representation itself (field reads of one load,
in-place updates where unique), a runtime redesign awaiting their
decision, and that 1:1 ports keeping Lean's layout are bounded at
roughly 5-10% for the whole Meta core. Build trap: a plain `dune build` (no LEANOX_AOT=1) deletes the
runner's files while dune's database keeps them as built, and the next
LEANOX_AOT=1 build fails with "Unbound module Aot_values"; build
everything with LEANOX_AOT=1, or move _build/.db aside once to recover.
Runner baseline for A/Bs: a build of 519ece5 ($K/aothead3.exe).

**Since 0e37a49 (local):** 990bc9c keeps compacted views and errors
out of line in tag and field reads (3-13% fewer cycles, runner text
35.5 MB); 86bc582 calls Expr.data, Expr.mkAppData and mixHash with
unboxed words (Ir_word_extern); d00ccdc adds promotion ranking to
LEANOX_ALLOC_PROFILE (9.8% of minor words promoted on Balancing). An
open-addressing Address_pairs was reverted (no win, +15% memory).
Since then, all null and recorded in FASTER.md (6d6c71e, 20996eb):
an inline heap fast path for scalar reads (2-7% fewer instructions,
cycles unchanged), minor heap 1M and 4M words (no win, more memory),
and a bound of about 3% on removing compacted views; minor heap
sizes, GC space overhead 120/150, persistent-array redesign and a
shared decoded store all bound at 1-2% (377634a, 942346c, 4e1bd1b).
92911dd boxes wide words with one Zarith call (HashMap.Basic -9%
cycles). Remaining Zarith cost: `Z.to_int64_unsigned` reading big
words back (a C call returning a boxed Int64), under 1%, not worth a
stub on Zarith's private layout (1d1f67c). Minor GC cost tracks the
promoted volume, not collection frequency (3c365e4). A cache skip in
`Ir_expr.replace` was no win (6107ac4). Per-function comparison with
stock (69c3bfa): bc5a0bb compiles small-word conversions inline and
11c4b44 makes ptrAddrUnsafe a word extern, both neutral; what remains
above stock's share is structural (no reference counts, so in-place
updates copy). The gap to stock is instructions (7.6x stock's,
cycles 6.1x; ee58bf7). For front-end A/Bs use `tools/ab-front.sh RUNS
SOURCE A B` (single domain, minimum of interleaved runs, repeats to
0.2%); 8-domain runs vary up to 7%. Kept since: one header read per
field (933af56), tag (47a4f7e) and scalar (46bb7dd) access, 2-4% cycles
each; cumulative since 86bc582 Array.Lemmas -5.7% and Balancing -6.7%
cycles on one domain (95fc2ba records the table). 963cb66 and 8ea4ec6 then
dropped the float-array test from field access and Varray buffers
(about -2% cycles each). Measured together against 86bc582 on one
domain: cycles -11.4% Array.Lemmas, -9.4% Balancing, -5.6%
HashMap.Basic; instructions -5.9%, -6.4%, -3.6%. Runner baseline binary for further A/Bs: a
build of 8ea4ec6. Then 182f406 (branch on comparisons, not a boxed
Bool's tag) and bd8d2d4 (an unlimited step budget is not charged), each
about -0.5% to -2.7% cycles; heartbeat charges measured free.
6b51f4d names closure functions by interned symbol (-2.7% cycles on
Array.Lemmas). f5d4950 adds LEANOX_AOT_PROFILE=1, a shadow-stack profile
by Lean function; FASTER.md has the subsystem table. e829596 keeps the
IR link between runs (lib/ir_link.ml, in the cache directory): start-up
2.5 s to 0.85 s, HashMap.Basic -12% cycles. e37e10d compares
compacted expressions in place (import Lean: -9% instructions;
test/ir_expr_equal_test.ml). Start-up against stock is now 1.3 s vs
0.22 s with no import and 3.1 s vs 1.3 s with `import Lean`; measure
stock with the 4.37.0 binary by path (outside the repository `lean` is
elan's default and fails at once). Then 121eaa4 reads and writes UInt8
fields without type dispatch (-1.0 to -1.6% cycles), a4a4f5a compares
memcmpStr ranges in place (up to -2.1%), and 09f8c45 and 4979304 grow
tools/aot/frontend.txt to 5,773 functions from interpreted-call counts
over seven modules, Lean.Elab.App and ExprDefEq among them (-0.5 to
-3.7% and -1.4 to -2.0% cycles; runner 77.3 MB). Not kept: in-place
name equality, extern argument pass-through (FASTER.md). Headline at
8 threads over eleven modules (121eaa4): 3.3-5.2x stock's time.
tools/aot/frontend.txt then grew to 6,773 functions ranked by interpreted steps (-4.4% cycles on Elab.App, runner 93.5 MB), and the getrusage probe no longer compares process times (a macOS flake at -j 8). 9557efd compiles ptrEq as Ir_value.same_address, claiming no identities
(-3.6% cycles on Elab.App), 58f0df7 unpacks in one allocation, and
519ece5 keeps one link cache per build: until then every interleaved
A/B relinked in both arms (fair but noisy; HashMap.Basic 20.4G vs 16.0G
instructions a run). Runner baseline for A/Bs: a build of 519ece5. Morrobay: no
performance measurements until the Talmud job and the other jobs there
finish (user, 2026-12-19); the Mathlib correctness run continues.
At 5,068 same, it has 2 FAILED with "Too many open files in system"
(ENFILE while reading an import's .ir: RingTheory.Flat.Equalizer,
AlgebraicGeometry.EllipticCurve.Weierstrass); our runners hold mappings,
not descriptors (lsof: about 7,900 txt entries, 3 fds each), and the
host runs other heavy jobs. Rerun niced on 2026-12-20 with the same
arguments into $N/rerun ($N/rerun-tree for tools/compare_modules.exe):
both compile and match stock (240 declarations, 140 IR declarations),
so the failures were transient. Their dependents in the run were not
built; extend the stage after it ends to cover them. `loopActivity` in the IR oracle
failed once and passed four reruns: a timing flake. Next candidates:
GC marking (7% self time, 24 major collections on Balancing) and the
front end's compiled code, where the 6x per-thread gap is spread.

**Checkpoint 0e37a49.** A constructor's block tag is
its index plus one, leaving tag 0 to host values: 5-14% fewer cycles,
runner text 59.4 to 50.9 MB; suites pass with LEANOX_AOT=1. Measured
since and recorded as null or negative in FASTER.md: region search
without list copies, GC space overhead 200, an inline leaf check,
uncharged unlimited fuel, -O3 for generated code (bit-identical). The
AOT selection is saturated (step counts in scratchpad/profrun/c4k_*).
Stock-versus-LeanOx self-time samples of Balancing are in
scratchpad/{stock_bal,ours_bal}.txt (scratchpad/selftime.py).

**Earlier checkpoints (local).** 8855b09 caches constant lookups
lock-free per ImportedConsts, as Lean 4.37's const_cache does
(Balancing at 8 domains 26.5 to 21.2 s); 8ef87a6 allocates Lean
constructors as generated OxCaml variants (tools/ctor_shapes.ml)
instead of the C stub (4-9% fewer instructions). Both pass
`@runtest @test/oracle` with LEANOX_AOT=1. Measured runners are in
the session scratchpad (aotlf2 = 8855b09, aotcs = 8ef87a6).

**Two Mathlib findings of the 626d4ee run, settled.**
Mathlib.AlgebraicGeometry.StructureSheaf failed there with a typeclass
heartbeat timeout at line 229; with current code (f5b5acb, in
$N/leanox-cur) it compiles and matches stock (`/tmp/leanox-cmpmod437.sh
RUNNER MODULE`). Mathlib.Tactic.Echelon.Cert still has different but
equivalent IR for certifyDecomposition: one join point's parameters in
another order, from LCNF ordering them by fresh FVarIds. Probing
`ngen.idx` before each command puts the divergence in elaborating line
161 (`let ⟨hlower, hdiag⟩ ← certifyLowerTriangularDiag ...`): LeanOx
takes 2 more fresh ids; isDefEq and synthInstance traces and the
created constants are identical. Budgeted comparisons (stock under
lldb, scratchpad/st437/budget_lldb.py; LeanOx with a temporary eprintf
in `equal_budgeted`) agree in number (6,715) but from call 20 stock
charges 1-2 units more in 1,162 calls (45,541 vs 43,623), and 28
results differ after call 3,614. Stock's budgeted_expr_eq_fn
(src/kernel/expr_eq_fn.cpp at v4.37.0) charges as LeanOx does; the
gap is pointer equality: LeanOx shares more subterms than stock, whose
sharing depends on reference counts. This is the same open class as
Finset.uIcc_map_sectR (below): kernel-valid, flagged by the comparator.
The stock oleans for its import closure (1.6 GB) are in
scratchpad/ech/theirs with the truncated source in scratchpad/ech/src.
$N/leanox-cur's _build is mid-rebuild; rebuild before reuse.

**Live: fresh Mathlib v4.37.0 on Morrobay at 626d4ee.** Stage
$N = ~/.cache/leanox-ZLz3dWw9/mathlib437; leanox synced by rsync and
built with LEANOX_AOT=1 (opam is /usr/local/bin/opam there). Started
18:59 with `PYTHONPATH=test nice -n 10 python3 -B $N/fullmathlib.py $N 16`
from $N/leanox, PID 94151, log $N/full.log, output $N/full. At 4h22
it had 3,425 modules "same". Differences so far: Finset.uIcc_map_sectR
(aesop, reference counts, accepted) and the IR of
ImportGraph.Imports.Pretty (fixed by f86b2a5, below; this run still
reports it). The previous run's output is $N/full-26619e2 (13 GB, delete
once this run is through). Every 30 minutes it records the compared,
dependency-closed prefix in $N/full, so a stopped run resumes with
`test/mathlib.py ... --extend $N/full` into a new directory (a64224e).
Scratch on Morrobay to delete when done: $N/leanox-hb, $N/leanox-prof,
$N/repro437, $N/repro-imp, /tmp/leanox-*437.sh.

Local, not pushed: a0f8bcb, cfd8f38, 36dfcf5, a64224e, 614ce84,
626d4ee, 2ef2f45, 2388143, 7739cde, 6306581, f86b2a5, e10067a,
a0e522c, 1982323, 2811aa5, 28606d1, 2987825, 5f36e22, 7fba623,
aab079b, cfe659f, 556bea6, a83e5aa, 5374253, cdbf72d, e70694a, 1b9ce07,
60389ba, dbe283a, 0ad5a5d, 8855b09, 8ef87a6, f5b5acb, b60b468, 05f9291, dee65b9, 376ee73, 0e37a49, 7ada6c5, 990bc9c, 86bc582, d00ccdc and this docs commit. `@runtest` and `@test/oracle` pass at f86b2a5 (LEANOX_AOT=1,
release profile; the dev profile stops on old warnings in varray,
olean_decode and nbe).

**Views of one compacted object are one object (f86b2a5).**
`Ir_value.same` missed a constructor view and its compacted original,
so Lean's budgeted equality charged one more unit for a `have` type,
the InferType cache answered differently and elaboration took 8 more
fresh names; LCNF's bindCases orders join points by a hash map of
those names, hence the different (equivalent) IR. Found by probing
`mkFreshId` before each command (stock 2072, ours 2080 in a reduced
file), then call 130 of the budgeted comparisons (23 vs 24 units),
then an lldb walk of both expressions against a scratch-hook walk of
ours. test/data/front/FreshIds.lean is the regression test. The
Finset aesop divergence is unchanged by this fix.

**Unboxed words in compiled code (6306581).** UInt64/USize locals used
as words are int64_u: HashMap.Basic 40.0G to 36.0G instructions, 3.18
to 2.90 s at 8 domains; Array.Lemmas 680G to 605G, 21.9 to 20.4 s.

**Strings grow in place (2388143).** Array.Lemmas 43.5 s to 21.4 s and
3.7 to 2.3 GB at 8 domains (FASTER.md).

**Later the same night (a0e522c, 1982323, 2811aa5, 28606d1).** Newest
array version read without a lock; older versions copied instead of
rerooted; array reads and Nat div/mod/shiftRight on immediates as
compiled fast paths; 4,000 compiled functions (FASTER.md has each
table). Array.Lemmas at 8 domains: 21.4 s after strings, now ~17 s;
GC space_overhead 120/200 measured again, within noise for 10-25% more
memory, left at the default.

**Where the time is now.** Stock Lean: Array.Lemmas 6.7 s at -j1, 2.2 s
at -j8 (41.7G instructions); Balancing 5.8 s and 3.4 s. LeanOx: 20.7 s
at -j1 (67.6 s user) and 16.7 s at -j8 (69.9 s user). `-j 1` still runs
Lean's async elaboration on other domains (about 3.3 cores busy). A
per-thread sample at -j8: the main elaboration thread is busy 98% of
the time (the critical path), eight others 25-55% (async proofs), GC
helpers idle. So wall time is the main thread's per-operation cost:
about 7.6x stock on the critical path, 9x in total CPU. Across all
threads, environment lookups (Environment.find? through 4.37's
ConstTrie over compacted .olean objects) are 14.4% of busy time; the
compacted-object overhead inside them (bits_of, block_leaf, layout,
unpack, pointer: per child read one Packed record, one host block and
one option, and a header re-validation per field read) is about a
quarter of that.

Scratch runners in /private/tmp/claude-501/s/256696845666/scratchpad:
aotshare.exe (626d4ee), aottext.exe (2388143), aotword2.exe (6306581),
aotsame.exe (f86b2a5), aotlf.exe (a0e522c), aotcopy.exe (1982323),
aotfast.exe (2811aa5), aot4k.exe (28606d1). At 8 domains no build
writes byte-identical oleans from run to run; compare with
tools/compare_modules.exe. The step-counting worktree is
scratchpad/prof (detached at 2811aa5, clean; patch in
scratchpad/fnprof.patch and fnprof.ml).

**Morning of 2026-12-19 (5f36e22, 7fba623, aab079b).** Packed is one
inline-record block; compiled functions pass UInt64/USize parameters
and results as int64_u (hashes no longer become Zarith blocks);
traversal caches use int-keyed Addresses/Address_pairs tables instead
of polymorphic Hashtbl. Together about 8-12% fewer instructions at one
domain. Runners: aotpk.exe (5f36e22), aotws2.exe (7fba623), aotid.exe
(aab079b). Suites pass at aab079b (LEANOX_AOT=1, release).

Flake seen once at 5f36e22, passed six reruns: ir_eval's
resourceQueries `monotone` (getrusage counters between two calls) was
false at -j 8. A C reproduction with exiting and running threads never
saw a counter fall. Watch for it again.

**Later (556bea6, a83e5aa, 5374253, cdbf72d, e70694a).** Scalar fields
read and written with inline bytes primitives instead of C stubs;
scalar accessors inlined; compacted arrays read in place on the array
fast paths; Region.pointer and packed_bits no longer box; the
cached-data readers inlined. Balancing at 8 domains went from about
551-566G to 495-499G instructions over these. Suites pass at e70694a.

New diagnostic: `LEANOX_ALLOC_PROFILE=2e-5` prints the main domain's
heaviest allocation paths at exit (lib/alloc_profile.ml; raise `depth`
temporarily for longer paths). The local machine was loaded (load
average 10-55 from other sessions) for most of this stretch: compare
instructions or this profile, not wall time, until it quiets.

Where the time is now (Balancing, 8 domains): collector about 15%
(marking, promotion, sweep; a larger minor heap s=1M/4M did not help),
ConstTrie lookups about 10%, interpreter about 6%. Allocation (main
domain): compacted references (Region.locate) 10%, Varray Diff cells
for array updates 6-7%, expression traversal caches, interpreter
frames.

Startup: an empty module takes 0.71 s at -j 8 (1.3-1.6 s at -j 1)
against stock Lean's 0.20 s; linking (loading and indexing all IR) is
0.44 s of that at -j 8, 1.0 s at -j 1, initialization 0.22 s. Across
Mathlib's modules this is CPU-hours. The structural answer is one
process that links once and compiles many modules (shared frozen IR
and imported environments); not started.

**60389ba, dbe283a.** of_uint64's Zarith branch is out of line, so
words convert to values without a box. A quiet-machine bisection found
that a83e5aa's inlining cost about 2% cycles (2.5 MB more code) while
cutting instructions; dbe283a keeps the accessors out of line with
int64_u results instead: against 60389ba, cycles 179G to 168.5G and
user time 65.1 s to 61.0 s on Balancing at 8 domains. Compare cycles
(`time -l` "cycles elapsed") and text size, not just instructions.
The IR oracle's signals probe now runs one call per runner (it raced
at -j 8). Suites pass at dbe283a. Runners: aotld.exe (556bea6),
aotin.exe (a83e5aa), aotj2.exe (60389ba), aotol.exe (dbe283a).

Next: decide between per-operation work (ConstTrie lookups, Varray
Diff cells) and the many-module process.

### Now on Lean 4.37 (merge e778871, local only, not pushed)

checkpoint/simp-index merged lean-4.37 and targets Lean 4.37.0. In the
main checkout `@runtest` and `LEANOX_DEMO=1 @oracle` pass (logs
/private/tmp/claude-501/s/256696845666/runtest-main437.log and
oracle-main437.log). The kernel eta change is neutral on
`tools/ab.sh Lean` (instructions within 0.2% at 1 and 8 domains).
The Morrobay run below is 4.36: rerun its failures with dfaeee5, not
this branch. Next: Mathlib v4.37.0 (~/src/lean/mathlib) on Morrobay
once the 4.36 run ends.

### Lean 4.37 upgrade (branch `lean-4.37`, local only)

Worktree /private/tmp/claude-501/s/256696845666/up437 (scratch path;
the branch lives in the main repo). Commits: c270cfd (olean v4,
ModuleData tries), 2023cfb (front end externs, 32-bit Expr hashes,
CaDiCaL 3.0.1, Init references, partial-constructor struct eta),
6f3672f (runtime: processes, ids, maxRecDepth, extendedGcd, mulMod,
memcmp, renameIfNew), 0259061 (trailingZeros), 81c5abf (native writer
module summaries for instances and simp, csimp targets in native IR,
fixF runtime primitive, Scheduler allows Classical.choice), 9e568c0
(proof irrelevance, cherry-picked).
Verified 2026-12-17: `LEANOX_DEMO=1 dune build @oracle` and `@runtest`
pass (logs /private/tmp/claude-501/s/256696845666/oracle437e.log,
runtest437e.log); ir_eval.py agrees with stock; Init reaches 0 open
externs and the Lean front end 1 (Dynlib runAsInit).
Upstream source: ~/src/lean/lean4 (blobless; `git diff v4.36.0 v4.37.0`).
Mathlib for 4.37: ~/src/lean/mathlib (toolchain v4.37.0).
Known gaps: createTempDir/File names use 6 random characters, Lean 8
(pre-existing); a taken stdin never written stays open until wait;
native Lean IR for a local well-founded definition would still reach
WellFounded.fixF's Classical.choice (no test needs it yet).
Next: timing A/B against the 4.36 baseline at 1 and 8 domains, then
move main to 4.37 and run Mathlib v4.37.0. slean comparisons stay on 4.36.

### Proof irrelevance decides (dfaeee5, on this branch)

Four Morrobay Mathlib failures (Galois.Basic, SemidirectProduct, ProdL2,
SubMulAction.OfFixingSubgroup) were one kernel bug: conversion went on
past two proofs of different propositions, and lambda eta built an
ill-typed application ("expected a function type"). Reproduced locally
in 15 s with stock 4.36 Mathlib oleans copied to
/private/tmp/claude-501/s/256696845666/scratchpad/m436 (3.7 GB, delete
when done) and the reduced file scratchpad/rep/C.lean. All four modules
now compile against stock dependencies. Instructions unchanged on
`tools/ab.sh Lean` at 1 and 8 domains.

### AOT on 4.37 (b0c10e4, local): 2,000 profiled functions

A temporary step-profiling build (scratch worktree
/private/tmp/claude-501/s/256696845666/scratchpad/prof, not committed;
recipe in FASTER.md) ranked 4.37 functions; tools/aot/frontend.txt is
now the top 2,000. Compiled code calls uncompiled functions through
sites resolved once per machine; registration is split into 400-function
parts (one unit for 5,000 broke the ARM64 assembler). Instructions vs the
interpreter: -37% on Std.Data.HashMap.Basic, -36% on the unprofiled
Init.Data.Array.Lemmas; 5,000 functions add only 1-6% for twice the
binary. Measured and dropped: interned closure targets (neutral, +15 MB),
GC space overhead and minor heap sizes (within noise). Remaining cost is
allocation and value representation (collector 21%, values 20%; UInt64
above 2^62 as Zarith is about 3%). Next: typed, unboxed locals in the
values backend, fewer argument lists.

### Mathlib v4.37.0: two aesop proofs follow reference counts (626d4ee)

The first 4.37 run ($N = ~/.cache/leanox-ZLz3dWw9/mathlib437, $N/full,
log $N/full.log) built 8,693 of 9,211 modules; 517 dependents of
Mathlib.Algebra.Star.ZeroHom never ran and it recorded nothing.

1. **ZeroHom: fixed by allocation heartbeats (36dfcf5).** 25 h and
   97 GB before; 36 s now.
2. **Budgeted equality and shareCommon' (626d4ee).** Lean 4.37's
   inference cache keeps one candidate per hash and evicts it when
   budgeted equality runs out, so the units charged decide which types
   are inferred again and hence fresh ids; aesop's forward hash sets
   are keyed by fvar ids. Equality now charges as budgeted_expr_eq_fn,
   and shareCommon' shares. CategoryTheory.Sums.Basic now matches; on
   Mathlib.Order.Interval.Finset.Basic the first 1,178 of 37,781
   budgeted comparisons match stock in result and cost.
3. **Left open, by design: Finset.uIcc_map_sectR and
   AugmentedSimplexCategory.instMonoidalCategory._proof_4.** Both are
   kernel-valid with a different bound hypothesis. Cause, traced with
   lldb on stock and hooks in LeanOx: stock's instantiate_mvars walks
   an application spine without caching its prefixes and caches a
   child only when its reference count exceeds 1. The prefix
   `DFunLike.coe F α β inst toDual` shared by `toDual ?a` and
   `toDual ?b` is rebuilt twice and its unshared `inst` copied twice;
   LeanOx caches every node and makes one copy. The extra copy costs
   stock 6 more units at comparison 1,179 and exhausts the budget at
   7,002 (stock 64, LeanOx 58), evicting an entry LeanOx keeps. Matching
   this needs reference counts, which LeanOx does not have; the
   comparator flags these two modules as different.
   Tools (scratch, /private/tmp/claude-501/s/256696845666/scratchpad/st437):
   stock_budget.sh with budget_lldb.py logs every budgeted call;
   keys_lldb.py, prov_lldb.py, imv_lldb.py and bt_lldb.py log cache
   keys, constructions, instantiateMVars inputs and backtraces;
   ours_tc.sh runs a LeanOx runner on the same file.

### Done: all of Mathlib v4.36.0 on Lean's front end (dfaeee5)

The resumed stage $M/full2 (log $M/full2.log) finished: 2,498 of 2,498
new modules `same`, 6,619 reused from $M/full. All 9,117 modules
compared with 0 differences (612,988 declarations, 400,744 IR
declarations); the MathlibInit client matched; the kernel audit of all
9,117 modules accepted 807,070 declarations with 0 errors in 29.9 s at
16 domains. No LeanOx process is running on Morrobay. Next: Mathlib
v4.37.0 with the 4.37 build.

### Earlier: resumed full Mathlib on Morrobay (4.36, dfaeee5)

The first run ended 03:15: 4,512 of 7,010 new modules matched, 5 failed
(all fixed), 6,619 completed modules compared with 0 differences and the
kernel audit accepted 628,215 declarations. Morrobay's tree
$M/leanox now holds dfaeee5 (rsync, no .git), rebuilt with LEANOX_AOT=1
and elan's bin on PATH (the AOT rule calls `lean`). The resumed run
`$M/fullmathlib2.py` extends stage $M/full into $M/full2, log
$M/full2.log, 16 workers, started 03:25. Watcher: local task bjcn0n7lm.

### Live: full Mathlib on Morrobay

Started 21:15 PST from 890afad, x86_64, 16 jobs, with
`tools/full_mathlib.py` (roots Mathlib plus the earlier 22). Stage
M=~/.cache/leanox-ZLz3dWw9/mathlib-DTpPc66j on morrobay: log $M/full.log,
output $M/full, reused base $M/complete2107 (accepted on x86_64).
The graph has 9,117 modules, 2,107 reused. Early modules took 6-9x
stock Lean's time, all `same`. Check `pgrep -f full_mathlib` (or
`fullmathlib.py`) there before restarting. Reduce jobs if a Talmud
replay starts. Do not run dune there without LEANOX_AOT=1: it deletes
the AOT runner. Morrobay @runtest passed except verified_access, which
cannot find parity.exe (environment, not LeanOx).
Status 2026-12-17 01:50: 3,016 modules `same`, five FAILED, all fixed
since on this branch (ObjectProperty.Basic by 2a28951, the other four by
dfaeee5); the run still uses the 890afad binary. When it exits
(watcher task bllhynhsl), rebuild Morrobay with LEANOX_AOT=1 at the
current commit and rerun the failed modules and their dependents.

**Coverage first.** Defer compilation speed. Work in checkpoint/simp-index.
Leave .claude/ alone. Do not clean _build. The paths below use
`B="$PWD/_build/mathlib436/real-6539a94"` from the repo root.
Native tests cover 408 distinct installed files with stock dependencies.
The parser reads 489/2,419 sources, 262 with declarations.
The IR compiler coverage is tracked separately.

### Native coverage and machines

7b9c0ba passed the main 183 (62 Init, 50 Std, 71 Lean) in $B/prio60-full,
plus @runtest, test/olean.sh and the adversarial exports ($B/prio60-*, adv60). dc896c1 passed the 225 import
modules ($B/prio39-facades). 34 main modules check full public
manifests and SInt checks the full private manifest with an empty
public view. Stock dependencies remain.
Capitola ran both suites. Morrobay was at 58f7c42 with
no LeanOx job when checked over SSH. No remote changes. Both suites
support --shard INDEX/COUNT with a common batch size and plan.

Run make check-stock and make check-facades with JOBS=6 STOCK_WORKERS=3
and STOCK_BATCH=12 and 20 respectively. Of 2,013 remaining files,
1,930 fail parsing and 82 parse with declarations. The last file,
Lean/Elab/ConfigEval/MetaInstances, misparses ensure_eval_term_expr_instances
as part of open Meta Term and fails namespace resolution.

Monadic/Empty still lacks 12 generated match equations and splitters.
Source structures cannot use extends: the parser rejects it, so parents
come only from imported StructureInfo.
Reader's two missing helpers are instMonadAttachReaderTOfMonad.match_1
and ._proof_1. Compare with $B/list49.lean and $B/diffdefs.lean.
$B/prio39-Operations-package has Int vs Nat in ofScientific.
At Init/Data/BitVec/Package.lean line 32, no_index is an annotation
(Lean/Elab/BuiltinNotation.lean:551). Preserve its effect on simp
discrimination keys when implementing it.
Reuse $B/private-names.lean and $B/firstdiff.lean.
The primary Int and UInt instance bodies differ from stock.

The quantified dictionary fix advances
Init/System/FilePath to line 213 (some 0 on String.Pos.Raw) and
Std/Http/Data/Headers/Basic to a missing $dot1 type at line 53.
See $B/prio13-FilePath and $B/prio13-Basic. Disk had 18 GiB free.

Init.Data.Format.Instances lacks instToFormatProd.match_1. The bodies
of List.format and instToFormatArray differ from stock.
Init.Data.Zero still lacks npowRec.match_1 and nsmulRec.match_1.
Compare the installed signature with lean --run "$B/npows.lean"
"$(lean --print-libdir)/Init/Data/Zero.olean". See $B/fmtcheck.lean for String.toFormat.

### Mathlib comparison complete for this closure

No live Mathlib runs. Session 79923 exited 0.
$B/finishwide.log and $B/complete2107/compared-library.json are the
current evidence. Preserve complete2107/ours and complete2107/theirs.
The manifest contains 1,703 Mathlib modules and 404 dependencies. All
2,100 prior fingerprints match wide. To extend again use a fresh
destination, $B/widerunner and --extend "$B/complete2107", retaining
all roots in $B/finishwide.py. Check available disk first. A stock
client emitted a deprecation warning for Mathlib.Data.Real.Basic.
Keep the existing root in the graph for reuse. Full Mathlib remains open.

### Coverage runs

Check the logs even if session handles expire.

- Session 21801 finished with one failed job in wide.log and six blocked.
  The 2,100 completed pairs passed both comparisons (186,562 logical,
  172,477 IR declarations). Uncached checking of 18 maximal roots accepted
  361,430 declarations with four axioms on six domains. Keep wide intact
  as the verified extension base. Never enable IR for proof checking.
- Finished session 61807, probe.py, probe.log. 94 failed. The frozen 2c19f54 binary
  probes 113 files from the former 148-file plan. 113 results,
  19 passes, first ten included in 16ef8ac. Probe output
  lives in probe-2c19f54. A new code revision needs a fresh output
  directory. Passes after those first ten require signature checks
  unless explicitly recorded above.

  - Lean/Meta/Tactic/Grind/Order/OrderM
  - Lean/Meta/Tactic/Grind/Order/Util
  - Lean/Meta/Tactic/Simp/BuiltinSimprocs/Util
  - Std/Data/DHashMap/RawDef
  - Std/Data/DTreeMap/Raw/Iterator
  - Std/Data/Internal/List/Defs
  - Std/Data/Iterators/Lemmas/Consumers/Monadic/Set
  - Std/Data/TreeMap/Raw/Iterator
  - Std/Http/Data/Method

### Checkpoint history

## 2026-12-16 · Inductive indices behind definitions (2a28951)

Lean's kernel whnf's an inductive's type before reading each index
binder, so an index telescope may hide behind abbrev or def. Ir_inductive
now does the same (`whnf_type`). Fixes the Morrobay failure in
Mathlib.CategoryTheory.ObjectProperty.Basic (ofObj.mk); all 20
declarations then matched stock. test/front_end.py and make test pass.

## 2026-12-16 · Std empty iterator lemmas

7b9c0ba (Codex's work, reviewed and verified by Claude) replays
Std/Data/Iterators/Lemmas/Producers/Empty and its monadic sibling.
Field_lookup now serves both Native and Quantifier trial applications.
183/183 stock modules pass ($B/prio60-full). Sixteen interleaved runs
of 1,500 dot-call definitions and 1,500 named-argument theorems against
5af201f gave 0.314/0.319 to 0.316/0.319 s minimum/median on one domain
and 0.128/0.131 to 0.127/0.129 s on eight: no change.

## 2026-12-16 · Nested callback binders in Reader

370c2d2 passed 181 installed modules ($B/prio49-full), then added
nested NDJSON emission and a round-trip check. Final prio50 passed
@runtest, test/olean.sh and Reader replay. Reader matches seven source
signatures (four after universe normalization), three bodies and six
registrations per view. Two generated helpers are absent. Rank.lean
in $B/rank-src also matches stock on its signature and body. The
union of full181 and facades225 has 406 distinct paths.

On Capitola six alternating uncached pairs (prio45 to prio50) of
1,200 method calls took 135/135 to 132/135 ms minimum/median on six
domains and 196/198 to 196/198 ms on one. Four pairs checking the
35,433 declarations of Init/Data/SInt/Package took 466/471 to 461/465 ms
and 1765/1885 to 1778/1838 ms respectively. Median peak RSS changed
from 378.6 to 372.3 MiB and 299.9 to 302.6 MiB. Minor words after
load rounded to 4M more often than 3M ($B/large-check*). No clear
elapsed regression. Keep an eye on metadata allocations.

## 2026-12-16 · Lawful monad lifts and proof projections

a0f130b passed release @runtest, test/olean.sh and the 180-module suite.
Init/Control/Lawful/MonadLift/Basic replayed all 16 declarations.
All public signatures, ten generated definition bodies and four
registrations in each view match. The union of full180 and facades225
has 405 distinct paths. No change to the import-only suite.
Six uncached alternating pairs on Capitola (prio40 to prio45) for
120 proposition structures gave 129/132 to 127/129 ms minimum/median
on six domains and 162/164 to 160/162 ms on one. Median peak RSS was
90.1 to 89.5 and 49.6 to 49.1 MiB. For 1,200 method calls, six domains
gave 135/137 to 133/138 ms and one gave 195/199 to 196/200 ms.
Median peak RSS was 93.3 to 92.7 and 56.2 to 56.4 MiB. Treat as noise.

## 2026-12-16 · Receiver types under abbreviations

407fde7 replays Lean/Elab/Tactic/Grind/Anchor with a matching public
signature. Body differs in two let nondep flags and conditional
join point lowering ($B/anchor-diff). Release @runtest, test/olean.sh
and all 179 main modules passed. The union of full179 and facades225
has 404 distinct paths. On Capitola six alternating uncached pairs
of 1,200 method calls (prio39 to prio40) took 138/140 to 133/137 ms
minimum/median on six domains and 198/201 to 199/202 ms on one.
Median peak RSS went from 94.0 to 93.5 MiB and 56.1 to 56.2 MiB.
These differences are small enough to be noise.

## 2026-12-16 · Private signed integer orders

dc896c1 runs Init/Data/SInt/Package at standard fuel. All 55 private
signatures match, plus five private and zero public registrations.
No claim of identical proof bodies. Both installed suites passed with
403 distinct paths counted directly from logs. For frozen binaries use
--headers _build/default/tools/check_headers.exe with --facades.
Release @runtest, repeated simp edit regression and test/olean.sh passed.
On Capitola, six alternating uncached pairs of 1,200 records (prio26
to prio39) gave six-domain minimum/median 125/128 to 122/125 ms,
median peak RSS 90.6 to 89.9 MiB. One domain gave 175/177 to 174/175 ms,
54.8 to 54.7 MiB. Treat these small differences as noise.

## 2026-12-16 · Automatic fields in imported structures

77ba6f5 passed @runtest, test/olean.sh and all 177 stock modules
($B/prio26-{tests,olean,full}). Int and UInt packages match all
66 public signatures and six instance entries in each view. No claim
of body equivalence. $B/prio26-coverage.tsv equals prio8. The union
of $B/full177 and $B/facades225 has 402 distinct paths.
Six uncached interleaved 1200-record pairs on Capitola (prio13 to
prio26) took 128 to 127 ms median on six domains and 178 to 176 ms
on one. Median peak RSS was 90.8 to 90.6 and 55.0 to 54.6 MiB.
See $B/records-ab. This is a synthetic record workload only.


## 2026-12-16 · Preserving nondep

b801037 separates the mechanical Term.Let change from the automatic field
work. Tested together in prio26. @runtest and test/olean.sh passed,
including a dedicated assertion on interning and kernel equality in
primitive_test.ml ($B/let-test). This restores the have annotation in
the imported type of Int.instLinearOrderPackage._proof_6. The packed
kernel checker still erases this metadata. Counts unchanged.


## 2026-12-16 · Imported inherited record literals

7543ffb passed @runtest, test/olean.sh and 175 stock modules on Capitola
($B/prio18-tests, $B/prio18-olean, $B/prio18-full). Nine signatures,
the point body and a conflict rejection in test/inheritance.sh.
Select the ordinary constructor for directly supplied fields or parent
instance synthesis, including LawfulEqCmp. Native extends syntax and
automatic field tactics remain separate work. No change to stock counts.


## 2026-12-16 · Delayed quantified instance goals

3aafdac passed @runtest, test/olean.sh and 175 stock modules on Capitola
($B/prio13-tests, $B/prio13-olean, $B/prio13-full). The Delayed test
failed under prio8 and replayed 25 declarations under prio13.
Init.Data.Format.Instances matches nine signatures, one after universe
normalization, five bodies including String.toFormat and all six
instance registrations in both views. $B/full175 and $B/facades225
cover 400 unique paths. Parser unchanged since dc24aac.


## 2026-12-16 · Priorities and class declarations

dc24aac passed @runtest, test/olean.sh and 174 stock modules on
Capitola ($B/prio8-{tests,olean,full}, frozen prio8.exe). Parser
coverage in $B/prio8-coverage.tsv. LawfulHashable and EPostSlot match
26 signatures, four after universe normalization. Zero matches four
instance bodies and eight recursive signatures. All three match both
registration views. Zero still lacks two matcher wrappers. The union
of $B/full174 and $B/facades225 has 402 distinct paths.


## 2026-12-16 · Decidable instance wrapping

a7b3d91 passed @runtest, test/olean.sh and all 171 stock modules on
Capitola ($B/wrap2-tests, $B/wrap2-olean and $B/wrap2-full, frozen
wrap2.exe). Lean.Meta.Tactic.Grind.Order.Util now matches 15 signatures
and both decision bodies plus the reflection proof. WrongDecision
rejects mismatched propositions. Typed auxiliary slots share the parser
site with elaboration, avoiding a second walk to recover proof numbers.
Scope is one-step Decidable constructor wrapping. Full instance
transparency and parent reuse remain open. Facades last ran at 363d6f3.

## 2026-12-16 · Checked enum equality and dense field matchers

2104694 passed release @runtest ($B/enum3-tests), test/olean.sh
($B/enum3-olean) and 170 stock tests ($B/enum3-full, frozen enum3.exe).
Method and Version passed both name registration lists, --all and five
exact bodies each. The two equality proof helpers use simpler checked
proofs with stock signatures. Signal exercised an odd table, out-of-range
lookup and both equality decisions. Matcher generation covers dense
nullary enum matches in instance fields. Facades last ran at 363d6f3.

$B/enum-bench/bench.py compares size2 vs enum3 on Enums.lean (eight
families of 40 constructors, Init.Prelude, build including output, cache
off, four alternating pairs). Results in $B/enum-bench/results. Minimum
and median on one domain went from 3.79/3.86 s to 1.20/1.20 s, and
on eight from 0.94/1.00 s to 0.34/0.35 s. Eight-domain median peak RSS
fell from 510 to 269 MB. No general compilation speed claim.

## 2026-12-16 · Shared SizeOf generation

c8d3c5b generalizes record sizes to nonrecursive, nonindexed module
families. The first build selected the default zero instance in an
immediately following theorem and disagreed on the universe for an
LRAT literal. Reserving the generated declaration positions and
normalizing field levels fixed both. Release @runtest and test/olean.sh
passed ($B/size2-tests and $B/size2-olean). Stock Lean replayed and
imported Choices built on one and eight domains. All 169 stock modules
passed ($B/size2-full, frozen size2.exe), with 124 size body matches.
Method matched both lists of 45 name registrations, 145 signatures and
42 exact size bodies ($B/size2-method.log, $B/size2-comp). Five missing
declarations keep the full interface open. Facades last ran at 363d6f3.

## 2026-12-16 · Constructor runtime export

d10f563 passed release @runtest ($B/tag1-tests), test/olean.sh ($B/tag1-olean)
and all 169 stock modules ($B/tag1-full, frozen tag1.exe). Seventeen
unsafe tag bodies matched exactly. The kernel rejected TagChoice.ctorIdx._impl
and accepted TagChoice.ctorIdx. Both public and private views export
the unsafe implementation. No implemented_by dispatch added. Method matched
45 public and 45 private registrations and all 103 emitted signatures
($B/tagprobe.log, $B/tag-103.log). Full manifest still fails. The 225
facade results are from the prior checkpoint.

## 2026-12-16 · Verified 225 import modules

363d6f3 adds check-facades. Initial session 50309 ($B/facades1.log)
passed 205 and failed 21. Isolating Init passed session 81882
($B/facades-init.log). Restricting selection to imports, scopes and
settings removed MetaInstances. Session 46187 passed shards 8 and 9
of 23 ($B/facades-{8,9}.log), covering all remaining affected siblings.
Audited unique passes against $B/facades2-plan, zero-declaration
replays and stock import comparisons using frozen records3.exe.
Negative controls rejected different imports, nonempty declarations
and empty --all. Parser scan and main suite membership unchanged.

## 2026-12-16 · Record helpers and 169 installed files

3cdbbe0 implements inj and injEq for independent record fields and
SizeOf functions, instances and specification theorems for nonrecursive
module records. Type families get an indexed dictionary. Session 35009
records3-full passed 169/169. Session 4662 rtests3 passed release
@runtest. Session 89329 rdetail3 verified 79 signatures including
three after universe normalization and three exact size bodies for
OrderM.Context. Session 22649 rclient3.log replayed Records and Use
(35 plus 3 declarations). The earlier MatchAltView readback regression
was fixed by trimming trailing explicit binders with Env.cons.

## 2026-12-16 · 2,107 paired modules verified

87e8858 records finishwide.log. The rebuilt runner matched all seven
remaining modules including NatAntidiagonal. Both full comparisons
passed (187,255 logical and 172,827 IR declarations). Through nine
maximal roots the uncached checker accepted 362,121 declarations,
four axioms, zero errors, eight domains. This uses Lean frontend IR
in LeanOx, separate from the 167-file native suite.

## 2026-12-16 · Structural helper generation and 167 installed modules

e25ad51 derives _f and _sunfold for ordinary direct recursive fields.
Multiple fields use the right-associated PProdN layout. Only the module
writer creates the partial _unsafe_rec function. Rec5-project exercises
Nat.brecOn and verifies the logical environment omits the runtime name.
Session 54036 passed release @runtest with LEANOX_AOT=1 and produced
widerunner. Session 31289 passed all 167 files (rec5-full). Session
25169 rec5-deep used stricter --names --all on both Grind ToExpr files
and --names --levels --all on List.Defs. All 35 signatures, four instance
bodies and all runtime safety tags matched. The earlier rec3 failures
for two recursive fields are resolved.

## 2026-12-16 · Shared thunk forcing

91f9e0b serializes first evaluation and publishes a successful result
atomically. The four-domain test failed with CamlinternalLazy.Undefined
before this change (thunk-old) and passed in session 56855. Session
3041 matched NatAntidiagonal three times (retried.log, 65 logical and
27 IR declarations). The old runner also passed once in retryOld.log.
The exact original call site is unknown. Thunkrunner predates the final
change to request a view of packed values in the region writer.

## 2026-12-16 · Simple equation proofs and 166 installed modules

1a7467d implements the simple lambda telescope case for public module
theorems using rw and simp. Private equation names can mention private
dependencies. Check their proofs and types in the full environment.
Session 14076 passed release @runtest including clean vs incremental
comparison on one and four domains after exposure edits. The EqVis
fixture passed stock replay and four signatures.

Full eq4-full (97170) passed 165/165. Monadic/Set was added afterwards
and passed separately on four and eight domains (eq4-set, eq4-strict).
Session 13913 eq4-body2 reran all three additions against the new
Stock.lean --equations check. All 27 signatures matched, two after
universe normalization. All 11 equation bodies matched exactly.
The earlier eq3-full private import failures are resolved.

## 2026-12-16 · 1,911 Mathlib pairs

4b6c79d records auditwide8.log, session 58113. All 167,527 logical
and 162,450 IR declarations matched in this snapshot. The independent
uncached checker traversed 41 roots on eight domains, accepting 342,416
declarations with four axioms. This is the paired frontend run, separate
from the native installed-source suite. Expansion continues toward 2,107.

## 2026-12-16 · Ordering instances and 163 installed modules

8e5d4eb adds Init.Data.Ord.{String,BitVec,UInt,SInt} and
Lean.Meta.Tactic.Simp.BuiltinSimprocs.Util with full signature and name
checks. Session 35657 passed all 163 ($B/prune-stock, four jobs, two
workers, batches of twelve). Release @runtest passed in 57438
($B/prune-tests). The scratch build used for stock had identical lib
sources. SectionUniverses covered applied Iff projections and alias
dispatch on one and eight domains with 1,419 declarations and zero axioms
before the final search guard.

The earlier priority-stock and ordering-stock failures in Match.Value
were caused by trying unrelated membership prerequisites for Bool
equality. Rejecting candidates with missing arguments absent from every
remaining dictionary domain fixed the isolated replay ($B/match/prune.log)
and full suite without raising the 500,000 step budget.

## 2026-12-16 · Full-interface comparison and 158 installed modules

16ef8ac adds --all to Stock.lean. The 148-module chain-stock
run passed. all-148 through all-158 then compared Ord.Vector and
ten additions independently. All 64 public signatures matched and
the 12 OfNat bodies agreed exactly. A mismatched Init.Syntax reference
rejected the extra Vector exports. The initial 113-file probe continues
with the frozen checker from the preceding checkpoint.

auditwide7.log records 1,588 matching modules through 38 roots with
307,467 declarations checked uncached at eight domains. wide.log
continues. The diag experiment expands DecidableLT and indexes
class abbreviations under their base. It gets four Ord modules
through TransOrd but still fails on LawfulEqOrd, so it remains
outside the worktree. The main tree is the validated baseline.

## 2026-12-16 · Replay the complete installed Ord.Vector

2c19f54 passes @runtest. The reduced equality chain failed before
the change. SectionUniverses now checks 1,397 declarations and zero
axioms on one and eight domains. The source module itself checks
22,429 declarations including imports, four axioms and no errors.
Stock Lean replayed 22 declarations. The signature comparison first
caught two swapped universes in compareLex_map_map. Ordering inferred
levels using the open theorem signature corrected it. All 22 signatures
and both sets of five name registrations agree at one and eight domains.
Run test/stock.py with --full --shard 148/148 --jobs 8 for that file.

Under _build/mathlib436/real-6539a94, alias-stock passed 147/147 on
75ff5ba. chain-stock is the expanded 148-file suite on the new runner.
The probe.py scratch driver logs unmodified standalone source builds
in probe.log and probe-2c19f54. Of 260 files parsed with declarations,
147 were already in the suite. The other suite member is the empty
Lean/Meta/Tactic/Grind/SynthInstance. Probe successes still need
independent signature comparisons before inclusion in the suite.

auditwide6.log covers 1,503 modules, 33 roots and an uncached
eight-domain kernel replay of 298,611 declarations. wide.log continues.

## 2026-12-16 · Infer callback universes through local methods

a8a05b3 passes @runtest. The firstVal fixture failed on 75ff5ba.
Both receiver positions now pass stock kernel replay at one and
eight domains with 1,388 declarations and no axioms. Vector reaches
compareLex_flatMap_flatMap on line 104. Its Eq.trans application
is synthesized without a target while the outer eq_of_compare
projection is still learning the comparator.

## 2026-12-16 · Infer explicit types from dependent results

75ff5ba passes @runtest and stock replay of 1,384 declarations at
one and eight domains without axioms. Lean and LeanOx both reject
the ordinary definition used as a class in the negative test.
Vector reaches line 93. mono-stock passed 147/147 on 6fb755d.
alias-stock uses the frozen 75ff5ba runner. auditwide5.log records
1,366 equal modules, stock imports through 21 roots and an uncached
eight-domain check of 285,744 declarations.

## 2026-12-16 · Recover rewrite dictionaries

6fb755d passes @runtest. Both new Simplification rules failed on
their respective baselines. The combined fixture replays 1,240
declarations with no axioms on one and eight domains in stock Lean.
method-stock passed all 147 installed modules. mono-stock repeats
the suite with the rewrite changes. Both logs are under
_build/mathlib436/real-6539a94 alongside wide.log.

Init.Data.Ord.Vector now stops at ReflOrd on line 68. In the
scratch diag tree, following the result head of an abbreviation
in Application.is_class accepts that binder. Next infer the index
of Vector.compareLex inside inferInstanceAs from the result type.
The scratch change is outside this checkpoint.

## 2026-12-16 · Delegate methods through a wrapper

2cc4a54 passes @runtest and stock replay on one and eight domains.
SectionUniverses has 1,378 declarations, Simplification 1,218, both
without axioms. The original method fixture failed instance search
and the previous simplifier failed the transported premise. Vector
now reaches the LawfulBEqCmp equivalence on line 58. The projection
has an implicit BEq dictionary before its instance argument.

sort-stock passed all 147 files on 8e5c53f. method-stock uses a
frozen build with delegation before the explicit sort and premise
changes. auditwide4.log compares 1,274 modules and replays all 23
roots with stock Lean and 275,591 declarations with LeanOx.

## 2026-12-16 · Specialize section sorts per declaration

8e5c53f passes @runtest and stock replay of 1,356 declarations with
no axioms at one and eight domains. projected-stock passed all 147
installed modules before the change. sort-stock repeats that suite.
Vector line 52 now needs an implicit lambda in the method body and
must respect the named Array comparator before matching the goal.

Under _build/mathlib436/real-6539a94, auditwide3.log records 1,176
matching modules through 20 roots and an uncached eight-domain check
of 265,701 declarations. The 2,107-module comparison continues.

## 2026-12-16 · Keep incompatible implicit arguments open

b9dd2d6 reaches Init.Data.Ord.Vector line 52. The previous runner failed
on the new projection fixture. @runtest passed and stock Lean accepted
1,351 declarations with no axioms at one and eight domains. binder-stock
finished 147/147 before this change. projected-stock is the repeat.
A scratch experiment scanning applications passed to Pi domains
inferred n but still lacked the universe of Std.ReflCmp. That experiment
is outside the source tree.

In _build/mathlib436/real-6539a94, pairbench3.log compares 6,000
pair applications, 12 interleaved runs per version and domain count.
One-domain minimum and median wall time went from 340/365 to 330/350 ms.
On eight domains they went from 250/305 to 250/310 ms, with 750 ms
median user CPU for both and median RSS within 0.5 MB. Earlier runs
varied considerably under simultaneous Mathlib compilation.

auditwide.py checks the completed subset without changing the build.
auditwide2.log covers 1,099 modules through 22 maximal roots, including
all 964 reused modules. Continue monitoring wide.log for new failures.

## 2026-12-16 · Native implicit binders and focused show

7eb0271 passes @runtest. Stock Lean replay of SectionUniverses passed
with 1,335 declarations, zero axioms and one and eight domains. The
native parser now parses all 23 commands of Init.Data.Ord.Vector.
The first remaining error moved to line 46. The build cannot match
Array.compare_eq_compare_toList against a goal comparing vectors.
See vector/diaglog under _build/mathlib436/real-6539a94. The constraint
collector first chooses a vector and ignores the later valid projection.
The 147-module native suite is running separately in binder-stock.

## 2026-12-16 · All 964 modules and downstream complex proofs

ae4e86f adds MathlibComplex. In _build/mathlib436/real-6539a94 the
original runs finished. natlog has all 814, foreign.log all 404 package
modules, and more.log all 16 additional modules. joint949.log covers
the union. complete.py extended that audited stage into all964/ with
15 more modules. See complete.log for both proofs, stock imports and
uncached checks. The deprecated Mathlib.Data.Real.Basic wrapper warns
as expected. Its canonical replacement is Mathlib.Basic.Real.Basic.

expand.py uses all964/ as its base and wide/ for the 2,107-module run.
Follow wide.log and retain the independent trees. The active build
uses frozen natrunner and currentchecker, with six compiler jobs.
Changes to the separate native parser do not affect this IR run.

## 2026-12-16 · Combined Real, package and Complex dependency audit

In _build/mathlib436/real-6539a94, combined.py supersedes union.py.
It rejects duplicated successes, verifies dependency closure, compares
imports, declarations and IR, imports both trees with stock Lean and
runs the current checker. It records a stage manifest in joint/ for
an explicit --extend. The initial combined.log covers 836 of 964
modules. Rerun after natlog, foreign.log and more.log settle. The
current Complex run selects 16 of the 31 extra dependencies. Use
Mathlib.Data.Real.Basic, Mathlib.Basic.Complex.Basic and every name in
foreign as roots for the next extension to include the whole stage.
The joint tree links to the individual trees, so keep those intact.

## 2026-12-16 · Staged Mathlib comparisons

fc0f5a0 adds external stage reuse. All 14 stage tests and @runtest
passed. A four-module integration probe failed one branch, published
two audited successes and reused them after the repair. Changing the
widget file prevented reuse. Stage inputs include package flags, pinned
toolchain, installed library names and both widget trees. Changing the
compiler itself is allowed. For a fresh compiler test omit EXTEND.

In _build/mathlib436/real-6539a94, more.log starts with the 790-module
joint audit and then the new extension. more.py recorded 680 modules
from that audit in complex-base, using the previously supplied options
and existing widget inputs. The new Mathlib driver reused those 680
and scheduled 16 new modules from newroots in complex/. These modules
are needed for Mathlib.Basic.Complex.Basic and disjoint from the other
two live builds. Inspect natlog, foreign.log and more.log. union.py
currently covers only the first two runs. Include the third run's
additional successful modules in the next combined audit.

## 2026-12-16 · Installation queries and dependency coverage

81059e5 exposes --print-prefix and --print-libdir through Lean's own
shell options. test/ir_main.py passed with the frozen checked natrunner,
including both queries together, --run, diagnostics and client imports.
The reported paths are relative to the binary, independent of LEAN_PATH.

In _build/mathlib436/real-6539a94, wider.py finds the 13 maximal roots
covering all 404 dependencies outside Mathlib. foreign.py copied 285
successful dependencies from the Real comparison and started the other
119 in packages/. Inspect foreign.log and natlog. union.py takes only
completed modules from both runs and audits their combined imports
through a separate symlink tree. The first 711 matched in joint.log.
Use the existing checked binaries and rerun union.py as coverage grows.
The 933 modules in this union are a subset of the full 9,117.

## 2026-12-16 · Audit partial Mathlib builds automatically

95ec80a enables --audit-partial in make bootstrap-mathlib. @runtest
passed. A four-module integration probe compiled two modules, failed
one deliberately and skipped its dependent. The partial audit checked
66,152 declarations and the build still returned status 1.

In _build/mathlib436/real-6539a94, snapshot.py invokes the audit on
the successful modules from the ongoing checked compiler build. The
628-module snapshot matched 38,145 logical and 100,939 IR declarations.
Stock imports of 39 roots agreed and eight domains accepted 212,542
declarations uncached. See snapshot.log and rerun after natlog settles.

## 2026-12-16 · Checked compiler reaches Batteries.Data.Char

The checked frontend built Basic, AsciiCasing and the Char root.
audit5.log records the first 596 successes, with 34 maximal roots and
206,715 declarations accepted. Rerun audit5.py after natlog settles.
It uses currentchecker and both independent output trees in nat/.

## 2026-12-16 · Compare shared operands before reducing subtraction

06a2718 fixes Batteries.Data.Char.Basic. The old checked compiler fails
the new Work.denoteOffset case in LeanGrind at depth 8192.
The updated interpreter matches all 12 fixture declarations and the
stock client. The full Batteries module matches 110 logical and 36 IR
declarations, with 122,775 checked. @runtest passed.

In _build/mathlib436/real-6539a94, treeslog and audit4.log show 593
matching modules and stock imports of 33 maximal roots. The original
6539a94 checker predates the GoalUnsafe fix and fails on that declaration.
Use currentchecker instead. See current-audit for 206,546 declarations
accepted uncached on eight domains. nat.py continues on separate trees
from 593 successes. See natbuild and natlog for the checked compiler run.

## 2026-12-16 · Preserve unsafe nested alias boundaries

811f4da matches all 568 logical and 413 IR declarations of Aesop.Tree.Data
in an isolated interpreter retry. The ir-family fixture compares 67
declarations with Lean and replays 66,217 at one and eight domains.
The safe Hidden rejection still passes. Stock Lean generates ten nested
recursors in GoalUnsafe, none for ST.Ref or Nonempty.

In _build/mathlib436/real-6539a94, audit3.log confirms stock imports and
203,287 declarations checked across the 562-module subset. trees.py
continues from a clone of that subset with a rebuilt checked frontend.
Inspect treeslog for downstream failures. Do not count a separate
interpreter retry as a successful checked compiler build.

## 2026-12-16 · Resolve imported initializers by identity

55a3fe3 fixes the three Aesop frontend failures. The old suffix search
treated Aesop.Frontend.Extension.Init as linked Init and suppressed the
interpreted initializer. The Local.Init fixture, linker and @runtest pass.
In _build/mathlib436/real-6539a94, continue.py ran the checked frontend
on an independent copy of the two output trees. See retrylog. It added
17 matches to 545, with 29,970 logical and 92,932 IR declarations across
562 modules. Batteries.Data.Char.Basic and Aesop.Tree.Data still failed
on that revision, leaving 250 blocked. Keep the original trees intact.

## 2026-12-16 · Expose a symbolic sum one successor at a time

The 6539a94 run ended after 545 successes, five failures and 264 blocked
modules. In _build/mathlib436/real-6539a94 the audit.py script compared
all successful modules including ordered imports and IR, then imported
the 112 maximal roots together with stock Lean on both trees. The uncached
checker accepted 202,868 declarations. See complete-audit and build.log.

The new LeanGrind fixture reproduces the Char.ofNatAux bound from
Batteries. All 11 declarations and the stock client matched. @runtest
passed. The change fixes the original failures at lines 106, 145 and
151 of Batteries.Data.Char.Basic. The full file still fails at 163.
A trace in char/trace2 shows Nat.sub forcing thousands of predecessors
when comparing a linear arithmetic denotation with an addition.
The recursion budget is unchanged. Also investigate Aesop.Tree.Data's
Nonempty universe mismatch and the three declaredRuleSetsRef failures.
The original build trees are intact. Use separate directories for retries.

## 2026-12-16 · Check downstream arithmetic proofs

Selecting Mathlib.Data.Int.Basic as a bootstrap-mathlib root now exercises
MathlibInt.lean as both a stock client and a compiled example. On the
staged nat/ trees both execution engines matched both proof terms. The
uncached four-domain checker accepted 148,031 declarations including the
example. The integer reassociation uses propext and the natural number
cast proof has no axiom dependencies.

In the separate real-6539a94 run, importing the 30 maximal roots of
the first 166 completed modules tested all those modules together.
Stock Lean loaded both trees. The uncached kernel checked 142,539
declarations, and the module comparison matched 7,906 declarations
and 31,356 IR entries. This snapshot excludes the unfinished branches.

## 2026-12-16 · Compare completed branches after a source failure

With --compare, init_build.py now compares declarations and IR for
successful modules even if another branch failed. A three-module probe
first built both inputs and their common importer. After introducing a
type error in one input, the driver compared only the other input and
exited with failure. The stale importer stayed out of both comparisons.

The already running 6539a94 build predates this driver change. A separate
snapshot of its first 106 completed modules matched 4,170 logical and
19,440 IR declarations. The uncached Mathlib.Init check passed on four
domains. The full build remains the authoritative comparison.

## 2026-12-16 · Check wide constants after import

The ir-options oracle now compares direct UInt64 reads with evalConst
for an initialized value and an ordinary definition with the high bit
set. Both the interpreter and checked compiler matched stock Lean on
the two modules and all five declarations.

The independent Mathlib.Data.Real.Basic build uses the frozen 6539a94
runner in _build/mathlib436/real-6539a94. Its build.log captures compiler
output, comparisons, stock imports and the final uncached check in order.
A successful module line alone only establishes compiler output parity.

## 2026-12-16 · Unsafe higher-order fields in Batteries and Mathlib arithmetic

Both compilers reject the safe variant of the Hidden fixture. Their
diagnostics differ. The unsafe variant matched 22 declarations and passed
uncached checks on one and eight domains. Run `dune build @test/ir-family`.
The checked emitter also passed the ImportGraph.Widget.GoToModule stock
import test after the boxed scalar change.

The staged nat/ build in _build/mathlib436 first reached 179 of 185
modules. Retried Batteries.Data.MLList.Basic, the five dependent modules
and three widgets. The complete comparison matched 9,510 logical and
37,950 IR declarations, then a stock client imported both roots.
These figures combine runner revisions. To repeat from scratch use
`make bootstrap-mathlib MATHLIB=_build/mathlib436/src MATHLIB_PACKAGES=_build/mathlib436 MATHLIB_ROOTS=Mathlib.Data.Int.Basic AOT=1 JOBS=8`.
Keep the checkout outside _build for long-term use. Dune clean removes it.

## 2026-12-16 · Preserve boxed scalars across compiled module boundaries

Lean's widget registry persists pairs keyed by UInt64. Compiling the
hash as an immediate caused stock Lean to crash on import. Wide scalar
boxes now follow Lean's constructor layout in the interpreter and
checked emitter. The runtime oracle exchanges compacted word and float
lists in both directions, and Mathlib comparisons import every requested
root in stock Lean. Rebuild old outputs before using them as dependencies.

The fresh six-worker interpreter run in _build/mathlib436/box-init3
matched all 93 Mathlib.Init modules and the stock client. The standalone
IR oracle passed on one and eight domains. The later refactor shares
initializer publication between linked and dynamically loaded modules.

## 2026-12-16 · Mathlib source builds and same-module option initialization

Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and the packages pinned
in its manifest are under _build/mathlib436/src and _build/mathlib436.
Use MATHLIB and MATHLIB_PACKAGES respectively with make mathlib-headers
or bootstrap-mathlib. The earlier default-options comparison in init/
matched 3,798 logical and 18,417 IR declarations after retrying the
tactic analysis module and Mathlib.Init. The uncached kernel checked
137,219 declarations on eight domains. A stock client crashed importing
ImportGraph.Widget.GoToModule. The broader comparison in nat/ uses the
package flags. See nat.log for failures. Tests @runtest, @test/ir-options,
@test/ir-embedded and @test/bootstrap-headers passed.

## 2026-12-16 · Plan source builds with the OxCaml header parser

Build tools/check_headers.exe alongside tools/compare_modules.exe when
running the bootstrap scripts directly. Make builds both. The planner
and the compiler-stage verifier use the same scanner. Run
`dune build @test/bootstrap-headers` to compare all 2,591 source headers
and 11,378 ordered imports with the pinned Lean. See FASTER.md for timings.
The scanner retains the parser's stricter rejection of public meta import
all, which stock dependency discovery accepts but compilation rejects.
Error wording also differs.

Revalidated the second stage's 392,837 IR declarations. Rebuilt Init.Coe
and Init.Prelude with that compiler and matched 2,510 logical and 1,322
IR declarations. The previous full builds predate this scanner.

## 2026-12-16 · Compile directly with the linked Lean shell exports

Ir_compile invokes the compiler's exported shell operations. Source
imports see only LEAN_PATH. The runner links Lean and its dependencies
from -I. Removed the stock-built Front.lean shim and its Lake project.
The upstream shell returns exit status on rejection. Test drivers now
check that status directly. See FASTER.md for the small-file comparison.

Rechecked all 392,837 IR declarations in the 2,419-module second stage.
With PATH set to the null device for LeanOx, both shell generations
matched all 74 logical and 161 IR declarations each. The second
generation compiled LeanRoot. Stock clients and uncached checks passed.
The bootstrap harness still uses stock Lean for planning and comparison.
To retain a runnable shell, use the README instructions for make ir-shell.

For a fresh prelude comparison with the rebuilt compiler, run

```sh
opam exec --switch=5.4.0+ox -- dune build --profile release tools/compare_modules.exe
make ir-frontend
python3 -B test/init_build.py _build/ir_frontend.exe _build/prelude-stage3 8 Init.Prelude \
  --compiler-stage _build/bootstrap-lean-stage2 --compare _build/default/tools/compare_modules.exe \
  --client test/data/front/Init.Prelude.use.lean
```

The smoke run matched 2,352 logical and 1,232 IR declarations.
All 14 interpreter frontend fixtures matched. Checked AOT matched all
20 slean d549cbb5d kernel fixtures. The empty import test,
release runtest, AOT, embedded tools, shell, plugin and postponed Lake
code generation tests passed. Next separate dependency planning from
the stock executable and profile Init.Prelude elaboration.

## 2026-12-16 · Substitution and runtime reachability

Pair_memo replaces Term.Pairs with unboxed keys and nullable hits.
Array proof kernel medians improved 7% at one and 11% at eight workers
against b8e8c50. See FASTER.md for the smaller whole-replay effect.
Release runtest, checked AOT, embedded tools, the IR differential suite
and fresh Lean.Data.Trie replay passed. The Trie smoke run took 76.94 s
and 1.84 GB alongside tests. Do not use it for a speed comparison.

The census decoded 2,588 companions with no failures. Of 1,029 externs,
90 are open. From Lean.Elab.runFrontend and startup the static scan
reached 185,716 functions and only Dynlib.Symbol.runAsInit was open.
The isolated toolchain build log still records zero differences across
2,591 modules. It predates this change.

Next measure Ir_value.of_uint64. On this switch Z.of_int64_unsigned
masks a signed conversion with Z.logand. For 2.62 million mixed words
a scratch benchmark reduced 105 MB to 73 MB by converting nonnegative
words directly and representing negative bit patterns as a signed
immediate offset from 3 * 2^62 before one Z.add. Test boundary values
and whole replay before considering this in production.

## 2026-12-16 · Concurrent LeanChecker imports and compacted identities

A replay of Std.Data.HashMap failed loading Init/Syntax.olean.server
after a different task freed the public part. Ir_region now counts
readers at publication and lookup. The last release retires the path.
Ir_value.Region separates the serialized base used by pointers and GMP
from the mapping identity used by caches, views and CompactedRegion.save.
With two files saved under the same key, the old runner returned
(7, 8) twice. The new runner and stock Lean return (7, 8) and (7, 9).

The interpreter matched a successful ten-module stock HashMap replay.
The checked runner completed repeated ten-module replays and matched
all nine Lean.Data.Json lines. Stock leanchecker itself intermittently
exited on SIGSEGV on these larger groups. Use the two-module embedded
test and the deterministic read/read/free probe for regression coverage.
Release runtest, embedded tools, checked AOT and Lake CLI, cache and
codegen passed. The IR differential suite passed on rerun after one
interfaceQueries snapshot mismatch. Its cause is unconfirmed.

Profile fresh replay next. The pre-fix checked runner matched stock
on Init.Data.Nat.Basic, Init.Data.List.Basic, Std.Data.HashMap.Basic
and Lean.Data.Trie with --fresh. See GOAL.md for the Trie cost.

## 2026-12-16 · Embedded IR and LeanChecker replay

Explicit roots now find non-module .olean code in search order.
The kernel import path stays separate. Repeated quotDecl uses the
kernel's completed quotient flag. The checked runner validates dynamic
export bindings in the actual closure. Tests exercise an absent provider,
an unresolved call, a removed binding and redirection.

The isolated toolchain matches all 420,936 IR declarations. Interpreter
and checked AOT passed test/ir_embedded.py with installed and isolated
libraries. Run with the runner path and an optional library path.
Release runtest, IR AOT, embedded tools, Lake CLI, cache and codegen,
IR differential tests, module comparisons, linker tests, bootstrap
stage tests and reachability passed. See FASTER.md and scratch logs
in _build/bench/aot-multi/scalar/lake-run/profile/mix/trie/embedded.

The corrupt Nat.add test compares status and the failing declaration.
LeanOx checks the primitive body before the stock type mismatch.
Next measure larger LeanChecker replays. Reference revisions are
slean d549cbb5d (rebuilt) and Gruszka cba7bc4.

## 2026-12-16 · Checked AOT follows linked roots

The trie byte search was already compiled. Checked named selections
can now run LeanIR on its own closure. All linked bodies and their
direct and partial callee contracts are checked before installation.
Five pairs at eight domains gave .470 → .301 s median for LeanIR
startup. The full LakeMain control stayed within 4 ms. See FASTER.md
and _build/bench/aot-multi/scalar/lake-run/profile/mix/trie.

Release runtest, IR AOT, Lake CLI, cache and postponed codegen passed.
The rebuilt checked runner passed test/lake_codegen.py on installed
and _build/bootstrap-toolchain-isolated-3d7121d/ours IR without the
extra root. The selection tests check both roots separately and reject
stale or deleted selected bodies and changed callee interfaces.

Init, Std, LeanIR and LakeMain initialized independently. LeanChecker,
LeanExport and Leanc still fail root lookup. tools/ir_show --entries
confirmed their IR in public .olean files. Investigate those next.

## 2026-12-16 · Persistent byte-array prefixes

Byte_vector lets one child extend the buffer while concurrent branches
copy the visible prefix. The interpreter and generated code use the
same primitives. Eight domains appending 24k bytes each took 195 → 4 ms
median. Flat reads were within 2 ms on one and eight domains. See
FASTER.md for the allocation and retention limits.

Release runtest, IR AOT, Lake CLI, codegen and cache passed. The
byte-vector test also passed with LEANOX_MAX_DOMAINS=1. test/ir_eval.py
matched stock Lean on one and eight domains including branching pushes
and region round trips. Scratch runs are under
_build/bench/aot-multi/scalar/lake-run/profile/mix in finalvec.log,
probe/Probe/BuildBytes.lean and prim/{counts,callers}. Measure the
Trie.upsert search loop with the AOT emitter next.

## 2026-12-16 · Immutable closure captures and fresh IR frames

The interpreter and AOT emitter share immutable capture arrays. Saturated
calls gather captures and operands directly into fresh frames. Young
slots are initialized once, including on invalid operand paths before
raising. Large frames retain the runtime write barrier.

Against 56d5a6d the eight-domain closure median fell from 269 to 241 ms
with unchanged allocation. Lake linking varied. See FASTER.md and
_build/bench/aot-multi/scalar/lake-run/profile/mix for the measurements.
Next profile the 3.25 million primitive calls during Lake initialization.

Release runtest, IR AOT, Lake CLI, codegen, cache and test/ir_eval.py
passed. The Vermod comparison matched six Rust reports and 20 observations
with sibling main at 579018e. The scheduler demo returned 55.

## 2026-12-16 · Compact object identities and standalone import memory

Olean_decode folds the word address into the full pointer for the
object caches. A scratch build using just a right shift accepted the
new malformed scalar fixture. Both region versions now test rejection,
rooted decoding and metadata access after eager decoding. Standalone
full loads release mappings on the owning worker when no metadata
consumer needs the graph. See ARCHITECTURE.md for lifetime rules.

The current leanexport Init matched _build/bench/Init.ndjson byte for
byte. test/compare_olean matched all 59,979 declarations and all binder
lists using freshly generated bridge/Binders.lean output. The separate
uncached eight-domain Lean check accepted 212,552 declarations.
Release @runtest, test/olean.sh, ir_link_test and Lake CLI passed.
The IR census still has 90 open externs. See FASTER.md and
_build/bench/aot-multi/scalar/lake-run/profile/{phase.ml,import.ml,release,final,compare,tests-final}.
Next isolate the startup instruction mix. Predecoding with known
function names did not pay for itself in the probe.

## 2026-12-16 · Read public IR attributes without decoding constants

The public companion lookup and Ir.entries share Olean_decode.extensions.
An extension scan does not validate unrelated imports or constants. Full
kernel imports still use read_root. Checked the public name exports of
Init.Prelude and compared imports, exports and initializer lists across
the whole LakeMain closure against 909bf23 at one and eight domains.

Release @runtest, ir_link_test, test/ir_eval.py and the Lake CLI, cache
and codegen aliases passed. Stock Lake matched on 12 commands and 24
artifacts. Run python3 -B tools/bench_lake.py --incremental 8 BEFORE AFTER
for the TOML no-op, setup and comment edit workload. See FASTER.md and
_build/bench/aot-multi/scalar/lake-run/{metadata.ml,measure.py,res,repeat8,repeat1}.
Next profile serial initialization. The discarded callee experiment
saved little and the chosen change leaves all actions in place.

## 2026-12-16 · Per-domain alarms and UV liveness

`Std.Internal.UV.Loop.alive` closes the last UV gap on the pinned Mac.
The count spans pending socket and resolver requests, listeners, timers
and signals. Collection determines when abandoned handles release their
resources. A listener survives cancellation of an accept. Only the first
listen counts. See ARCHITECTURE.md for the ownership rules.

Replaced the shared alarm map with indexed heaps per producer. The
event domain visits a snapshot of nonempty heaps. Each key stays with
its original heap through cross-domain cancellation and reset. An
atomic sleep flag coalesces producer wakeups. See FASTER.md for batch,
short-wait and TCP comparisons against fe80320.

The TCP stress run uncovered a descriptor leak and a stranded event
loop above the select range. TCP and UDP now share one descriptor
owner. A poll fallback handles high descriptors. The release suite,
one- and eight-domain IR oracle and 4,096-call TCP stress run passed.
Run the native tests
with the release runtest alias and the stock comparisons with
`python3 test/ir_eval.py _build/default/tools/ir_run.exe`. Alarm tests
use a sorted reference and exercise cross-domain replacement after
the creating domains exit.

The census leaves 90 open calls, including 82 LLVM operations. Only
`Lean.Dynlib.Symbol.runAsInit` remains open in the frontend scan.
Without the optional libuv archive 98 remain open. The uncached Init
check passed on eight domains. Next compare Lake startup, setup-file
and one-edit rebuilds with slean's new measurements.

## 2026-12-16 · Unix signal subscriptions

All four signal operations now share one registry and one lazy pipe.
SIGWINCH tests cover concurrent callers, canceled and restored waits,
user resolution, buffered arrivals, collection and host ownership.
The GC test allocates 64 handles dynamically. A single top-level
allocation stayed reachable through repeated collections in a weak
reference probe. The host must serialize changes to signal dispositions.
Custom handlers cause EBUSY on first wait. Tested on macOS.

Release tests and the stock IR oracle passed at the final revision.
The census leaves 91 open externs, including 82 LLVM calls. The frontend
scan reaches only the unresolved plugin call. Without libuv, 99 remained
open and uncached Init passed on eight domains with 66,150 declarations.

The task cell reports whether a publisher won the race. Twelve interleaved
pairs of 20 million cells per domain with callbacks on half and repeated
fills on a quarter took 0.39/0.39 s minimum/median before and 0.39/0.395 s
after on one domain. Eight domains took 0.47/0.47 s both ways in the
quiet repeat. Peak RSS medians matched and allocations did not increase.
The first eight-domain comparison overlapped other work and varied more.
See _build/bench/aot-multi/scalar/sig/{bench.ml,bench.py,quiet,Alive.lean}.
Next implement Loop.alive using the stock lifetime observations in GOAL.md.

## 2026-12-16 · Compare standalone OCaml reports with Rust

Vermod `ddaa2a7` used its pinned LeanOx `58f7c42` bridge. Its test suite
passed. [Run the comparison](VERIFIED-MODULES.md#compare-reports-with-rust)
with `make compare-vermod` after building the Rust fixtures. All six
semantic reports matched and a changed theorem was diagnosed. The three
Dune libraries reproduced their generated files at one and eight requested
workers. All 20 policy observations agreed. Both kernels consume LeanOx
elaboration. Extend observation coverage to Scheduler next.

## 2026-12-16 · Unix process titles and worker retention

The two UV title calls share the environment setter's NUL check.
Stock interpreter and compiled runner probes agreed at one and eight
domains, including errors without argument setup. An isolated macOS
host that called uv_setup_args round-tripped ASCII, Unicode and empty
titles through the same stubs. Release, Lake, IR and verified module
tests passed. Census now lists 95 open externs. With LEANOX_UV=off,
103 stayed open and uncached Init passed on eight domains.

Dropped the oversized buffer reset experiment after interleaved
comparisons on one and eight domains. See FASTER.md. Next investigate
UV signal subscriptions. A stock Lean probe in
_build/bench/aot-multi/scalar/uv/SignalProbe.lean reproduced one-shot
and repeating SIGWINCH delivery, cancellation and stop in three runs.
## 2026-12-16 · Check scalar layouts once

A private unboxed layout describes the fields and scalar suffix of
a mapped constructor. The interpreter and both emitters now share
checked offset arithmetic. The frame probe exercises invalid IR,
extreme offsets and constructors with 0, 2, 254 and 255 fields.
Compiled Balancing allocated 4% fewer words across two comparisons.
See FASTER.md for variable map timings and the worker capacity sample.

Release tests, AOT, Lake CLI, cache and postponed codegen, IR profile,
link, census, reachability, stock interpreter and compiled probes on
one and eight domains, and verified modules passed. Dynamic initializer
execution remains open. The diagnostic Nbe build is isolated under
_build/bench/aot-multi/scalar/retention. No kernel changes in this commit.
## 2026-12-16 · Import the Vermod contracts and shared test driver

The source of truth is querygraph/vermod at 44e2d4c. See
[the OCaml adapter](VERIFIED-MODULES.md) for updates. Shared files
retain their paths so scheduler proof checks still use the same bytes.
The host receives calls without answers. Dune must depend explicitly
on the parity executable when Python launches it.

The clean verified-modules build passed all three requests, rejection
checks, 20 observations and the parallel demo. A fresh import reproduced
the lock. A modified source blocked checking and updating, and a wrong
expected result failed comparison. The Rust adapter is separate work.

## 2026-12-16 · Share the mapped leaf decoder

Inline the immediate test alone. The interpreter and generated code
reuse the same block reader, passing a mapped leaf's tag to the decoder.
The frame regression now covers a 129-bit mapped Nat. Release tests,
Lake checks, IR census and reachability, interpreted and compiled
stock comparisons and verified modules passed. FASTER.md records
the dropped full-inline trial, allocation samples and paired timings.

## 2026-12-16 · Link independent IR programs and run postponed codegen

`--root` uses the same parallel discovery queue as .olean loading.
An explicit root separates independent programs such as LakeMain
and LeanIR. For the checked frontend add `--root Lean` to LeanIR
to include all validated functions. The shell collects operands as
it scans options, including Lake's setup arguments after the source.

Release tests, IR probes, Lake CLI, cache and codegen comparisons,
verified modules and the stage-two shell bootstrap passed. Replayed
the new test on the installed and rebuilt toolchains. The sample
matches stock declarations and generated C. Compacted file layouts
can differ. The stock executable still seeds the shell and checks
the client. See FASTER.md for startup and uncached kernel costs.
Next inspect compacted field reads before changing representation.

## 2026-12-16 · Share expression reconstruction across substitution passes

The new child mapper carries depth as an argument. The direct and
delayed assignment passes share spine rebuilding. The OCaml probe
checks order, per-depth reuse and fresh caches. The Lean probe shares
a projection between a let value and a body under additional binders.

Release tests, Lake CLI and cache, AOT, profiles, both IR runners and
verified modules passed. All 2,588 companions decoded. Balancing saved
allocations across three pairs with mixed timing. See FASTER.md.
Next measure the remaining replacement cache costs.

## 2026-12-16 · Share the verified module contract with slean

Start with [VERIFIED-MODULES.md](VERIFIED-MODULES.md). The quota example
requires the two exact outcomes as well as the machine bound.
`make verified-modules` checks the same 20 examples by definitional
equality in Lean and through the OCaml public interface. slean-kcheck
87a233a53 accepted the LeanOx exports of both sources on one and eight
workers. Rust library generation and contract checking remain to port.

## 2026-12-16 · Defer the expression comparison table

`Ir_expr_compare` owns cached data, equality and both orders.
Only recursive pairs need a table. Keep the identity keys below
the root and the cache local to one comparison. The order checks
alpha equivalence once at the root before comparing fields.

Release tests, AOT boundary, profiling, Lake CLI and cache,
verified modules and both IR runners' stock comparisons passed.
The new stock probe covers shared terms, binders and metadata.
The OCaml test forces collisions, sharing and a long application
spine. All 2,588 companions decoded. Coverage is unchanged.

See FASTER.md for the interleaved measurements. Next profile cache
use in `Ir_expr.replace` and `for_each` before changing traversal.

## 2026-12-16 · Dispatch text and expression metadata directly

Profiled Balancing and Operations. Their next ten shared functions
had little weight on three other workloads, so keep the AOT selection.
Direct primitives cut allocated words by 8–9% on the list pair and
Balancing. See FASTER.md for timings and peak RSS.

`Ir_text` owns UTF-8 and byte-array operations, including the helpers
formerly in `Ir_runtime`. A mapped slice must decode its payload before
distinguishing strings and byte arrays. The frame test caught this and
now compares a mapped Unicode slice with the equivalent heap value.

Release build and tests, AOT boundary, profiling, Lake CLI and cache,
verified modules and both IR runners' stock comparisons passed.
All 2,588 companions decoded. Coverage remains 866 native or by family,
66 exported and 97 open. Next measure expression equality allocations.

## 2026-12-16 · Run source builds with the checked frontend

Use `make std-collections AOT=1 JOBS=2` for the 20-module pilot or
add `AOT=1` to a source bootstrap target. The default remains the
interpreter. Dune owns the generated directory. Consecutive builds
reuse units, while a default full build clears them. The standalone
executable from `make ir-frontend` survives.

One and two compiler processes passed the declaration, IR and client
comparisons. The two roots replayed on one and eight domains. See
FASTER.md for the timings and RSS sampling. Next inspect the shared
work of DTreeMap.Internal.Balancing and Operations.

## 2026-12-16 · Check escaped Lake targets and unknown facets

Added the numeric path and facet cases from slean 9a1ffe6ab to
`test/lake_cli.py`. Both runners matched the pinned Lake CLI on
12 commands and 24 artifacts with both the installed and isolated
rebuilt libraries. The quoted dot stays in one directory component for builds and archives. The unknown facet reports the
same failure as stock. Lake still invokes stock Lean for package builds.

## 2026-12-16 · Check generated code against its linked program

The compiled table belongs to one program. Before installing any
function, the runner checks every selected body and each unselected
callee's interface. Both engines charge the same fuel, including
immediate returns after a call. Rebuilding over a read-only executable
now uses a fresh file and rename.

Release tests, IR profiling, Lake CLI and cache, the rebuilt runner's
IR evaluation suite and `@test/aot/ir-aot` passed. The latter checks
five versus six steps, 32 calls on eight domains, changing a live
interpreted body, replacing it by an extern and changing compiled code.
All 235 Induction declarations matched. See FASTER.md for measurements.

## 2026-12-16 · Compile the common frontend functions

`make ir-frontend` builds `_build/ir_frontend.exe` for the pinned library.
The selection is the intersection of two instruction profiles. With
direct primitive resolution, median execution fell 25% on two list
proofs, 15% on HashMap.Basic and 17% on held-out Decide. All 125
declarations matched. See FASTER.md for the costs and measurements.

Release runtests, the compiled runner's IR comparison suite, shell
argument forwarding and `@test/aot/ir-aot` passed. The latter checks
the compiled/interpreted boundary and rejects a missing body before
generation. Rechecked the original generator modes on Sample.lean.
The experimental runner trusts names and charges fuel only for
interpreted work. Keep it separate from kernel replay.

## 2026-12-16 · Share process environment updates across IR domains

`Ir_environment` coordinates reads, writes and concurrent launches.
The new `osSetenv` and `osUnsetenv` probes cover Unicode, empty values,
overwrite, deletion, invalid inputs and child inheritance. A separate
128-call batch matched stock Lean byte for byte on one and eight domains.
Release runtests, IR profile, Lake CLI and cache, verified modules and
the IR evaluation suite passed. See FASTER.md for launch measurements.

All 2,588 companions decoded. Of 1,029 externs, 866 have native or family
implementations, 66 use exported Lean and 97 remain open. Only
`Lean.Dynlib.Symbol.runAsInit` remains open in the default frontend scan.

## 2026-12-16 · Keep direct frame stores and test the allocator

Removed both immediate-result forwarding experiments and the
optional-slot representation. See FASTER.md for counts and timings.
The exhaustive jump test now checks the frame allocator against the
same independent model. It passed with a 32k-word minor heap.

## 2026-12-16 · Check binder boundaries and metavariable keys

Pulled and rebuilt Gruszka 757d777 and slean-kcheck 488e74392.
Gruszka's binder_indices test passed. LeanOx's selector has two
valid binders, so truncation to either would accept an invalid term.
The new assignment probe exercises the three insertion paths in
slean 41b831fb4 with 96 keys. Keep the name hash confined to private
name tables. The shell test checks the shared frontend categories
without requiring native startup or interpreter timings.

## 2026-12-16 · Inline expression dispatch at bindings

The two busiest CPU symbols on the long list proofs were Ir_eval.run
and expr. Inline only the binding call site and keep tail calls in
tail position. Inlining the leaf reader as well lost instructions.
The diagnostic counts and interleaved runs are in FASTER.md. Both
full proofs matched before and after. Measure the use immediately
following a binding before attempting any further fusion.

## 2026-12-16 · Reuse the first closure target at each site

Ir_code stores one machine-local function cell per application site.
Ir_eval reads fresh captures on each call and uses a string-specific
table for all other names. Replacing entries on every miss hurt
alternating and rotating workloads. See FASTER.md for comparisons.
The frame test shares a closure between two machines with different
extern bindings. The Lean probe rotates functions and captures.

On slean's fast_kernel_own_terms, every typeclass request was OfNat.
All 24,004 cache trace lines matched stock Lean in order on eight
domains and both theorem bodies agreed. Only one lookup hit.
Next sample the work inside those searches with tracing disabled.

## 2026-12-16 · Separate timer freshness from scheduling latency

The eight-domain comparison observed an already completed third
promise on a short repeating timer. A preempted caller may see this
legitimately. Wait for the actual short tick and use a long period
after the immediate first tick to check that a fresh promise is
pending. The controlled clock now checks that exact third promise
and its deadline before racing stop with a detached callback.
The runtime timer code is unchanged.

## 2026-12-16 · Measure Lean frontend phases across fibers

Ir_profile implements Lean.profileit and displayCumulativeProfilingTimes.
The per-machine option cache skips repeated getter calls. Each worker
detaches its current frame at Await. The ir-profile oracle checks
nested timings, output order, redirection, thresholds and worker totals
against stock Lean on one and eight domains. The separate shell-only
blocked Task.get counter in slean c6dc5e614 remains outside this change.

The 1,500-element list proofs matched stock Lean. Typeclass inference
took 13 worker seconds. Next measure which class heads dominate and
how often the same goal recurs. See FASTER.md for the disabled path.

## 2026-12-16 · Gather resolved arguments into fresh frames

Ir_frame keeps arity checks and closure binding. A small C allocator
fills the caller-supplied slots before publishing the frame. Keep the
Ir.arg representation and the unit encoding in sync with this stub.
The new wide-frame test forces a collection with a young argument.
It passed with default and small minor heaps. Release runtest, the
verified modules, both Lake comparisons and the one/eight-domain IR
suite passed. See FASTER.md for the list and map comparisons. The
kernel additions took about 20 ms across both 1,500-element proofs.
Next address the missing Lean.profileit timings in Ir_os.

## 2026-12-16 · Compare bitvector evaluation and initializer failures

Reviewed slean through c6dc5e614 and rebuilt slean-kcheck. Gruszka
remained at bdaa3bd. The one/eight-domain IR comparison now evaluates
the same terms whose hashes it checks, plus division by zero and
shared operands. The plugin oracle checks that a second action never
runs after a failure. The linker test also checks that a failure
stops the next import. All three passed. The source fixture
fast_kernel_own_terms is a candidate for profiling, see GOAL.md.

## 2026-12-16 · Record swaps as reversible edits

Both swap primitives use Varray.swap. A swap reverses itself under
the family lock. An assignment restores the saved value. The update
helper shares the history bound and copy path. Keep both callbacks
inline. The compiled benchmark allocates 33.28 million words with
them and 38.48 million without. See FASTER.md for alternating runs.
The array tests read every saved version after mixed swaps and writes.
The IR test compares repeated insertion with stock Lean.

## 2026-12-16 · Classify runtime values by header

A constructor's identity word distinguishes it from an ordinary host
block. Check the wide exception before casting. The layout tests cover
host payloads and the 254/255 boundary across compaction. Release
runtest, both Lake comparisons and the one/eight-domain IR suite passed.
See FASTER.md for the paired map, compiler and import timings. For
the next experiment see Array.swap in lib/ir_primitive.ml and the
version reversal in lib/varray.ml.

## 2026-12-16 · Cross-read Lake dependency caches

Run the release Dune alias @test/lake-cache. It also runs under
@oracle and on compared source builds containing LakeMain. The two
drivers matched seven cache files and four package URL map cases.
Both use the installed Lean compiler for package jobs. See GOAL.md
for the upstream revisions and the memory scheduling question.

## 2026-12-16 · Preserve frozen array versions

Reproduced an out-of-bounds access on the original array after a
snapshot of its popped version. Frozen cells now record the full
extent. A single inlined callback brackets buffer operations and
releases the lock on decoding failure. The interface hides cell state.
Release runtest, the IR differential suite, Lake CLI and verified
modules passed. See FASTER.md for the allocation check and mixed
eight-domain timings. Import diagnostics point to tree insertion
as the next target for profiling.

## 2026-12-16 · Measure shared scoped extension traversal

Run make bench-lake-import JOBS=8. ImportBench reuses Lean's own
ScopedEnvExtension.addImportedFn on the imported arrays after
finalization. A control descriptor counts global entries and leaves
namespace grouping in place. The first profile found 71 scoped
controls among 214 callbacks. The control was small relative to
simp and instance registration. Measure DiscrTree.insertKeyValue
and the persistent maps used by both before optimizing the common loop.

## 2026-12-16 · Keep mapped constructors in direct primitive calls

Ir_eval uses Ir_value.leaf for direct primitives. The general extern
adapter still uses view. The frame regression pushes a mapped
constructor and string into a mapped empty array and checks physical
sharing for the constructor and host decoding for the string.
Release @runtest, @test/lake-cli and test/ir_eval.py passed. All
94 HashMap.Basic declarations matched in every measured build.

Against 470d3a5 the import probe fell from 3.029 to 2.867 s with
extensions. Allocated words fell from 621 to 563 million on one domain.
Cached Lake setup fell from 4.102 to 3.944 s, fresh from 4.764 to
4.565 s. See FASTER.md for minimums, medians and controls.

Run make bench-lake-import JOBS=8. Its separate callback profile
found the three largest costs in scoped extensions for simplification,
parsing and instances. Trace Lean/ScopedEnvExtension.lean next.
Each entry can depend on the accumulated state.

## 2026-12-16 · Index linked IR by direct entry references

Ir_index builds a read-only table in link order. The OxCaml non_float
bound on Ir.entry permits unboxed nullable slots. Tests cover the empty
index, both orders of duplicate loads and eight-domain shared decoding.
Release @runtest, @test/lake-cli, ir_link_test and ir_reach.py passed.
The latter reached 185,716 functions starting from the Lean startup
actions and runFrontend, with one open plugin initializer.

See FASTER.md for alternating pairs against e7c2f95. Eight-domain
median linking fell from .411 to .306 s, with a smaller overall
gain compiling Promise. HashMap was flat. Kept the full logical
reader. Run python3 -B tools/bench_lake.py 8 _build/default/tools/ir_run.exe
to compare stock, serial and parallel. Next isolate the extra time in
cached Lean lakefiles compared with TOML. Both fresh and cached paths
load the environment with extensions in Lake/Load/Lean/Elab.lean.

## 2026-12-16 · Run LakeMain on the evaluator

Run the release Dune alias @test/lake-cli for installed IR, or
python3 -B test/lake_cli.py _build/default/tools/ir_run.exe
_build/bootstrap-toolchain-isolated-3d7121d/ours for the isolated tree.
Compared source builds containing LakeMain now run this after clients.
Inspired by slean 98fae50df, the two-provider workspace matched
stock Lake on nine commands and 22 files including an archive.
A separate Lean project passed both directions of compiled configuration
reuse and invalidation. The Lake driver runs on LeanOx, while child
jobs still use the pinned Lean executable. Measure startup separately
from lakefile elaboration and child processes.

## 2026-12-16 · Compare compiler IR and rebuild the shell twice

The frozen d6c6830 stage in _build/bootstrap-lean-stage2 finished.
All 2,419 modules, 212,738 logical declarations, 288 example declarations,
19 stock clients and 43 uncached eight-domain checks passed. Keep both
stages intact. Separate --ir comparisons against stock and between
stages matched 392,837 decoded declarations each. New source builds
check companion IR before publishing a manifest and before selecting
a compiler. Proof checking still runs with IR disabled.

Run make bootstrap-shell STAGE1=_build/bootstrap-lean-stage2 JOBS=8.
The stock Front entry builds Run, which builds itself and then the
second shell builds LeanRoot. Both shells matched stock on 74 logical
and 161 IR declarations. All three clients and kernel checks passed.
Release tests, the mismatched and missing IR tests, Init.Prelude
and make verified-modules verified-scheduler passed.

Reviewed slean through 98fae50df and rebuilt slean-kcheck. Gruszka
remains at bdaa3bd. Next compare LakeMain CLI behavior with stock
Lake using _build/bootstrap-toolchain-isolated-3d7121d.

## 2026-12-16 · Rebuild and exercise the LeanOx shell

Run `make bootstrap-shell STAGE1=_build/bootstrap-clean-d6c6830 JOBS=8`
to compile Run.lean with the verified compiler IR, then compile
LeanRoot directly with that shell. The 74 and 2 declarations matched
stock Lean. Both clients agreed. Uncached checks covered 161,051
and 212,554 declarations with zero errors. This gate leaves the
compiler tree unchanged. The frozen second stage passed 2,393 matches
and continues independently.

The shell shares option spellings and parses grouped short flags.
Plugin loading goes through Lean's option handler and the existing
explicit IR bindings. Release @runtest, ir_main.py and ir_plugin.py
passed, including the partially consumed -r group, nested loading,
an initializer error and an absent binding. See FASTER.md for timing.

## 2026-12-16 · Closure calls in the interpreter

Resolved saturated closures fill the frame directly from the captured
list and the caller. Reuse the existing direct call path for ordinary
calls. The IR frame test covers cold and warm calls, operand permutation,
partial application, host overapplication, mismatched arity and fuel.
Release @runtest and test/ir_eval.py passed, including benchClosure
against stock Lean on one and eight domains.

The closure loop allocated 29% fewer words on one domain and took
23% less time by median paired ratio on eight. A randomized duplicate
baseline helped investigate direct recursion. No clear change for
ordinary calls or full HashMap compilation. See FASTER.md for the
controls and constant profile. After startup, lazy constants consumed
only .016% of Induction interpreter steps. Prioritize repeated work
when selecting AOT targets. The frozen second stage is still running
and passed 2,266 matches.

## 2026-12-16 · Measure startup from the linked IR

The evaluator and ir_reach share Ir.iter_initializers. The scan uses
actual actions and includes partial applications. Pass a module after
the worker count for startup alone. Add --constants to include every
lazy nullary definition. The Init comparison found 56 names at startup
and 22,862 with constants. Profile executed constants next. See FASTER.md
for timings and the comparison with slean 891f5ee26.

Release @runtest, ir_link_test, ir_reach.py, ir_plugin.py and ir_eval.py
passed. Eager frontend reports matched on one and eight domains. The
census decoded 2,588 companions without failures. Of 99 open externs,
only Lean.Dynlib.Symbol.runAsInit appears in the frontend graph.
The frozen second stage passed 2,040 matches and continues separately.

## 2026-12-16 · Functions in verified modules

The arrow converter supports OCaml callbacks and returned Lean
closures. Generic.foldPair and Generic.compose exercise both directions.
The Lean proof assumes pure total functions. Host exceptions propagate.
Dependent signatures fail before either output file is replaced.

Release @runtest and make verified-modules passed. Generic checked
1,271 declarations with zero axioms and emitted identical files on
one and eight domains. Access retained identical linked machine code
despite variable parallel timings. See FASTER.md for the repeat.
The frozen second stage continues past 1,935 matches.

## 2026-12-16 · Polymorphic verified exports

Lean type binders become OCaml type variables. Local extensible variant
constructors carry opaque values through generated code. The generic
client tests an exchange across two universes, a reference shared by
two leaves, an erased slot between data arguments and a polymorphic
constant. Quantified propositions are rejected. The JSON driver keeps
its concrete entry restriction.

Release @runtest and make verified-modules passed. Generic checked
1,267 declarations with zero axioms. Both generated files matched
across one and eight domains. Relative to the first prototype,
sharing converters within each call reduced the duplicate probe
from 568 to 440 bytes. Access stayed at 272 bytes per ticket.
See FASTER.md for the compiler and client measurements.

Pulled slean to 8d06f4ea0 and rebuilt slean-kcheck. Gruszka remained
at bdaa3bd. The frozen second stage continues past 1,874 matches.
It uses the original runner, independently of these binding tests.

## 2026-12-16 · Type parameters in verified OCaml modules

Entry_schema distinguishes declaration parameters, applications and
uniform references within a family. A module request shares reductions
for its closed entries. The generated module constructs closed codecs
once. The concrete API still rejects indexed and value-dependent types.
The new test covers two uses of Tree, a two-parameter record, a mutual
family, a large Nat and a rejected negative leaf. Steps also tests
unboxing a universe-polymorphic family at Nat.

Release @runtest and make verified-modules passed, including stock Lean
checks for Generic.lean and Inductive.lean. Generic checked 1,259
declarations with no axioms. One and eight domains emitted identical
files. The per-call prototype allocated 2,856 bytes per four operations,
the final code 992. Access stayed at 272 bytes per ticket. The isolated
compiler probe allocated 10.8% less than 6c94dd4. See FASTER.md.
The frozen second stage passed 1,696 matches and remains in progress.

## 2026-12-16 · Mutual families in verified modules

The generated Steps module crosses both ways between EvenSteps and
OddSteps. Stock Lean checked examples/Inductive.lean. LeanOx checked
1,310 declarations without axioms and required twoSteps. One and eight
domains emitted identical files. The linked OCaml test exercised depths
through 100. An indexed sibling fails generation and leaves previous
outputs intact. Release @runtest and make verified-modules passed.

The original family traversal allocated more on Access. Sharing closed
schemas within a generation request reduced allocation 14.4% versus
ad980bc in the isolated binding probe. Whole-compiler median wall time
was flat. See FASTER.md for the distinction. The frozen second stage
continues with 1,490 matching modules. General type parameters and
indices remain open at the OCaml boundary.

## 2026-12-16 · Recursive verified modules

Entry_schema now separates public type discovery from term lowering.
A self reference uses the enclosing variant's codec. The access example
checks both directions on finite rule trees. Stock Lean checked the
source, and LeanOx checked 1,265 declarations with zero axioms.
Release @runtest and make verified-modules passed. The original policy
and quota outputs matched byte for byte. Compiler timing and the
remaining uncertainty in eight-domain instruction counts are in FASTER.md.
The scheduler still explicitly trusts propext and Quot.sound.

Dropped the explicit-release slot experiment after allocation samples
showed less than 1% savings. The interpreter layout remains unchanged.
Second-stage submissions continued throughout, passing 1,291 modules.

## 2026-12-16 · Lean shell frontend options

`LeanOx.shell` passes frontend options to Lean 4.36's own processor.
`LeanOx.run` uses that same path, including the switch that forces
IR emission. The generated FFI configuration now holds the compiler
target. The old banner reported Darwin 25.2.0 on this host, while
the compiler was built for Darwin 24.6.0. Both one and eight domains
matched the stock banner. The expanded test/ir_main.py passed,
including importing the output with stock Lean and rejecting an
unsupported process limit. A separate eight-domain stdin probe
evaluated 21 * 2 and printed 42 on both runners. Release @runtest passed.

Pulled five slean commits through 3f8e6b57c and rebuilt slean-kcheck.
Gruszka remained at bdaa3bd. The frozen second stage continues in
`_build/bootstrap-lean-stage2` with over 1,000 matches.
Two scratch profiles in FASTER.md point to slot packing across ordinary
calls. The 79.8 million word gap is an estimate. The evaluator's layout
is unchanged.

## 2026-12-16 · Recursive frame tests and allocation profile

Kept fresh IR call frames. Both reuse variants sped up rotations but
neither cleared the eight-domain map comparison in FASTER.md. The
tests cover simultaneous parameter moves, arity, exact step budgets
and collection of the previous iteration's local during a non-tail
probe. Release @runtest, ir_frame_test and make verified-modules passed.
The isolated toolchain snapshot passed all seven checksum checks.

Second-stage submissions paused for measurements from 02:26:33 to
02:30:04, 02:30:45 to 02:37:03 and 02:37:39 to 02:43:43 local time.
The coordinator resumed and passed 825 matching modules. Leave it
running. Profile ordinary direct calls next.

## 2026-12-16 · Isolated first stage through the full toolchain

`_build/bootstrap-toolchain-isolated-3d7121d/run.sh` exited successfully.
It reused the 2,419 verified modules from d6c6830 and built another
172 with two workers in 1,678 seconds including pauses. Its manifest
matches the 2,591 installed module names. All 224,237 declarations and
proofs matched. The rebuilt compiler matched the ten examples (288
declarations). All 21 clients and 50 distinct uncached checks passed.
The run used 3d7121d binaries with the new queue. Preserve the frozen
snapshot and comparison manifest. The separate Lean second stage had
697 matches when its queue paused at 02:26:33 for the tail-call test.

## 2026-12-16 · Unix event polling options

Ir_poll enables cumulative idle measurement and SIGPROF masking for
Loop.configure. Release @runtest and test/ir_eval.py passed. The first
run missed all three reset windows under load. Only a missed deadline
now doubles the next trial's window. The test still fails immediately
for an on-time reset with an early firing. See FASTER.md for the local
callback and descriptor list measurements. ir_census decoded 2,588
companions without errors, with 864 native or family implementations,
66 exported definitions and 99 open.

The rebuilt toolchain matched all 288 declarations in the ten examples
and passed its clients. Its uncached checks are running. Benchmarking
paused new submissions from 02:18:44 to 02:19:41 and from 02:21:41 to
02:22:42 local time. Both queues resumed.

## 2026-12-16 · IR step boundaries and binding dispatch

Release ir_frame_test passed with the retained dispatcher. A nested
call mutates a cell. The test stops at every fuel boundary to verify
when the write happens. The separate loop over Let and Clear increased
instructions and paired time. See FASTER.md.

Both bootstrap coordinators resumed after a benchmark pause from
02:09:44 to 02:13:28 local time. The isolated comparison matched all
2,591 modules and 224,237 declarations. Examples and checks remain.

## 2026-12-16 · Run source programs through Lean's shell

The trusted IR runner accepts --entry NAME followed by literal argv.
See README.md for tools/Run.lean. The shell calls runMain with the
newly elaborated environment. A missing main cannot accidentally run
the linked LakeMain entry. Proof replay has no path into this runner.

Release @runtest, test/ir_main.py (eight stock --run comparisons),
test/ir_plugin.py, test/ir_eval.py and all fourteen test/front_end.py
fixtures (2,861 declarations) passed. The census decoded 2,588
companions without failures. 863 externs have native or family support,
66 have exported implementations and 100 remain open.

Updated and rebuilt slean-kcheck b5a345d3d and gruszka bdaa3bd.
Gruszka 0.3.6 packages the cache sizing measured in FASTER.md.
slean 29b85399e checks spent heartbeats and remaining native stack.
Our task-local budget already charges previous checks. Exhaustion
and Stack_overflow surface as kernel errors. The counters and stack
models differ. See FASTER.md for the new IR binding profile.

The isolated toolchain extension matched 172 of 172 modules. Its
remaining gates and the separate second-stage run are still pending.

## 2026-12-16 · Case dispatch measurements and regression coverage

Retained the linear interpreter after six alternating pairs. See
FASTER.md for the measured cost of direct branch tables. The frame
tests now check nonzero tags, gaps, duplicates, max_int, defaults,
missing branches and exact fuel use. Release @runtest, make
verified-modules and make verified-scheduler passed on the retained
code. The parallel example printed 10 26 19 => 55.

Both bootstrap coordinators resumed after the benchmark pause from
01:47:02 to 01:51:08 local time. Elapsed times include that pause.
The second stage had 194 matches and the toolchain extension had
111 at 01:53. Both runs are still in progress.

## 2026-12-16 · Verified module rejection tests

Extended test/verified_module.sh with two well-typed theorems that
cannot justify the requested interface. One uses the export only in
the proof of a reflexive equality. The other takes the desired integer
bound as a hypothesis. The release CLI rejected each with the expected
diagnostic and preserved both generated files byte for byte.

## 2026-12-16 · Clean Lean closure and longest-path scheduling

The frozen d6c6830 run exited successfully. All 2,419 module pairs
matched, including 212,738 declarations and their proofs. Its rebuilt
compiler matched the ten examples (288 declarations). All 19 stock
clients and 43 independent uncached checks passed. The three binary
digests still match. Preserve `_build/bootstrap-clean-d6c6830` while
the second stage uses it.

The second stage in `_build/bootstrap-lean-stage2` verified the first
stage and started from its IR. It uses the original frozen driver.
The separate `_build/bootstrap-toolchain-isolated-3d7121d` run uses
3d7121d binaries with this checkpoint's scheduler. It verified all 2,419
copied modules and started building Lake. Both have private snapshots,
a run.sh and a build.log. Neither comparison is complete.

Following slean d129492e0 crates/slean-build/src/dag.rs, the Python
coordinator now keeps ready work in a heap and sends only jobs with a
free worker to the executor. See FASTER.md for the trace replay and
live paired measurements. Release @runtest passed, including queue
ordering, failure, cycle and repeated-import cases. The smoke run
matched all 90 declarations across eight modules with installed Init.

## 2026-12-16 · Lean plugin initialization from linked IR

The Unix runner accepts repeated `--plugin-ir LIB SYMBOL MODULE`
bindings. Each build supplies a trusted pairing. The native library
and symbol must load, and the named module must have IR and an object
file on the search path. No native Lean pointer crosses into OxCaml.
An unbound symbol fails. The default census still counts runAsInit as
open because general native plugin loading remains unsupported.

The first prototype tracked recursion by domain. Lean tasks can yield,
so the final version reuses Ir_sync's recursive mutex, which identifies
the task when inside the pool. Imports and plugin loads use the same
once-only traversal. An initializer's IO error is catchable in Lean.
Like the emitted C, the traversal marks a module started before imports.

On macOS test/ir_plugin.py built one library with three initializers
and checked nested loading, a shared reference and error recovery
against stock Lean. Both 64 calls on eight domains and 64 tasks with
a suspending initializer ran each module once. Negative tests covered
missing, unknown and duplicate bindings. Release @runtest and the full
IR oracle passed. Linux and native-only plugins remain untested.

## 2026-12-16 · Unix dynamic libraries and process lifetime

Checked the pinned Lean.LoadDynlib and slean d129492e0
slean-frontend/src/cpp/dynlib.rs. Ir_dynlib loads globally and resolves
symbols. A symbol holds the library. Runtime.markPersistent and
Runtime.forget now retain the whole reachable graph for the process
lifetime, including a nested handle. Repeated calls retaining large
snapshots can increase memory in a long-running runner.

Release @runtest and test/ir_eval.py passed. The loader probe matched
stock Lean on macOS for 256 calls each on one and eight domains. A
separate library with a destructor confirmed that collection while a
symbol survived kept the handle open, collection after the symbol died
closed it and a forgotten wrapper retained its library until exit.
FASTER.md records the source compilation control. Linux remains untested.

The census found 862 native or family implementations, 66 exports and
101 open calls. From 39775 roots ir_reach visited 195233 functions.
Only Lean.Dynlib.Symbol.runAsInit remains open in this closure. A native
initializer returns a Lean IO result and may install native registrations.
Neither is represented by calling an arbitrary symbol and ignoring its
result. The interpreter still rejects that operation.

## 2026-12-16 · CPU, memory and interface records

Compared slean d129492e0 uv/sys.rs and uv/net_addr.rs with Lean 4.36.
The pinned libuv 1.52.1 already handles platform-specific CPU speeds,
memory constraints and network interface ordering. On this Mac a
stock probe returned different amounts for free and available memory.
LeanOx now uses the same archive for these six queries. No extra event
loop is started. The public record sizes and offsets were checked
against the local libuv 1.53 header. Linux remains untested.

Release @runtest and the IR oracle passed. The latter checks both
domain counts, including CPU time progression and a digest of every
interface field. A further 512 calls with a small minor heap gave the
same output at one and eight domains. See FASTER.md for the DNS control.
The full census decoded 2588 companions with zero failures. Of 1029 externs, 860 have a native or family implementation,
66 use Lean exports and 103 remain open. The same three Dynlib calls
are reachable. With LEANOX_UV=off the census returned to 109 open and
four domains checked all 96 declarations in test/data/demo.ndjson.

## 2026-12-16 · Native I/O promises and socket cancellation

The TCP control for c580a85 exposed a full collection during a wait
that only the event loop could satisfy. Ir_task now registers a weak
reference once both conditions hold. Lean has requested the result
task and the native owner has let go. The order is immaterial.
Ir_dropped owns the weak table and the idle-pool collection policy.
Watching every cancelled timer initially cost 111 ms versus 83 ms
for 4096 timers. The final version skips unobserved cancellations.

Ir_async.Read shares a ticketed read slot between TCP and UDP.
Reviewed slean 38b02f38d uv/tcp.rs and checked overlap, cancellation
and reuse against Lean 4.36.0. In particular, a caller retaining the
promise after cancelRecv still sees it pending. The old TCP adapter
filled it immediately. A detached callback cannot consume a later read.

Release @runtest, make verified-modules and test/ir_eval.py passed.
Repeated timer and TCP cancellation on one and eight domains passed.
FASTER.md records 21 pairs for the mixed timer batch and nine for TCP.
Ordinary dropped promises still depend on GC timing, and a watched
promise elsewhere can still trigger collection during a native wait.

## 2026-12-16 · Ordered alarms and repeating timers

72f0a3f raised Z.Overflow on a live UInt64 timeout and rebuilt the
entire future queue on each event-loop wake. Ir_loop now splits off
due deadlines. Only earlier alarms poke the nonblocking pipe. Ir_timer
pairs the active promise and key in one constructor under a per-timer
lock. As in slean's uv/timer.rs at 38b02f38d, zero-period repeaters use
a 1 ms period and a timer with no outstanding promise need not be kept
alive by the loop. LeanOx skips idle ticks arithmetically on demand.

Release @runtest and test/ir_eval.py passed. The clock functor exercises
stale callbacks without sleeping. Lean probes checked wide timeouts,
resume after missed ticks, reset, cancellation, and TCP and UDP traffic
on one and eight domains. See FASTER.md for the 8,192-timer queue
measurement (695 to 48 ms median), the small cases and socket controls.
The isolated bootstrap resumed on its original binaries.

## 2026-12-16 · Toolchain-specific compiler flags

Reviewed slean 38b02f38d's config.rs and slean-leanc. LeanOx captures
the installed 4.36.0 values, including leading spaces, at build time.
The IR oracle passed on one and eight domains for raw and expanded flags,
both link modes and paths with spaces. In _build/bench/resources/ffi,
Link.lean evaluated by LeanOx supplied arguments for the bundled clang.
Both modes linked hello.c. Static execution printed Lean ABI after a
Lean string allocation. The shared mode was only linked.

The census found 854 native or family implementations, 66 exports and
109 open externs. The same three Dynlib calls remain reachable. With
Lean absent from PATH the checker built and checked demo.ndjson. That
build lacks both CaDiCaL and flags, leaving 160 open. The isolated source
bootstrap is still running against its own frozen binaries.

## 2026-12-16 · Exercise optional returns in plain module generation

The full release suite still expected Policy.optional to fail after
c501ab1 added Option support. Its generated interface now participates
in bindings_test, where a 100-bit Nat must return as Some of the same
value. The previous-file check now uses an unsupported higher-order
argument and still checks duplicate names. Stock Lean accepts both
definitions.

## 2026-12-16 · Unix process resources and Windows database diagnostics

Compared slean 38b02f38d (`uv/system.rs`, `uv/sys.rs`, `io.rs`) with
stock Lean 4.36.0. Its bundled libuv normalizes Darwin peak RSS to KiB.
The process ID narrows to 32 bits, while priorities outside -20 through
19 must fail before narrowing. The release IR oracle passed at one and
eight domains. It compares all sixteen resource counters for monotonicity,
checks priority reads, a same-value write, missing processes and invalid
priorities, and compares both Windows database errors on Unix. Linux and
actual priority changes were not exercised.

The census decoded 2,588 companions with no failures. Of 1,029 externs
850 are native or handled by family, 66 are exports and 113 remain open.
From 39,775 roots the front end reaches only three missing dynamic library
operations. With LEANOX_CADICAL=off it reaches thirteen. A native plugin
needs a compatible runtime and initializer ABI, including object ownership
and library lifetime. Loading a symbol alone would leave those obligations
open.

## 2026-12-16 · Verified policy decisions

Require readerReviewDenied alongside the two editor cases. The OCaml
client checks all four role and lock combinations with zero and 2^100.
The contract suite accepts coverage through a predicate and rejects an
indirect axiom dependency and a bound on swapped arguments. Both clients and the
failure tests passed with `make verified-modules`. In a temporary copy,
granting readers access failed only readerReviewDenied and produced
neither file. The valid generated access.ml stayed byte-identical.

The saved IR index experiment was removed. See FASTER.md for the
comparison including initialization and execution.

## 2026-12-16 · Full toolchain comparison passed

The frozen 6f01d2a extension in _build/bootstrap-toolchain exited zero.
Its compared-library.json matches the exact set of 2,591 names under
the pinned Lean 4.36.0 library. The log reports zero differences on
224,237 library declarations and 288 example declarations. The script
ran all 21 stock clients, then 50 distinct uncached root checks with
four domains and zero errors. This was a staged build from 2,584
reused modules. It predates the latest runtime additions. Keep the
fresh isolated rebuild and the second-stage comparison separate.

## 2026-12-16 · UDP on the shared event loop

All fifteen UDP externs resolve. The release IR oracle passed at one
and eight domains. Probes include empty and oversized packets, loopback
multicast membership, cancellation with and without a retained promise,
IPv6 and rebinding. Stock Lean on macOS accepts a second bind, requiring
SO_REUSEPORT. Unverified areas include multicast delivery, nonlocal
networks and other platforms. Census 844 native + 66 exported leaves
119 open. The frontend reaches the same five.

Four alternating pairs on eight concurrent TCP probes before and after
the shared socket changes gave .451 / .578 → .343 / .471 s in execution,
1.900 / 2.135 → 1.990 / 2.260 s whole process, 712 / 713 → 712 / 715
peak MB, min / median. Identical 36,168 steps. Builds overlapped and
the timing spread exceeds the differences.

slean advanced 32 commits to 38b02f38d and slean-kcheck rebuilt
with --locked --release. Gruszka stayed at 3e395ad. The first scheduling
comparison following 3e5a66683 is in FASTER.md. Keep the current cap.
The toolchain build matched 2,591 modules, all ten examples and all 21
stock clients. Check the final uncached root checks and exit status
before recording the full pass. The clean Lean build continues.

## 2026-12-16 · Async DNS, random bytes and the Lake comparison

The release IR oracle passed at one and eight domains with forward
and reverse DNS and System.random. The separate queue grows to four
domains. A stress batch of 128 blockingQueries calls matched the pinned
Lean result at both domain counts (726,912 steps each). Inputs were
local. Unverified cases include IDNA conversion and resolver failures
outside the local machine. Census 829 native + 66 exported, 134 open.
Reachability remains three dynamic library calls and two Windows queries.

Three alternating pairs of eight concurrent TCP probes before and
after sharing address conversion gave min / median .441 / .461 →
.240 / .362 s, 711 / 715 → 716 / 722 MB peak. Each ran 36,168 steps.
Source builds overlapped and timings are too noisy to infer a speedup.

The bootstrap-lake session exited zero. All 165 new sources, 2,584
modules (224,183 declarations), ten examples (288 declarations), 20
stock clients and 45 independent four-domain root checks passed.
The extension in _build/bootstrap-toolchain started after those gates
and verified its 2,584 reused modules. It runs the frozen 6f01d2a
driver with the earlier runtime. The independent clean Lean build
continues. Check both logs before updating GOAL.md.

## 2026-12-15 · Fourteen more Unix system externs

Std.Internal.UV.System now shares the IO path operations. Ir_system
implements synchronous process, account, clock, environment and OS
queries. The release IR oracle passed on one and eight domains, including
an empty TMPDIR, repeated trailing slashes, TMP fallback, embedded equals
in an environment value and group IDs with high bits set. The census
decoded all 2,588 companions. 826 native + 66 exported leaves 137 open.
The frontend still reaches the same three Dynlib and two Windows calls.

Three alternating eight-domain map pairs on top of both source builds
reproduced all outputs and 97,695,042 steps. Run min / median seconds
.953 / 1.334 → .955 / 1.090, peak MB 911 / 938 → 905 / 911. Contention
dominates those timings. No speedup claim.

The Lake run matched all 224,183 declarations across 2,584 modules.
Its follow-on examples, clients and kernel checks have to pass before
the queued toolchain extension begins. That extension uses the frozen
6f01d2a driver and binaries, independently of these runtime changes.

## 2026-12-15 · Account for the complete installed module inventory

bootstrap-toolchain extends bootstrap-lake with five roots. Lean's
header parser finds exactly the 2,591 installed .olean names, including
three legacy programs that have no separate IR. Both reuse and recording
check the output layout against the source header. Ten stage tests passed.

The pilot under _build/bench/toolchain-pilot used installed dependencies.
It first lacked LeanExport/Parse and Lake.olean in its partial search
tree. After supplying both, all seven additional modules matched stock
Lean including 54 declarations. All five roots checked uncached with
four domains. Stock Lean imported both generated LeanCheckers and replayed
the LeanRoot example from _build/bootstrap-lean. A separate init_build.py
run compared Leanc and LeanIR with 25 declarations. This still leaves
the complete bootstrap-toolchain source comparison to run after the Lake
stage. Keep the clean Lean rebuild and its second stage independent.

## 2026-12-15 · Optional values in verified modules

The library boundary derives OCaml option codecs in both directions.
Access proves the full role and lock policy for arbitrary optional
tickets. The client exercises all four states with absent, zero and
100-bit tickets and rejects a negative payload. make verified-modules
passed, including stock Lean, the scheduler and the newly included
contract rejection and output preservation tests at test/verified_module.sh.

The preceding release suite passed, with the late empty-tree frontend
check run separately. All 20 slean kernel comparisons passed at e2c976ddb.
Two closure-dispatch pilots increased frontend memory (FASTER.md).
Keep the typed loop. The Lake extension and clean Lean rebuild are
still running. Check their logs before recording completion.

## 2026-12-15 · Isolate frontend imports and start the Lake comparison

slean fast-forwarded aae365118 → e2c976ddb and slean-kcheck rebuilt
with --release --locked. Gruszka stayed at 3e395ad. The new Front
driver gets its import path explicitly, independently of compiler IR.
An empty tree rejected Init. The isolated second-stage pilot with the
new jump code matched all 2,372 declarations in the same three modules.
The eight bootstrap stage tests passed. The release suite and 20
slean cases are still in progress.

`make bootstrap-lake JOBS=4 EXTEND=_build/bootstrap-lean` adds the
separate source tree under src/lean/lake. The TOML and CLI client
passed on installed Lean. The ongoing 165-module extension started
before import isolation and has private copies of the tools in
`_build/bootstrap-lake`. Check build.log for results. The independent
clean 2,419-module run is also still in progress.

## 2026-12-15 · Resolve IR jumps to simultaneous frame moves

Ir_moves schedules last reads before writes, then rotates remaining
cycles with swaps. The interpreter now carries just the plan and the
shared destination code. The frame test and all 35,415 assignments
through arity five passed, plus a 100,000-slot chain and cycle. Six
alternating pairs after warmup reproduced map results and steps and
all 94 HashMap.Basic declarations. See FASTER.md for timing, memory
and allocation. Keep the typed frame. A generic array version retained
float dispatch in the execution loop.

The source coordinators paused new submissions during the quiet runs
and resumed at 23:29:35. Their totals and individual times across the
pause include that wait. Treat them as correctness runs. The broad
release and oracle suites were running at this checkpoint.

## 2026-12-15 · Separate compiler inputs from fresh library builds

Started the full clean comparison at d6c6830 with eight jobs, stable
copies of the three executables, SHA-256 sums and the expanded Make
recipe under `_build/bootstrap-clean-d6c6830`. Check its live process
and build.log before starting another. Still in progress at this point.

`bootstrap-lean-stage2` validates the complete compiler stage, then
rebuilds all sources without --extend. Seven stage tests passed.
With the earlier full stage as compiler, Init.Prelude, Init.Grind.ToInt
and Lean.Server.Test.Refs matched on 2,372 declarations. See GOAL.md
for the full second-stage command after the fresh run passes.

## 2026-12-15 · Reach Lean and compile examples with the rebuilt frontend IR

`make bootstrap-lean JOBS=8 EXTEND=_build/bootstrap-meta` adds 178
modules. The staged run reused 2,241 pairs and compared all 2,419
pairs, 10,523 direct imports and 212,738 declarations. The library
stage used the pinned frontend on the OxCaml runtime. A separate
replay from its manifest passed all 19 clients and 43 uncached
eight-domain checks. The new client found nextWorker in the compiler
IR and used its axiom-free proof. All 14 regular fixtures passed.

After comparison, the driver now links the rebuilt IR and the pinned
Front.compile shim to compile the examples. Tested that step separately
on the completed tree. All 288 declarations, ten clients and ten
eight-domain example checks passed again. A clean full build and a
full library rebuild with the new IR remain to do.

A Dune relink interrupted the first SAT example. Renaming a running
interpreter reproduced the missing file. IO.appPath now snapshots the
path at startup. The synchronized rename test and the 250 ms SAT
reproduction passed. A fresh executable moved after 10 ms was killed
by signal 9 on one run. A warm launch passed at that timing. Keep
long-running builds on a stable executable. The release and oracle
suites passed before the final ENOENT fallback, then the IR suite,
SAT reproduction and verified libraries passed with the fallback.

## 2026-12-15 · Generate verified OxCaml libraries with Dune

Run `make verified-modules` for the policy and scheduler clients.
`--verified-module` requires named theorem statements to cover the
exports through their definitions. The proof and executable dependency
walk rejects unlisted axioms. The scheduler explicitly accepts propext
and Quot.sound. `--int-bound` checks a universal Nat.le bound against
one input before offering OCaml ints. Review the actual properties.
The translation and host remain trusted.

The generated .mli shares its signature with the sealed implementation.
Nonrecursive records and sum types work across the boundary. Access
round-trips a request and a 100-bit ticket. Quota covers max_int and
negative rejection. A changed implementation, unrelated statement,
missing proof, axiom and partial bound failed without altering the
previous pair. One and eight domains emitted identical files.
The previous and new scheduler plans had identical raw text sections
under ocamlopt (otool -t), with 7,015 bytes of __TEXT and 3,208 of
__DATA each. The release runtest and oracle suites passed. The earlier
conversion checkpoint also passed all 20 slean fixtures.

## 2026-12-15 · Unfold wrappers before forcing closed Nat operations

Adapted slean 6459bbbda at aae365118. Store classifies successor and
binary operations once. Conversion can inspect the head without forcing
operands. Wrapped.lean checks both orientations, successor and a control
that must compute. The allocation regression and all 232 serial baseline
versus parallel export comparisons passed. See FASTER.md for the paired
runs. The broader release and fixture reruns were still running at this
checkpoint.

Regenerated the scheduler demo's Plan with both kernel checks. It matched
Dune's output byte for byte and the executable printed `10 26 19 => 55`.

## 2026-12-15 · Compare Lean.Meta and rewrite under binders

Ran make bootstrap-meta JOBS=8 EXTEND=_build/bootstrap-elab. The
2,232 earlier pairs kept their recorded digests. Nine new modules
matched in 72 s. Across 2,241 pairs the comparator checked 9,789
imports and 201,241 full declarations. All 286 declarations in nine
examples agreed. The 18 stock clients matched, and all 39 roots
passed uncached replay on eight domains.

LeanMeta uses viewSubexpr and replaceSubexpr to turn the projection
of the outer variable into its successor. An imported client checks
four applications by definitional equality. The library comparison
used a5acc01. Replay used the pending natural arithmetic change.
Lean.Compiler adds another 98 modules.

## 2026-12-15 · One scheduler source for the OxCaml demo and Lean.Elab

With 303a2f4, ran make bootstrap-elab JOBS=8 with
EXTEND=_build/bootstrap-all-tactics. The 2,178 earlier pairs kept
their digests. The 54 new modules matched in 385 s on eight processes
while other tests ran. Across the 2,232 pairs, all 9,700 direct
imports and 200,593 full declarations matched. The eight examples
matched on 285 declarations, all 17 stock clients agreed and all
37 roots passed uncached checks on eight domains.

The bootstrap now accepts example paths so it can compile the same
proofs/Scheduler.lean that generates Plan for the demo. Stock Lean
imports both versions and proves that each live index has a unique
owner. The demo prints 10 26 19 => 55. The separate comparison using
installed imports also matched all twelve scheduler declarations.
The previous 19 build plans are unchanged.

The release tests and oracle suite passed, including the comparison
of 10,642 counts and ranges. The twenty slean source fixtures passed
again on the final runtime at bd489c740. Next, Lean.Meta adds nine
modules. Lean.Compiler adds another 98.

## 2026-12-15 · Share each lock retry and publish task outcomes atomically

Ir_task_cell unifies a waiting or running task's callbacks with its
final outcome in one atomic state. The first publication wins. The
race test passed 24 rounds of 4,096 cells with eight observers per
cell, competing publishers and concurrent startup. Ir_sync now owns
the Lean synchronization primitives. Ir_monitor accepts a cell
implementation so tests can suspend and resume callers explicitly.

An exclusive release needs only one pending retry, even if another
caller acquires and releases the lock before the selected waiter
resumes. An abandoned retry wakes its peers. The deterministic tests
also cover losing the lock race and notifications before suspension.
The IR oracle matched 351 calls with Lean on one and eight domains.

FASTER.md records the failed one-wakeup-per-unlock experiment,
the mixed workload that prompted the atomic cell and the final
alternating runs. Eight-caller medians improved from 1.308 to .572 s
under repeated contention and 1.377 to 1.177 s on mixed tasks. The
nested tree benchmark was flat. These are task execution times.

## 2026-12-15 · Compare the Lean.Elab.Tactic umbrella

The new bootstrap-all-tactics target builds from source by default.
EXTEND=_build/bootstrap-grind reuses a previously compared library.
Only closed subsets of the planned graph qualify. The driver checks
both trees against the pinned sources and the recorded digests.
Examples and clients always run again. Five manifest tests passed.
In a separate two-stage build, extended Init.Prelude with
Init.Data.OfScientific.Basic and compared all 2,363 declarations.

For the large run, compared both existing Grind trees again to
seed the manifest. At 2597df1 built another 164 modules in 415 s
with eight processes. The 2,014 earlier digests stayed identical.
All 9,455 imports and 197,671 full declarations matched across
2,178 pairs. The seven examples matched on 273 declarations and all
16 stock clients agreed. The new cache proofs use no axioms. All
28 library roots and seven examples passed uncached kernel checks
on eight domains. The Lean.Elab root adds another 54 modules.

## 2026-12-15 · Compare channel shutdown and cancellation with Lean

Fast-forwarded slean from 4586985d4 to bd489c740 and rebuilt
slean-kcheck with the lockfile. Gruszka stayed at 3e395ad. Reviewed
the channel and cancellation ports in aeedf886c and 714208fc0.
The new probe runs Lean's definitions through our existing task,
promise and lock primitives. It distinguishes a blocked send to
a full buffer from a rendezvous after close. A second test cancels
a subtree and waits for a descendant before cancelling the root.

The IR suite matched all 344 calls on one and eight domains.
The twenty slean source fixtures still match the pinned Lean.

## 2026-12-15 · Verify bit-vector hashes and large-literal proofs

Pulled slean from 46b98a4fb to 4586985d4 and rebuilt slean-kcheck
with the lockfile. Gruszka stayed at 3e395ad. The computed field
ports in 820b48927 and the library build switch in bb2ec838c
suggested two tests. LeanOx uses the existing Lean definitions.
The hash probe covers all BVExpr constructors and both operator
families on one and eight domains. The omega example proves bounds
for a 128-bit offset split at 2^64. Stock Lean imports the proof
and uses it to construct two finite values. We compare proof terms
and results, without requiring the bignums to share storage identically.

Recompiled the six examples with 213c20f against both staged Grind
trees. All 265 declarations and 15 stock clients agreed. Replayed
the 27 library roots and six examples uncached on eight domains with
zero errors. The release test and oracle suites passed, including
eleven frontend comparisons. All twenty slean source fixtures matched.

## 2026-12-15 · One IR index for ownership and decoding

Ir_decl contains the immutable syntax and decoder. Ir loads companions,
shares one decoder per image and hides the atomic publication of bodies
behind Ir.decode. Removed the second owner table and the program-wide
decoded table and mutex. The linker and tools now share directory
discovery. The runtime and code generators share the callee traversal.

Compared against f0cae08 with the pinned library. The serialized module
orders, imports, exports, initializers, declaration names and selected
owners matched byte for byte across 2,588 modules, 420,770 selected
declarations and 211 exported symbols. Census and reach reports matched,
as did the 11,660-function frontend AOT listing and generated frameCalls
units. The shared reader test passed 25 times at limits 1, 2, 3, 8 and 10.

The old ir_show --entries failed on Init/Prelude.ir, .olean.server and
.olean.private because it omitted earlier parts. The inspector now uses
the reader's checked images. Scanned 12,940 parts with 158,011 extension
entries and checked every declaration count against the index. A search
directory ending in a separator now preserves the first letter of the
module name.

FASTER.md has the paired runs and the discarded frame experiment.
Median eight-domain link time fell from .543 to .411 s. The full
HashMap.Basic wall time improved in all six pairs. Uncached checks
of Lean on eight domains and Init on one stayed near parity.

## 2026-12-15 · Compare both frontends through Grind

Extended the verified BVDecide build by 90 modules with f0cae08.
Checked the pinned sources and copied artifacts on both sides before
reuse. The extension took 501 s on eight processes with other work
running. The planned imports, compiled headers, public and full
declarations including proof terms matched for all 2,014 module pairs
and 192,040 full declarations.

The six example pairs agreed on 262 declarations. All 14 stock Lean
clients matched. The new one uses three imported grind proofs and
reports only propext, Classical.choice and Quot.sound for each.
All 27 library roots and six examples replayed without errors on eight
domains with caching off. LeanGrind reached 181,747 declarations.

Run `make bootstrap-grind JOBS=8` for the full stage. The complete
Lean.Elab.Tactic root adds another 164 modules.

## 2026-12-15 · Match the source bootstrap through BVDecide

Extended the existing 1,728-module comparison by 196 modules on
eight processes. The first pass took 859 s with concurrent work.
After 888ecfc rebuilt Cutsat.Types and all 24 dependents on both
frontends in 496 s. Reused the other 1,899 modules after checking
their inputs and artifacts. This was a staged build. The last
worker wakeup adjustment was tested separately in the release suite.

The import plan, headers and ordered declarations including theorem
proofs matched across 1,924 module pairs and 188,236 declarations.
All five compiled examples matched on 256 declarations. Stock Lean
ran 13 clients against both trees. All 26 generated library roots and
five examples replayed uncached on eight domains with zero errors.
The Sat client reports a generated native verification axiom for
each bit-vector theorem on both builds. Proof checking kept IR off.

Run `make bootstrap-bvdecide JOBS=8` for the full stage. Next add
Lean.Elab.Tactic.Grind, another 90 modules on this toolchain.

## 2026-12-15 · Resume a suspended task directly on its worker

Ir_task_pool owns the shared queue, the private queues and the
sleepers. Ir_task supplies the handler for fresh work. A continuation
has that handler already. One outstanding count protects idle detection
and a fresh wakeup can pass to another sleeper before resumption.

The original runner crashed twice on batches of 21 depth-eight
task trees. The version that only removed the extra handler finished
twelve such batches. The retained pool finished 48 in separate
processes, all 1,008 answers equal to 6,561. This narrows the fault
without establishing its cause. The oracle now compares a batch with
stock Lean. The previously failing DTreeMap.Internal.Balancing also
matched on all 356 declarations and replayed without errors.

Repeated the budget and domain test 30 times at each of five domain
limits (1, 2, 3, 8 and 10). Release tests and oracles passed, including
all nine frontend proof comparisons. See FASTER.md for the paired runs.

## 2026-12-15 · Check cross-width arithmetic from the slean review

Pulled slean 425d51c3d to 46b98a4fb and rebuilt slean-kcheck
with the lockfile. Gruszka stayed at 3e395ad. The changes in
9e44a75f5 made word remainders by naturals, machine-width powers,
Nat.blt and Rat.ofScientific useful comparison cases. LeanOx executes
the pinned definitions already. Kept one oracle covering zero,
divisors above each word width, signed and unsigned wraparound and
both exponent signs. All six inputs matched on one and eight domains
and all twenty slean kernel fixtures agreed with Lean.

## 2026-12-15 · Restore nested mutual declarations in Lean's order

The first 1,924-module comparison found one discrepancy at private
declaration 218 of Lean.Meta.Tactic.Grind.Arith.Cutsat.Types.
The names EqCnstr.rec and LeCnstrProof.ofDiseqSplit share ten low hash
bits. Checked the restoration sequence against Lean 611c117bf in
src/kernel/inductive.cpp and slean 425d51c3d. Kept constructors
grouped by family and replaced a repeated indexed list traversal with
a linear pairing of the declarations and cases.

All 748 declarations of the rebuilt module agreed. The smaller
LeanDeclaration regression fails at declaration 22 on ad35ea2 and
matches all 112 declarations with the corrected bridge. Stock Lean
imports both outputs and checks the two recursors and the auxiliary
one for List Step. The rebuild of all 24 dependents is in progress.

## 2026-12-15 · Batch import discovery and verify the schedule

The pinned Lean parser now processes groups of source headers.
All 10,523 direct import names agreed with the per-file scan across
2,419 modules. FASTER.md records four alternating full scans.
The comparator also rejected a missing meta import on one and eight
domains and checked all 1,728 previous module pairs.

An initial collection run hit SIGBUS while starting a worker job for
DTreeMap.Internal.Balancing. Rebuilding it alone matched all 356
declarations. The subsequent four-process run matched all 20 modules
and 3,183 declarations. Both roots passed independent checks. The
driver now distinguishes process and output failures from differences
and rejects stale output. A separate nested-task stress test also
exposed failures in the original runner.

## 2026-12-15 · Recheck the two input formats against Rust

Six rotating rounds on eight workers with LeanOx 281ee2d, slean
425d51c3d and Gruszka 3e395ad. Median times on installed Lean
modules were 2.315 s for LeanOx and 3.340 s for slean. On the same
raw Init export they took 1.530 s and .700 s, with Gruszka at .580 s.
See FASTER.md for the counts, memory, instructions and commands.
The verified scheduler example still prints `10 26 19 => 55`.

## 2026-12-15 · Meet earlier abbreviation applications in lazy delta reduction

Reviewed the 30 slean changes up to 425d51c3d and rebuilt its release
checker. Gruszka remains at 3e395ad. Applied the idea from 7319dd97f
to our own bounded comparison history. A typed chain of 256 aliases
now takes eight steps in either direction, down from 264 against
7258ad5. Distinct arguments still fail on one and eight domains.
The original CFSG workload remains unmeasured here.

All 232 small export results and diagnostics agreed across the old
one-domain and new eight-domain builds. Release tests and the oracle
passed. Whole-library times stayed close. FASTER.md records them and
the paired ratios now printed by tools/ab.sh, inspired by ac7096c4b.

## 2026-12-15 · Compare parallel elaboration and tactics

The e97b399 evaluator built the next 15 modules in 115 s on eight
processes after revalidating the 1,713 earlier pairs. Both views
matched across 1,728 modules and 174,452 full declarations. All 25
generated library roots and four compiled examples passed uncached on
eight domains. Twelve subsequent stock clients agreed on both trees.
The new example matched 38 declarations and reaches 127,685 including
dependencies. All nine regular frontend fixtures matched too.
Rebuild with `make bootstrap-tactics JOBS=8`.

A 12 s sample at 2 ms intervals during `Lean.Elab.Tactic.Induction`
put 1,068 top-of-stack samples in `Ir_eval.run`, 692 in `expr`, 362
in `caml_modify` and 182 in `Ir_frame.gather`. Keep measuring whole
modules when changing dispatch.

## 2026-12-15 · Resolve IR once and build constructors directly

Moved instruction resolution and frame numbering into `Ir_code`.
The OxCaml evaluator passes a frame directly through the instruction
loop. Constructors read the frame into their final slots. FASTER.md
records the two intermediate experiments, the final alternating
one- and eight-domain results and allocations against f442bc5.
The eight-domain HashMap.Basic median fell from 4.915 to 4.568 s
after startup. All 94 declarations agreed after every run.

Lean permits 255 object fields and the mixed-block header can
describe 254. Wide blocks now keep their raw suffix behind a final
pointer. Tests cover both layouts under compaction, including
identity, and exact fuel at a clear. A generated 255-field Lean
structure with a trailing UInt64 produced 378 at input 41 with
stock Lean, the interpreter and `ir_aot --values`. The release
tests and oracle passed, including that structure on one and
eight domains.

## 2026-12-15 · Structures and deriving

At f442bc5, revalidated the sources and artifact copies for 1,696
pairs, then built all 17 additional modules in 116 s on eight processes.
Ordered public and full comparisons agreed on 1,713 modules and 173,553
full declarations. The new assignment example matched 91 declarations,
including the derived instances. All three examples matched 159 in total.
Eleven stock clients agreed against the two trees. The 17 generated roots
and three examples passed uncached on eight domains. The assignment
example reaches 119,866 declarations. `make bootstrap-deriving JOBS=8`
rebuilds this comparison from source.

## 2026-12-15 · Compile declarations and import a mutual recursion example

The e65f35f runner extended the staged Omega comparison after verifying
the prior 1,595 pairs against their source and artifact trees. All 101
new modules through `Lean.Elab.Declaration` matched in 436 s on eight
processes. Both views of all 1,696 modules agreed on 172,908 full
declarations. Fifteen library roots passed uncached on eight domains.
The Declaration root reaches 114,627 declarations.

`make bootstrap-declaration JOBS=8` rebuilds from source. The driver
now compiles examples before running clients that import them. Tested
that path on copies of the staged trees by rebuilding `Init.Prelude`
and running all ten clients and both examples. The examples agreed on
68 declarations and checked uncached. The leaf counter reaches 128,582
declarations and its theorem uses no axioms. FASTER.md compares the
two interpreter samples. Structure and Deriving add 17 modules next.

## 2026-12-15 · Compare declarations in every frontend fixture

The regular oracle and the bootstrap now share one comparison of
public and full declarations, including proofs. All 2,652 declarations
across seven fixtures agreed. The new `LeanDeclaration` example
uses mutual induction and recursion. Its 62 declarations matched with
installed dependencies. The uncached checker accepted 128,582
declarations including dependencies, and stock Lean used both outputs.

Release tests and oracle passed. A staged bootstrap smoke test rebuilt
`Init.Prelude`, ran the simp client and compared the six declarations of
`LeanOmega` against the Omega trees. FASTER.md records the interpreter
sample from compiling `Lean.Meta.WrapInstance`.

## 2026-12-15 · Time Gruszka on raw NDJSON alongside LeanOx and slean

Pulled slean 56015c282 and Gruszka 3e395ad and rebuilt both release
checkers with locked dependencies. All 20 slean kernel cases agreed.
`make bench-references` records revisions, rotates starts and checks
verdicts. Both input modes passed. `PACKED=1` adds a separate
measurement after packing a fresh Susz file.

At eight workers installed Lean took 2.540 s median in LeanOx and
3.430 s in slean. Init NDJSON took 1.615 s, .780 s and .635 s in
LeanOx, slean and Gruszka respectively. Gruszka took .530 s with
packing excluded. See FASTER.md for commands, counts and memory.

## 2026-12-15 · Reuse decoded blocks across export batches

Two sets of growable arrays alternate between workers and the coordinator.
The coordinator clears references after delivery. No new record type or
input restriction. See FASTER.md for allocation, minimum and median time,
memory, the rejected visitor and the parallel packing estimate.

Against d406c1f, six interleaved pairs saved about .15 s in Init load
on eight domains in either order. Std total fell from 3.243 to 2.935 s
median. The ordinary reader improved too. The 232 small export diagnostics
and exit codes matched. Init and Std snapshots matched byte for byte
across one and eight domains. Release tests and oracle passed, including
retained records across reused batches and oversized strings.

## 2026-12-15 · Run omega with both frontends and compare proofs

The d406c1f runner extended the staged comparison from 1,574 verified
pairs through `Lean.Elab.Tactic.Omega`. All 21 new modules matched in
336 s on eight processes. Both ordered views agreed on 1,595 pairs
and 166,555 full declarations. All fourteen generated library roots
passed uncached checks on eight domains.

Ten stock clients agreed. The new `--example` option also builds the
arithmetic client with each frontend, so we compare actual proofs of
chunk bounds, integer inequalities and a modular identity. The six
declarations matched. Its generated closure checked 118,105 declarations
with no errors. Exercised the driver on a copy of the staged trees by
rebuilding Init.Prelude and running both simp and omega clients.

Reproduce from scratch with `make bootstrap-omega JOBS=8`. The next
closure through `Lean.Elab.Declaration` adds 101 modules.

## 2026-12-15 · Check a running timer before judging reset

An eight-domain oracle run disagreed on one reset duration. Stock
Lean reproduced the failure with a 40 ms one-shot timer and a reset
after 45 ms. A finished timer correctly ignores reset. Moved the
probe to `Probe/Timers.lean` and measure whether reset completed
before the original deadline. Only missed windows get a fresh trial.

The ordinary case and a forced first miss passed. Removing reset failed
the duration check, and forcing all three misses raised a test error.
The release build, test and oracle suites passed, including all 320
IR calls on one and eight domains. No runtime code changed.

## 2026-12-15 · Compare built-in commands and simp

Rechecked sources and both artifact trees for the preceding 1,528
modules before extending the staged build. At 04a14bc all 46 new
modules matched in 202 seconds on eight processes. The ordered public
and full declaration comparisons agreed across all 1,574 pairs and
164,430 full declarations. All thirteen generated roots passed uncached
checks on eight domains, including 99,688 declarations for
`Lean.Elab.BuiltinCommand` and 102,149 for `Lean.Elab.Tactic.Simp`.

Reran the nine stock Lean clients from `make -n bootstrap-simp JOBS=8`
against both trees. The new client tests scoped names, simplifies a
goal and a hypothesis and reduces the exported function to 42. Use
`make bootstrap-simp JOBS=8` for a clean rebuild. The import closure
of `Lean.Elab.Tactic.Omega` adds 21 modules.

## 2026-12-15 · Link proved partition functions into OxCaml

`make verified-scheduler` builds a typed `Plan` module from
`proofs/Scheduler.lean`. The caller checks the positive grain condition
and sums three ranges in parallel. It prints `10 26 19 => 55`.
`compile --emit-module` derives both sides of a sealed OCaml signature
from Lean entry types. The proof covers the partition. Compiler, runtime,
parallel dispatch and client arithmetic remain trusted.

The release test and oracle suites passed, including 10,642 comparisons
of the production scheduler with the proved model. Both generated modules
compiled with Dune's development warning policy. Adding one to the stop
index in a scratch copy broke the proof in LeanOx and Lean. LeanOx left
the previous output intact.

Compared with 04a14bc, the standalone source for fib, sumDown and zipSum
changed only in two comments. In 16 interleaved pairs, minimum/median
generation time in ms was 0.4/0.5 on one domain for both versions and
1.3/1.6 then 1.3/1.5 on eight. Median peak RSS in MB was 36.6 then 36.6
and 69.5 then 69.2 respectively. No material change.

## 2026-12-15 · Compare generated Lean.Elab.Frontend and incremental edits

Verified the 1,515 preceding module pairs against the installed sources
and staged artifacts. The same a6483cf runner matched the next 13 in
84 s on eight processes. Both declaration views agreed across all
1,528 modules, covering 160,961 full declarations. Eight stock Lean
clients agreed. The new client carries a snapshot through a broken
edit and its correction, checking for stale declarations and messages.

All eleven generated roots passed uncached checks on eight domains.
The frontend root reaches 146,094 declarations. Reproduce from scratch
with `make bootstrap-frontend JOBS=8`. Lean.Elab.BuiltinCommand adds
18 modules, Lean.Elab.Tactic.Simp adds 42 and Lean.Elab.Declaration
adds 147 relative to this set.

## 2026-12-15 · Read canonical exports in place and verify direct links

Pulled slean d76565a21 to d82f94223 and rebuilt the locked release
checker. Gruszka remained at 3e395ad. All 20 slean kernel fixtures
agreed with Lean. Added oracle cases for free variable identity,
metavariable assignment and DIMACS numbering beyond 64 bits.

Follow slean-ndjson's in-place decoding. Inspecting allocation by
record class also revealed a closure per integer. Worker allocation
fell from 2,180 to 744 MB on Init. Gruszka addresses Susz expressions
by their ids. Export_ids verifies the offset on every insertion before
omitting a table entry. An alias can end this prefix at any point.
Tests cover crossing a page after that transition, malformed lines,
read boundaries, metadata and sparse ids. The Init and Std packed
snapshots were byte-identical and all 232 small verdicts and
diagnostics agreed. Release @runtest and @oracle passed. Arena passed
226 exports in each mode.

Six alternating pairs against a6483cf at eight domains reduced median
Init time from 1.982 to 1.742 s and Std from 3.698 to 3.248 s. Three
one-domain Init pairs went from 8.003 to 6.905 s. FASTER.md records
allocations, peak memory and the new Rust comparisons. Time the
coordinator and packer before considering another representation.

## 2026-12-15 · Generate and check Lean.Elab.Command

Verified the sources and generated artifacts of the prior 1,425
module pairs before extending both builds at a6483cf. The additional
90 modules matched in 533 s on eight processes. The comparison of
public and full declarations agreed on all 1,515 modules (159,420
full declarations). All seven stock Lean clients agreed. The new
one checks scope restoration and elaborates a definition used in
a later proof. All ten generated roots passed uncached checks on
eight domains. Lean.Elab.Command reached 98,870 declarations.

Use `make bootstrap-command JOBS=8` for a fresh build. The staged
run reused trees from earlier checkpoints. Command took 76.8 s
against 3.0 s for Lean. Lean.Elab.Frontend adds 13 modules and
Lean.Elab.Declaration adds 154 to the current set.

## 2026-12-15 · Accept piped NDJSON in the CLI

A smoke test found that Arg.parse rejected the documented lone dash
before the channel reader ran. Treat it as an input in argument order.
The usual check streams directly. For oracle replay the two readers
need the same input, so keep one temporary copy with Frontend.temp.
The new test covers both kernels and the oracle. File and pipe
diagnostics agreed in 18 comparisons over the nine local exports.
A pipe carrying Init checked 59,979 declarations. Temporary snapshots
were removed after success and rejection. Both checker modes passed
the 223 small and three core Arena exports.

## 2026-12-15 · Check generated declarations through Lean.Parser

Pulled slean 313a2b657 to d76565a21 (11 commits) and rebuilt the
release checker. Gruszka stayed at 3e395ad. All 20 selected kernel
fixtures matched. The array append regression from 1fc68eae1 showed
linear growth here. Added repeatedAppend to the IR comparison.
See FASTER.md for new eight-worker results and the image cache review.

The source comparison in 9b2714c56 and its name diagnostics in
de3031245 prompted a parallel comparison of our two generated module
trees. Reuse the decoder and structural equality for types, bodies,
proofs and rules. Preserve module order in diagnostics. The new
oracle caught changed public and private definitions, types, names
and declaration order. Release @runtest and @oracle passed.

Extended the verified 1,421-module trees with the same pinned runner
(4bb23d0). All four new modules matched in 37 s. Six clients agreed,
including parser reprinting and rejection. All nine generated roots
passed uncached checks with eight domains. Lean.Parser reaches 88,969
declarations. The new comparator matched all 153,657 full declarations
in 1,425 modules on one and eight domains, also checking public views.
This comparison excludes extension state, IR and expression metadata
erased by decoding.

Rebuild with `make bootstrap-parser JOBS=8`. A fresh smaller comparison
using the current runner and installed Init passed all 20 set modules,
3,183 declarations, the client and both generated roots. A three-second
sample of Std.Data.DTreeMap.Internal.Operations again found Ir_eval.body
and Ir_eval.expr hottest. The Lean.Elab.Command closure adds 90 modules.

## 2026-12-15 · Integer links for checking exports

Follow slean-ndjson's use of compact links. One reader checks the ids,
names, declarations and blocks. For checking, it keeps applications
and binders inline in pages of unboxed entries. Freeze only reachable
nodes in the same order as an in-memory environment. Each worker
materializes the syntax required by primitive and block checks on
demand. A trial using the binary checker directly changed 20 error
reports. The shared export checker preserves all 232 verdicts and
diagnostics across Arena and test/data. Both Arena modes passed 223
cases each. Release @runtest and @oracle passed.

Compare with 4bb23d0 on the M1 Max. The checker totals below include
packing, now timed in load. Figures are minimum/median in seconds,
with the median of peak RSS readings in decimal MB.

| Input | Jobs | Pairs | Before | After | MB before/after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Init NDJSON | 8 | 5 | 2.941/2.964 | 1.877/1.896 | 1365/985 |
| Std NDJSON | 8 | 5 | 5.234/5.394 | 3.392/3.406 | 2171/1479 |
| Init NDJSON | 1 | 3 | 8.731/8.739 | 7.221/7.405 | 1070/699 |
| Lean .olean direct | 8 | 5 | 2.207/2.347 | 2.175/2.268 | 1235/1235 |
| Init .olean direct | 1 | 3 | 4.100/4.160 | 4.113/4.154 | 407/412 |

`tools/bench_export.exe JOBS FILE [SNAPSHOT]` uses the environment
path by default and the new reader with `LEANOX_GRAPH=1`. On one
domain, loading and freezing Init allocated 3,439 MB before, 2,867 MB
via the revised environment path and 2,657 MB via the graph. Snapshots
of all 6,137,092 nodes, latest lines and side tables were identical.

An initial shared writer slowed standalone environment packing to
435 ms median from 364 ms. Return an unboxed record and reuse the
environment's existing header. Four pairs gave 376 to 369 ms median
and the last six gave 359 to 367 ms with minima of 334 ms on both sides.
Packing allocated 30.54 and 30.55 MB respectively. Treat that small
difference as unresolved timing noise, with no speedup claimed there.

## 2026-12-15 · Build the rest of Lean.Data

Extended the two matched source trees from 1,209 to 1,421 modules.
Checked the dependency closure, each prior source and each side's four
artifacts against its own previous build before reuse. The runner at
4bb23d0 and Lean 4.36.0 agreed on all 212 new files in 1,029 s at
eight processes. Stock Lean agreed on all five clients, including
JSON-RPC, LSP positions and persistent name prefix lookup. Uncached
checks of all eight generated roots passed at eight domains. Lean.Data
reaches 99,059 declarations. The roots overlap.

Use `make bootstrap-lean-data JOBS=8` for a fresh comparison.
Lean.PrettyPrinter.Delaborator.Builtins took 91.4 s against 3.3 s.
A three-second sample found Ir_eval.body and Ir_eval.expr hottest,
with most workers asleep. Lean.Elab.DocString took 114.2 s against
4.4 s. Investigate worker utilization on long single modules.

## 2026-12-15 · Build Lean.Data.Json and Lean.Environment on generated Std

The first 42-module extension stopped after 28 successes. Json and
PrefixTreeNode disagreed with the kernel on the recursor for a tree
map. Its dependent value field became an application of a substituted
lambda. Share Ir_beta with Ir_mvars, expose the head for classifying
recursive fields and keep the field itself unchanged. The checker
still compares every rule. The new Branch fixture failed on 2215fdb
and passes with the fix, including a stock client proof by reduction.

Restarted the extension from the 1,167 matched modules, rechecking
source files and both artifact trees before reuse. All 42 matched in
238 s on eight processes. All four clients agreed under Lean. Seven
roots passed direct checks at eight domains. The JSON and environment
closures contained 54,598 and 56,075 declarations with overlap.
Use make bootstrap-environment JOBS=8 for a fresh build. The staged
total is 1,209. Next extend the comparison to Lean.Data.

Release @runtest and @oracle passed, as did all twenty slean
313a2b657 fixtures. The scheduled pull advanced slean by 16 commits.
Gruszka stayed at 3e395ad. See FASTER.md for the benchmark conditions.

## 2026-12-15 · Transfer arguments straight into interpreted frames

Ir_frame owns the parameter layout. A function's parameters start at
zero. A join starts at its lexical depth. Callers no longer construct a
list for each resolved call or look up parameter slots in a separate
array. Calls still own fresh frames. Jumps read every argument before
assignment. Added an oracle for permutation, currying and tail calls,
plus a direct test of overlapping slots and two arity errors.

Release @runtest and @oracle passed. Reran all twenty external fixtures
on slean 313a2b657. All matched. FASTER.md records the interleaved
runs, the repeat for the noisy binder result and the allocation counts.
The 100,000-update map probe saved 11.1 million minor words. Complete
HashMap.Basic median including startup went from 6.060 to 6.010 s.

The first 28 additional Lean modules matched. PrefixTree and Json.Basic
both expose a missed induction hypothesis for a function-valued
parameter in a nested container. The exact recursor check caught it.

## 2026-12-15 · Match the joint source closure through Std

Revalidated the 882 prior successes against Lean's installed sources
and the two build trees. The remaining 285 matched in 1,046 seconds
on eight processes with the 21fa522 runner. No retries in this stage.
The 1,167 total counts distinct modules across the stages. Timings
exclude dependency discovery and earlier stages.

Stock Lean agreed on all three clients. The new one tests a simp proof
on bit vectors, leap days and IPv4. The uncached checker passed Init,
Std.Data.HashSet, Std.Data.TreeSet, Std.Data and Std at eight domains.
The last root has 111,901 declarations, four axioms and 1,029
inductives or quotients. Use make bootstrap-std JOBS=8 for a fresh
build. The next source target is Lean.Data.

## 2026-12-15 · Restore timeout precedence and report constructor errors in scope

The previous checkpoint's focused recursion test passed, but the full
run found a regression in the earlier heartbeat test. Continuing the
same head reduction was consuming levels. Fixed that and added a chain
of 32 aliases at depth one, which catches the bug without Fibonacci.

Replayed rejected inductive signatures with a private family extension.
The direct probe matches Lean on the full local context, both mutual
names and the absence of every constructor. Reused the same telescope
opener for inductive construction, casesOn and error reporting.

Release @runtest and @oracle passed. All twenty slean fixtures agreed
at f4c93788d. Reran the only changed fixture after the 18:15 pull to
313a2b657, including the nested projection case. The rebuilt checker
accepted 204,450 declarations on installed Lean. Gruszka stayed at
3e395ad. See FASTER.md for the region rollback findings. Kernel
unfolding statistics and complete auxiliary environments remain open.

## 2026-12-15 · Honor both checked entry points' recursion limits

The 8,000-application test from slean f8e4e82e5 used to pass at both
limits. LeanOx now agrees with Lean on the rejection at 256 and
success at 100,000. Both checked entry points also match the focused
probe at depths zero, one, two and the USize wraparound. The counter
belongs to one substitution checker. A telescope uses one level and
unwinding restores that level. Exact cutoffs can still differ when
the two kernels take different paths.

Release @runtest and @oracle passed. FASTER.md records the paired
binder runs against 21fa522, including the small cost of a finite
limit. The direct checker over a frozen store is independent of this
change. The next slean discrepancy is exception_env.

## 2026-12-15 · Extend the joint source comparison through Std.Data

Recomputed the import closure from Lean's headers. Checked the 825
previous successes against the sources and both sets of generated
modules, then built the remaining 57 with the 21fa522 frontend. All
matched in 251 s at eight processes. This is the incremental time.
The original 825 used 4df2dbe. Each side imports its own output.

Both the set client and the data client matched under stock Lean.
The latter exercises extensional maps, slices and signed parsing.
The uncached checker accepted Init, both set roots and the 92,454
declarations reachable from Std.Data on eight domains. These counts
overlap. The Make target bootstrap-data builds from scratch with both
clients. The next source target is Std.

## 2026-12-15 · Match kernel numeral limits and refresh the Rust comparison

Kernel_nat owns Lean's byte accounting and refuses oversized powers
and shifts before allocating. Both evaluators use it. Generated code
and the IR runtime still use Natural. Its separate 8,000,000-bit
resource budget remains. The small-limit test exercises rounding
to limbs and verifies that runtime arithmetic is unaffected.

All eighteen selected slean f4c93788d cases matched, including seven
rejections. Release @runtest and @oracle passed. The stock client
and the uncached checks of the three previously generated roots
passed again. No new source rebuild was required for those checks.

Compared against the rebuilt slean-kcheck and Gruszka 3e395ad.
External and internal timers, command differences and open mismatches
are in FASTER.md. Five alternating pairs on eight domains against
4df2dbe took the median Init export check from 5.539 to 3.014 s
and peak RSS from 1805 to 1355 MB. Reading and packing still take
1.905 s. The next coverage target is the Std.Data closure.

## 2026-12-15 · Reject term indices before they wrap

The slean f4c93788d kernel and Meta projection fixtures agreed with
Lean. Testing the analogous export uncovered a false acceptance.
On the previous checker And.left accepted field 4294967296 in place
of zero. Store.bound_support and Store.projection_index now protect
both sources of packed terms. The export regression covers the sign
bit, the packed range and indices above 32 bits at one and eight
domains. The change and timings are in FASTER.md.

The d35ce77 release and oracle suites passed. The new large projection
fixture and the extension to the heartbeat fixture matched Lean on
the IR runner. The slean review also identified three outstanding
frontend differences and a separate limit on kernel numerals.

## 2026-12-15 · Check the combined Init and Std set build

The two builds with the 4df2dbe frontend agreed on all 825 modules
after one retry. The original run matched 821. Retried FinRange
with the same binary, verified the successful files and their sources
and ran the three remaining modules on both sides. The stock client
agreed. There is no uninterrupted timing or known cause for that wait.

The independent Init check was still running after six minutes.
LEANOX_TRACE isolated a comparison of two unshared copies of a
Nat.rec application. Use the same bounded congruence test for
recursors as for definitions. The small regression exhausted fuel
before this change and now covers equal, unused and different
branches. See FASTER.md for measurements.

With the normal fuel and no store cache the independent checker
accepted Init (66,150 declarations), Std.Data.HashSet (74,694) and
Std.Data.TreeSet (55,610) on eight domains. These totals overlap.
The next combined root, Std.Data, adds 57 modules.

## 2026-12-15 · Wake an IR caller on a worker exception

The negative_literal source fixture from slean 77ec0492d used to
leave the frontend sleeping on a promise after the worker failed.
The caller now reports the invalid word conversion and exits with
status 1. This deliberate rejection is separate from the sixteen
ordinary comparisons. All sixteen matched again. The release and
oracle suites passed. The IR oracle checks that one failure between
two valid calls leaves both results intact on one and eight callers.

Ir_task_call keeps the first host exception for each invocation.
Lean IO errors remain values. A worker ends the wait before signaling
so the collector does not mistake a wakeup for a dropped promise.
Any worker can take a fresh job, so the pool signals one sleeper.
A fiber still resumes on its own worker. Forty repeated suspension
tests passed. See FASTER.md for the prototypes and timing variation.

The combined source build remains on 4df2dbe. The archived runner
stalled on Init.Data.Array.FinRange. Its caller and all workers were
asleep. Retrying that module separately with both the new runner and
the original one matched Lean. The cause of this stall is unknown.
Use only successful comparisons when resuming the dependency graph.

## 2026-12-15 · Reject negative Nat fields on every module path

Changed the sign of the GMP numeral in a fresh Imported.olean.private.
The whole checker rejected it. Checking by name accepted huge and
exporting by name emitted a negative Nat. Compact.nat_field now serves
the store, named declarations and persistent extensions. The regression
first checks valid topScalar and huge values and then requires all three
commands to reject the malformed module. Both release suites passed.

Nine pairs of named checks on one and eight domains and seven direct
Lean pairs are in FASTER.md. A separate run of slean's unsafe source
fixture exposed a frontend wait after a worker exception. The waiting
caller was blocked on a different promise. Preserve the normal promise
semantics while propagating host exceptions to the originating call.

The cumulative comparison against 4df2dbe took Init from 5.62 to
3.05 s at eight domains. Repeated the external comparisons with
slean 77ec0492d and Gruszka 3e395ad. The export reader remains the
largest gap. See GOAL.md for the current figures and input formats.

## 2026-12-15 · Split export lines on worker domains

Record_stream owns the input and hands the same bounded batch of
record-aligned buffers to the pool for each read. It reuses the
buffers after the join. Results reach Reader in source order. The
file and string inputs share the scheduler. Tests cover records much
longer than a block, blank lines and the last record without a newline.

Against 2794220, eight-domain Init took 3.01 s median after 4.08 s.
Std took 5.32 s after 6.97 s. At one domain Init went from 9.03 to
8.70 s. Peak RSS fell in all three comparisons. See FASTER.md for
the two prototype comparisons and Std's small instruction increase.
The packed Init and Std stores were identical. Both release suites
passed. Next, share the sign check between both compacted Nat readers.
The malformed negative Nat found while following up on slean's
unsafe fixture was rejected only by the whole-module path.

## 2026-12-15 · Exchange wide integers and resolve anonymous constants

The slean 77ec0492d review supplied two more failing inputs. Compacted
GMP integers now share one calculation for the short header field.
The reader validates the full limb counts and rejects an overrun even
when the short size agrees. Stock Lean and LeanOx exchanged signed
integers through 2,097,153 bits. Runtime Name.anonymous is distinct
from an empty string component. The file key check is unchanged.

All sixteen selected slean fixtures matched Lean 4.36.0. The release
tests and oracle passed with the inlined budget code. The independent
checker accepted the generated wide module and both set roots. The
installed Lean control changed direction on repetition. See FASTER.md
for both series and the comparison with slean 77ec0492d and Gruszka
3e395ad. The eight-domain Init NDJSON wall time is still 4.01 s
against slean's .71 s. Measure splitting lines on worker domains next.

The full source build of Init and both set roots is still running on
4df2dbe in _build/bootstrap-sets. It includes pauses for measurement.

## 2026-12-15 · Track kernel declaration budgets by task

Updated slean through 77ec0492d and rebuilt slean-kcheck. Gruszka
remained at 3e395ad. Reproduced the new heartbeat fixture's missing
timeout and added it to make slean-kernel. Both checked environment
APIs now share one scope. Task suspension preserves its counter.
The allocation component is sampled at checker boundaries and the
units can differ from stock Lean. The standalone checker keeps its
own fuel. This does not implement general IO heartbeat accounting.

All eleven fixtures, release tests and the oracle passed before
final inlining. The repeated binder timing against 6f02c5d showed
level elapsed time on one and eight domains. See FASTER.md for the
one-domain instruction cost. Recheck the final build with the
anonymous-name and large-number fixes. Both discrepancies surfaced
in additional slean fixtures. The lazy and own-term checks agreed.

## 2026-12-15 · Share one binder decoder and grow id tables by pages

Reviewed slean's canonical binder grammar and counted 834,224 binder
records in the Arena Init export. Record decodes both shapes, Reader
preserves the metadata and checks names even when the kernel discards
them. The typed and JSON paths agree on binder flags, escaped strings
and the first bad reference. Dense tables grow one page at a time,
with a duplicate test at the dense/sparse boundary.

Three rotating reader comparisons supported both changes. With direct
packing included, Init went from 5.58 to 4.05 s median on eight
domains, 12.33 to 9.12 s on one, against 4df2dbe. See FASTER.md.
Both packed snapshots still matched. The release tests and oracle
suite passed. The full bootstrap uses the earlier frontend. Its run time includes measurement pauses.

## 2026-12-15 · Verify the full Std set roots on installed Init

The 47 previously verified modules formed a closed set of dependencies
with sources identical to the pinned toolchain. Built the other 110 on
4df2dbe and stock Lean with four processes. All messages matched.
The run overlapped the fresh bootstrap and paused for measurements,
so the elapsed time is unsuitable for a speed comparison.

The stock client produced identical output, including the slice
[3, 5, 7] and both iterator proof reports. With the cache off, the
90617fb checker accepted 74,694 declarations through HashSet and
55,610 through TreeSet at eight domains. The closures overlap.
Use make std-sets for a clean rerun on installed Init. The separate
825-module bootstrap is still in progress in _build/bootstrap-sets.
The saved runner and revision there identify the frontend. Wait for
the build log to finish before running the client and checking all
three roots.

## 2026-12-15 · Freeze reachable terms once

Applied slean's direct-placement idea from the NDJSON reader to
LeanOx's environment packer. Store_pack owns traversal and relocation.
The store owns the word layout and visibility rule shared by both
loaders. Store.of_env remains the public entry point.

The release tests and oracle passed. The final specialization removed
a partial application in the inner loop. The mixed-id arena test
and both complete export comparisons passed again. Init and Std had
byte-identical snapshots for 6,137,092 and 9,928,514 packed terms.
Use tools/bench_export.exe for packing allocations, tools/ab.sh for
the whole check. Five alternating pairs against 4df2dbe brought Init
NDJSON from 5.57 to 4.45 s median at eight domains. The installed
Lean closure was effectively level. See FASTER.md.

Two source builds are checking the full Std set roots with the
4df2dbe frontend. The separate build from Init.Prelude uses only
its own outputs for source dependencies. Verify the clients and
generated roots before claiming either result.

## 2026-12-15 · Preserve error order on pending cancellation

Reviewed slean 5143adf36 → f639ef078. Gruszka stayed at 3e395ad.
Rebuilt slean-kcheck and verified the Lean closure and Init export.
The expanded query fixture already passed, including metadata from
Nat.add. A separate comparison found that cancelled declarations
could still extend the environment and that missing Eq during quotient
initialization returned a generic error.

The two environment APIs now share the checked and unchecked call
adapters. A set token interrupts checking after structural validation.
The 13 new results bring the focused comparison to 112 matching lines
on one and eight domains. This handles pending requests at the start
of validation. Polling during inference and heartbeat accounting remain
open.

The release test and oracle suites and all ten slean kernel fixtures
passed on this build. Both Std lemma roots checked again at eight
domains with the cache off. The source build used the earlier runtime
and the installed Init as recorded below.

## 2026-12-15 · Parse exports while resolving the preceding batch

Adapted slean's chunked reader to the existing domain pool. A block
of 256 records shares one scheduling slot. The coordinator consumes
the previous batch in order while the workers decode the next. A
65,537-application test spans multiple batches and exercises both a
short tail and an earlier bad reference. Release tests and oracles
passed. `tools/ab.sh` now also accepts file paths and reports load time.

Five pairs of complete checks on Arena Init NDJSON at eight domains
gave 6.62 → 5.55 s median and 1833 → 1787 MB peak RSS. Both accepted
59,979 declarations. Isolated loading improved on both one and eight
domains. See FASTER.md for timings and the Rust input formats.

## 2026-12-15 · Exercise slean's kernel cases and the Std set lemmas

`make slean-kernel` ran the pinned Lean and LeanOx frontends on ten
unmodified slean 5143adf36 sources. Six accepted and four rejected
files had matching messages. Rejections must include a kernel error.
This is an optional source comparison and needs no Rust build.

`make std-lemmas JOBS=4` built 47 modules on the installed Init with
037b2c8. All messages matched in 1,052 s. Stock Lean proved the set
client against both builds. The independent checker rechecked both
generated roots with 1a722fa and caches off. The overlapping closures
reported 39,809 and 48,358 declarations with zero errors. Next are
the complete HashSet and TreeSet roots, then the local Init build.

## 2026-12-15 · Check unsafe inductives and report errors under binders

slean 3a4fbcec8 prompted a comparison of kernel exceptions. Rejections
now reconstruct local declarations on the failing path. Ir_kernel_error
owns the Lean representation. The shared decoder skips elaborator
metadata for kernel lookups. Unbound query variables can reduce as
neutrals, while inference still requires their types. Unsafe inductives
retain the field, result and recursor checks on both addition APIs.
Explicit unchecked replacement of an existing name remains stricter
than Lean. Heartbeats, cancellation and some inductive diagnostics
remain open.

The release test and oracle suites passed. All 99 lines of the focused
declaration, query and inductive probe matched Lean 4.36.0 at one and
eight domains. See FASTER.md for the Rust review through slean 5143adf36
and Gruszka 3e395ad and the measurements on valid declarations.

## 2026-12-15 · Keep decoded constants and their names on the checking domain

Ir_kernel_env now owns both caches and the term arena in one domain
local key. This drops two global mutexes and the 65,536-domain lifetime
limit. An atomic read serves the initialized primitive reference.
Probe.KernelBench exercises independent environments with identical
names. Its focused checks passed on one and eight domains.

Against eaef0b7, seven pairs on eight domains gave .455 → .273 s
median for dependent definitions and .227 → .196 s for independent
ones. The first set cost about 4 MB more peak memory. FASTER.md
records the setup, one-domain control and frontend measurements.
The 47-module source build is running with this binary.

## 2026-12-15 · Check unsafe and partial definitions in the runtime

slean fd5508989 prompted an audit of environment extensions. At
1c1f749, 11 invalid entries in a sequence of 52 declarations succeeded.
They included bad bodies, a self-referential standalone partial
definition and inconsistent mutual blocks. The bridge now checks every
signature before a recursive body becomes visible and only returns a
successful extension. It also returns structured exceptions for the
declaration and preserves the original Name and Expr values.

The focused probe matched Lean 4.36.0 on all 52 declarations plus a
successful lookup and a failed lookup in the original environment.
FASTER.md records the interleaved overhead checks. The initial release
suites passed, with a second run planned for the expanded probe and
domain-local caches. Unsafe inductives and term-level diagnostics are
separate work.

## 2026-12-15 · Rebuild both basic Std set libraries with the IR front end

test/frontend_oracle.py shares the pinned compiler setup, message
comparison and stock Lean client checks between the fixtures and the
library builder. Lean's own dependency parser and TopologicalSorter
schedule the source build. The graph for Init still has 668 modules.
The default build from Init.Prelude took 24.8 s for LeanOx and 1.4 s
for Lean in a separate smoke test. Both products passed the client.

`make std-collections JOBS=4` from a fresh output directory passed
20 of 20 Std modules on installed Init in 308 s while other tests ran.
Lean used both products for duplicate insertion, erasure, enumeration
and membership. The checker verified 32,652 declarations under HashSet
and 25,960 under TreeSet with zero errors. Those counts overlap.
The release suites passed. Full Std and the joint source rebuild on
LeanOx's Init remain open.

## 2026-12-15 · Inspect the values made by a slow proof

Reviewed slean a134b94ae..b7da773b9, including the new value census
28c4a3c6d. Gruszka remains at 3e395ad. The standalone nbe_profile
replays named proofs and definitions with private worker sessions.
The normal checker has no new instrumentation. See FASTER.md for
usage and the differing profiles of two bit-blasting proofs.

The release oracle compares the tool's two smallest sample censuses
with the ordinary evaluator counters and compares serial and parallel
reports. The release suites passed. Six declarations from Lean also
replayed with one and eight workers. Larger proofs can have slightly
different counts under the different memo tables. Unknown names and
inductive types produced diagnostics.

## 2026-12-15 · Keep signed Int values intact across runtime boundaries

Reproduced Z.Overflow taking ptrAddrUnsafe of a negative Int and
using the result as a USize. Ir_value.Integer now implements Lean's
small signed representation. Heap integers stay distinct from the
same magnitude stored as a scalar Nat. The runtime and kernel bridge
use the same conversions. Compact_write writes the sign and magnitude
of a GMP integer and Ir_region preserves the heap form on disk.

Probe.Primitive tests identities, tag bits and arithmetic around the
boundaries. Probe.Region tests independent reads and writes in each
direction between stock Lean and LeanOx. Release @runtest and @oracle
passed. An initial integer implementation cost 10% more instructions
on a signed loop. Native conversions restored the count. Against
b023f14, five pairs on eight domains gave 7.88 → 6.85 s median elapsed
for Std.Data.HashMap.Basic and nine warm Init pairs gave .627 → .626 s.
FASTER.md records details.

## 2026-12-15 · Direct IR calls share one primitive implementation

slean d24e2f070 and its signed arithmetic rollback 9a09861b6 prompted
a review of dispatch. Ir_primitive describes operations by arity.
Fully applied calls to known externs can now take their operands
straight from the frame. Indirect calls use the same functions.
The release suites passed and the expanded IR oracle passed again
with Probe.Primitive on one and eight domains. The census still finds
812 native externs, 66 exports and five open externs reachable.

Against b023f14, median elapsed time for Std.Data.HashMap.Basic fell
from 7.65 to 6.43 s in three alternating pairs with eight domains.
FASTER.md records both changes and the separate dispatch measurements.
A further unsafe test found that taking a negative Int's address and
using it as a USize raises Z.Overflow. Fix the signed value boundary
and exercise compacted integers next.

## 2026-12-15 · Native machine arithmetic for interpreted IR

Ir_word implements the signed and unsigned families at every width
over Int64. Ir_value owns unsigned word conversions, shared by scalar
fields, expression metadata and hashes. The old double conversion
dropped significant bits above 2^53. Probe.Words reproduces the error
against b023f14 and now agrees with Lean including at Float32 midpoints.

The release IR runner passed test/ir_eval.py on one and eight domains
with the new word oracle and both loops from Probe.WordBench. Five
alternating pairs on eight domains gave median evaluation .470 → .341 s
for scramble and .515 → .388 s for mapBench. FASTER.md records scope
and counts. Lean's front end already compiled Std.Data.HashMap.Basic
and Std.Data.HashSet.Basic against that output in the baseline run.
Next measure the call boundary and exercise the full dependency chains
from the installed Init library.

## 2026-12-15 · Read existing stores before reserving cache output

slean 36773e605 avoids filling a cache that cannot be written. LeanOx
now tries the actual temporary output on a miss. A failed open selects
the ordinary on-demand reader and retains the diagnostic. Cache_io
owns creation, cleanup and publication. A decode exception propagates,
a failed write leaves the loaded store usable, and a failed rename
cannot close another domain's reused descriptor. The comparison tool
still gets both stores. An intermediate change broke that interface
and the clean build caught it.

Release `@runtest @oracle` passed from an empty build directory, including
the final solver changes, read-only hits and misses, blocked publication,
malformed input and temporary file cleanup. The comparison tool matched
45,588 proofs and 5,101,021 arena terms. A freshly archived macOS preview
also passed its smoke tests. No preview was published.

Seven final alternating pairs with eight workers on the full Lean root
and an empty read-only cache gave median 2.4762 → 2.4498 seconds and
1289 → 1211 MB peak RSS. The kernel portion takes longer when decoding
proofs on demand. Init elapsed time varied in both directions. See
FASTER.md for the measurements, the Rust review through a134b94ae and
the measured bound on slean's experimental rollback. No rollback or
instrumentation was added to the checker.

## 2026-12-15 · Bind incremental CaDiCaL for Lean's IR front end

Reviewed slean-cadical 4bdc95963, 70f3d17c2 and c14a95130. The pinned
4.36 runtime needs 47 calls, including the private signature. The
solver owns a finalized handle. It can be interrupted from another
domain through a native atomic flag. No OCaml callback runs there.
The archive is the one shipped with Lean, with the matching MIT header
from CaDiCaL rel-2.1.2. The standalone checker also built with
`LEANOX_CADICAL=off`. The enabled macOS executable grew by 1.0 MB.
The source preview now includes the foreign stubs and the license.

Of 1,029 externs, 812 are native or covered by a family, 66 exported
by Lean, 151 open. `tools/ir_reach` found five open out of 195,233
functions reached, down from 15. The oracle compares the solver's
signed model and incremental states, interrupts a pigeonhole search,
reuses the solver, and checks five invalid calls in LeanOx alone.
Lean imported the module written by the IR front end and used its
`bv_decide +uf` theorem. The tactic requires the toolchain's command
line solver on PATH. The release tests and oracles passed before a
follow-up adjustment to status and output options. Recheck with the
cache changes.

M1 Max, seven alternating pairs, eight workers, 47cf148 vs this build.
Warm Init minimum / median seconds .6104 / .6491 vs .6172 / .6267,
median retired instructions 33.76 / 33.79 G, peak RSS 397 / 401 MB.
The same 114 calls on the old Probe (kernel queries and additions,
expressions, metavariables, hashes and words) produced identical bytes.
Elapsed .70 / .74 vs .69 / .73 s, median peak RSS 781 MB on both.
No claim of a speedup. The next pull moved slean to a134b94ae and kept
Gruszka at 3e395ad.

## 2026-12-15 · Invalidate queued timer callbacks

An IR comparison differed once on a canceled one-shot promise. That
observation alone could mean the timer had expired already. Reviewing
the loop exposed a distinct reproducible race. Once the loop took an
alarm out of its queue, disarming it could no longer prevent its
callback from acting on the replacement promise or rearming a stopped
repeating timer. A callback now verifies its alarm key under the timer
lock before touching current state.

The deterministic test removes the callback from the queue and then
resets, cancels and restarts, or stops the timer before invoking it.
It failed on the old code and passed ten consecutive runs with the
fix. The comparison against Lean leaves a wider cancellation window
and prints a unified diff on failure.

Release `@runtest` and `@oracle` passed on the combined build. Both
Arena paths passed all 273 pinned exports again with three workers
per run. All verdicts matched, including the 30 marked either. The
two Arena runs overlapped the tests and are for correctness only.
FASTER.md also records the second Rust sync and comparison.

## 2026-12-15 · Preserve expression metadata in kernel query answers

A second pull moved slean from 1066636f3 to fe9fbfbba while Gruszka
stayed at 3e395ad. Rebuilt slean-kcheck and checked Init, Std and Lean
at eight workers. Its f96b766dd and dd9b67df7 landed the same query
family and identified lost metadata. Four new comparisons failed
before the fix. Ir_query_syntax now preserves each occurrence's maps,
including annotations on variables through binder substitution.
Inference preserves annotations on types. Weak-head reduction consumes
the outer one. The oracle matched all 21 observations per input.

One full IR test differed on the non-query cancellation timer. A
repeat with a byte diff was clean on one and eight domains. The next
checkpoint addresses a timer callback race uncovered in the review.
The timer discrepancy was consistent with cancellation after expiry
and does not establish that the race caused it. See FASTER.md for the
updated performance checks. No arbitrary-metadata completeness claim.

## 2026-12-15 · Check recursive shape before local reductions

Gruszka's kernel/induct.rs keeps syntax during nested occurrence
discovery. In LeanOx a constructor DAG containing beta redexes, lets
or projections selects the existing Recursor validator through
Store_bridge. The decision precedes validation. Ordinary blocks use
Store_recursor, separated from Nbe. All paths still check positivity,
visibility, signatures and rule types. See FASTER.md for the measured
cost of using syntax unconditionally, for every lambda, and selectively.

Stock Lean's generated RecursiveSyntax module gave two metadata errors
before the change and zero afterwards. Release `@runtest` and `@oracle`
passed. On Arena b26c629, four workers, small, core, perf and Cedar,
each path passed all 273 tests and every individual verdict matched.
Both now accept nested-redex-aux and vanishing-occurrence. Additional
tests at one and eight workers rejected an altered recursion flag in
the validator and a missing nested family in the export reader.

## 2026-12-15 · Pair open inference results and refresh the Rust comparison

Gruszka c6d3c56 reuses a checked type when the environments agree
on all variables read. LeanOx kept the previous environment and type
in two 8,192-entry tables. Memo_cache.Pair now returns them from the
same row as an unboxed pair. This saves 128 KiB per worker and removes
a cross-table invariant. The ordinary and paired caches have distinct
abstract slot types. The forced-collision test and block_test passed.

FASTER.md records fresh release builds of both Rust projects, the
different declaration counts and input formats, two discarded
application-prefix trials and the cache measurements. With the sealed
interface and reversed order, seven further eight-worker pairs against
15a939f gave .618 → .601 s on Init and 1.440 → 1.398 s on Lean.
Time savings were modest, with smaller cache storage guaranteed by
construction. RSS for the whole process varied by several MB.

## 2026-12-15 · Read-only kernel queries for Lean's front end

Implemented `Lean.Kernel.check`, `whnf` and `isDefEq`. The checker
retains no IR evaluator for proofs. Query-only tables preserve binder
syntax across substitution, level specialization and lambda inference.
The local context is resolved by FVarId. As in Lean 4.36, kernel
reduction unfolds local let values even for nondependent lets. The
environment bridge now lives in Ir_kernel_env. Closed declarations
cannot use the query's free variables.

Release `@runtest` and `@oracle` passed. The IR probe compares 15
observations with Lean for six arguments on one and eight domains.
The Queries fixture calls Meta.checkWithKernel, normalizes an open
application, checks conversion, and imports the resulting module into
stock Lean. Across 2,588 IR companions, 765 externs have an OxCaml
implementation or family, 66 use a Lean export and 198 remain open.
The front end reaches 15, down from 16. Heartbeats, precise exception
variants and arbitrary expression metadata remain open.

Compared to 79985fc with tools/ab.sh at eight workers, seven pairs
gave minimum / median totals of 1.436 / 1.442 → 1.433 / 1.452 s on
Lean and .600 / .619 → .619 / .643 s on Init. The Init difference
shrank to .602 / .617 → .601 / .619 s over 13 more pairs in reverse
order. Median instructions were 33.709 → 33.713 G and RSS 399.9 →
399.8 MB in the repeat. These exercise the bulk checker. The new
query path has no earlier implementation to time.

## 2026-12-15 · Keep proof-only terms lazy on direct loads

The combined changes through 17e46aa used 79 MB more median peak RSS on
Lean with caching disabled than the starting build 538ab34. The walk
now prepares independent proof blocks only when writing a store. File
readers share through the existing session memo. Both layouts use the
same decoder. In fresh direct runs peak RSS on Lean was 1209 → 1214 MB,
and the median total was 2.440 → 2.413 s. See FASTER.md for final
warm, cold and uncached measurements against 538ab34.

Release @runtest and @oracle passed, including the 34 stock modules.
Cold and warm checks of Init, Std and Lean passed with eight workers.
cache_compare matched Init and Lean in sessions of 64. The five slean
audit inputs were rejected on all three paths at 1, 4 and 8 workers.

Arena b26c629, small, core, perf and Cedar, four workers, default fuel,
273 exports and zero failures on each of the default and flat-store
paths. These runs overlapped other tests, so use them for verdicts only.
The paths differ only on nested-redex-aux and vanishing-occurrence.
Both allow either outcome. The default checker accepts them and the
flat store rejects their inductive metadata, also true at 538ab34.

## 2026-12-15 · Verso sees the documented signature

The release oracle exposed a pre-existing failure on the stock
Init.Data.Iterators.Consumers.Total source. The original binary could
not resolve it.ensureTermination inside the method's own docstring.
Verso.context opens the checked signature using the declaration's
labels and dependent domains. It keeps section locals and the binder
metadata for functions and instances. The implementation alone cannot
introduce a name in an explicitly typed signature.

test/verso.py compares dot notation, self-reference, dependent binders
and a body-only name with Lean 4.36.0. The native checks ran at one
and four domains. All 34 default stock modules passed, including both
iterator consumers. Lean replayed 12 declarations from each.

## 2026-12-15 · Schedule only the largest jobs, release finished workers

Kernel_schedule keeps a min-queue of the 512 largest bodies. One
inverse permutation marks selected jobs and restores result order.
Parallel.init_near_indexed assigns a worker index for the batch, so
evaluators and bridges can live in local arrays. No global worker list,
mutex or lingering domain-local reference is needed. Each check returns
the final session's proof chunks. The CLI still reports statistics and
slowest declarations. The library now accepts an optional counts array
from Kernel.counts and passes that array to Kernel.report_counts.

schedule_test compares the order with a stable sort including ties and
large weights, exercises concurrent dispatch, and checks chunk return
and store collection while counts remain live. Against 220453f, median
warm eight-worker total time dropped 3.3% on Init, 5.6% on Std and
9.2% on Lean. See FASTER.md for the repeated measurements and the Rust
ideas tested and deferred. tools/ab.sh now isolates the two caches.

## 2026-12-15 · Visibility within declaration blocks

Replayed slean's five audit cases from 2f720ea98 at 1, 4 and 8 domains
through the default, flat-store and substitution paths. The flat store
had accepted the second case and our own ctor-type-names-own-ctor.
Block_visibility now shares the substitution checker's rule with NbE.
Store_walk visits only subtrees reaching this block. All five inputs
are rejected. The two unsafe NDJSON cases stop at the reader, so they
do not exercise the kernel.

Adapted slean 19200fe30 to Olean_order. Lean 4.36's PartialBlock.lean
copies Nat.rec's family names into a partial definition. Before this
change the loader rejected it at Nat. Now its entire 113,290-declaration
closure passes. block_test covers a warm inference cache, valid and
invalid constructor dependencies, and false mutual groups. Init, Std
and Lean passed cold and warm at eight domains. The 12:15 scheduled
pull advanced slean to 1066636f3.

## 2026-12-15 · A shared decoder and batched proof relocation

The six loader modules divide by responsibility. Start at Olean_store
for assembly and Olean_expr.Make for the object layout. Olean_walk
records the first proof to reach a term in the segment memo. Proof_block
uses the arena's chunk order to write and reserve term ids. Format 2
and the kernel's term layout are unchanged.

Release tests passed. cache_compare agreed on every term and table for
Init with sessions of 1, 64 and all proofs, and Lean with 64. The oracle
suite now checks Init automatically. FASTER.md records the A/B results.
The refactor reduced peak memory with caching off. Timings varied by
workload. Next fix the flat store's too-permissive visibility within
inductive blocks, exposed by slean's second audit case.

## 2026-12-15 · Reference checkouts and review standard

The development Mac's user LaunchAgent `local.leanox.pull-references`
runs an installed copy of `tools/pull-references.sh` every six hours at
00:15, 06:15, 12:15 and 18:15 local time. The script is under
`~/Library/Application Support/LeanOx/` and its log is
`~/Library/Logs/local.leanox.pull-references.log`. The first live run
exited zero. Local tests exercised fast-forward, dirty, topic and
diverged checkouts and independent progress after a failure.

The pulls advanced slean cde3f9a7f → f0ae2226f and Gruszka 5f61b5d →
3e395ad. They change sources only. Rebuild before taking new comparison
numbers. Look at slean's sparse frames and worker memory budgets and
Gruszka's per-core L2 sizing. AGENTS.md records the human review and
performance requirements.

## 2026-12-15 · Shared proof terms in the frozen store

Integrated compact-blocks (90e2554, e36902e) with format 2. The reader
also rejects negative proof sources, which would bypass relocation.
Kept the stored metadata. The smaller recompute experiment repeats the
decoder's rules and costs extra instructions. It remains on its branch.

Release runtest passed on e36902e. cache_compare matched direct decoding
of Init's 45,588 proofs in sessions of 1, 64 and all, and Lean's 89,752
in sessions of 64. The merged reader passed test/olean.sh and checked
Init, Std and Lean cold and warm with eight workers and zero errors.
Seven warm
interleaved runs per build at eight workers, min/median seconds against
538ab34, gave Init 0.633/0.678 → 0.582/0.658 and Lean 1.548/1.570 →
1.493/1.527. Separate scratch caches are essential since the writer's
identity includes its executable. Cache sizes fell to 185 and 431 MB.
With caching disabled, Lean median peak RSS rose from 1,236 to 1,417 MB.
See FASTER.md for the design and the first comparison.

Next for Beta is the kernel query bridge, especially Kernel.check on
expressions with free variables and binder metadata. For kernel speed,
the remaining gap to Gruszka needs a cache-miss profile by instruction.

## 2026-12-15: proof blocks own only their proof (branch compact-blocks)

State: branch compact-blocks off checkpoint/simp-index (67dfe8e), not
merged; a second branch compact-blocks-recompute holds one more commit,
the recompute variant, for the open decision. dune runtest passes; Init
(66150) and Lean (212552) check with 0 errors cold and warm, both
branches; cache_compare identical on Init (sessions 1, 64, all) and Lean.

- Measured: Init's blocks held 7.84 M terms for 5.78 M objects; 0.68 M
  objects are reached by two or more proofs of their module. They now go
  in the store, as Gruszka's MAIN holds every term not reached by one
  theorem alone: the load's walk decodes an object into the module's
  segment when a second proof meets it. Store terms Init 1.60 -> 2.28 M,
  Lean 7.20 -> 8.37 M. A proof then decodes to the same terms whatever
  its session did before, so relocation is one pass with no memo pages
  and the arena is still exactly the file decoder's.
- Cache format 2: block terms 6 words (object word gone). Init cache
  267 -> 185 MB, Lean 570 -> 431 MB. Warm, min/median of 5 against
  67dfe8e: Init -j 1 4.03/4.16 -> 3.89/3.95 s, -j 8 0.67/0.68 ->
  0.62/0.63; Lean -j 1 9.07/9.49 -> 8.72/9.10, -j 8 1.59/1.69 ->
  1.51/1.62. Cold -j 8 Init 1.45 -> 1.29 s, Lean 3.46 -> 3.32 s
  (medians). Peak RSS within 15 MB warm; with LEANOX_CACHE=off the load
  is 0.03-0.06 s longer and RSS +30 MB Init, +155 MB Lean.
- Open decision (the user's): recompute variant (format 3, branch
  compact-blocks-recompute): kind and operands only, the rest made again
  at relocation. Init cache 124 MB, Lean 330 MB; warm time between base
  and stored (Init -j 1 3.93/4.01 s, +0.6 G instructions over stored;
  a 7-run repeat put it 2-4% behind stored on Init -j 1).
  Table in FASTER.md, last section.
- tools/cache_compare now writes into a directory of its own (it failed
  on its temp file's name since `evict`).

## 2026-12-15 (night): caching eval_at measured, not kept; environments done

An agent measured caching eval_at (branch chain-memo, WIP e25fd76): 15-20%
of evaluations repeat, but each is cheap; the best variant (codomains in
check_chain) cut Lean instructions 2.5% with cycles within noise and Init
+2%, -j 8 slower: not kept. Init's remaining 2.03 M environments are
closures' frames (44%, their identity) and binders opening a free
variable (44%, infer's cache key): FASTER.md recommends no more
environment work; the remaining gap to Gruszka is elsewhere. Next:
re-profile the kernel by category against Gruszka with today's build
(FASTER.md's table predates casesOn/matcher shortcuts, runs and eval_at).

## 2026-12-15: beta without environments (branch fewer-envs)

State: branch fewer-envs off checkpoint/simp-index (7237f14), not
merged; dune runtest passes; Init (66150) and Lean (212552) check with
0 errors (LEANOX_CACHE=off).

- Counted where Init's 8.26 M environments came from (table in
  FASTER.md, last section): checking application spines 2.85 M new,
  beta 2.6 M, the matcher's argument environment 0.9 M, binders 1.1 M,
  trims 0.8 M. Only 18% of beta's arguments are unread, and Gruszka's
  ARG_SKIP alone (`bind`/`bind1`: placeholder for an unread variable,
  empty environment below a body that reads nothing of it) gave 3.4%
  fewer environments and no speed. Kept as `bind1` on the binder side.
- Built `eval_at`: a term in an environment extended by stack slots,
  evaluated without making it (variables read from the slots, closed
  terms in the empty environment, spines the same way, closures' frames
  straight from the slots via `frame_of`, shared with `trim`). Every
  beta (`apply_from`; `apply` is `apply_from` on one slot), the
  matcher's arguments and `check_chain` use it; `extend` is gone.
  Environments Init 8.26 -> 2.03 M, Lean 16.2 -> 5.6 M.
- Init cycles min -8% / median -12%, instructions -1.1%; Lean cycles
  -4.5% / -4.8% but instructions +5.8% (`check_chain` domains are
  evaluated again: `eval_at` results are not cached); check -j 8 Init
  1.15 -> 0.99 s, Lean 2.93 -> 2.66 s; Lean -j 8 RSS 1.33 -> 1.21 GB.
  Binding lazily at the first compound domain cut Lean instructions but
  was slower: environments cost more than the instructions.
- Next: cache `eval_at` results by term and the slot values read (no
  environment), and count the 2.03 M environments left.

## 2026-12-15: environments as runs (branch list-envs)

State: branch list-envs off checkpoint/simp-index (c024b1e), not merged;
dune runtest passes; Init (66150) and Lean (212552) check with 0 errors
(LEANOX_CACHE=off).

- Asked: environments as hash-consed cons lists (FASTER.md said Gruszka
  uses them). Built three list shapes as replacements; all lost on Init,
  one domain: plain cons cells +4% cycles (209 M walk steps for 33 M
  lookups), placeholders without cells +8%, skew-binary jump pointers
  +7%. Details in FASTER.md.
- Gruszka 0.3.5's environments are in fact runs in one slot pool, read
  in one index, appended in place when the parent ends at the top of the
  pool. Kept that: `lib/nbe.ml` environments are one kind of run (no run
  limit, no frame/run branch in `lookup`, no `collapsed` table). Init
  cycles min -0.8% / median -2.1%, Lean -2.5% / -2.8%, instructions
  -1.3% / -1.4%; check -j 8 Init 1.10 -> 1.07 s, Lean 2.80 -> 2.64 s.
- Next for environments: fewer of them (skip pushing an argument the
  body never reads; first-order recursor rules without an environment),
  not another layout.

## 2026-12-15 (evening): store cache merged

store-cache (76446bc, ad36e51) merged; test/dune sets LEANOX_CACHE=off
for the suite (it was writing Wide-*.store files into the user's cache
directory, one per temporary directory). All tests pass; Init and Lean
0 errors cold and warm. Warm check -j 8: Init load 0.046 s (was 0.24),
Lean 0.14 s (was 0.85), peak RSS Lean 808 MB (was 1.29 GB). Cold run:
Lean load ~5 s (decode every proof into blocks, write 570 MB).
Eviction: writing a cache removes the other caches of the same root
name (Store_cache.evict), so the directory grows with the roots checked.
Open:  blocks are 7 words a term and repeat
subterms shared between a module's proofs: recomputing mask, spine
length and latest at relocation (4 words) or sharing a module's common
terms would halve the file and the cold cost (the agent left this as a
decision: it trades the "relocation computes nothing" design).

## 2026-12-15 (late night): the store cache (branch store-cache)

State: branch store-cache off checkpoint/simp-index (1f651d9), not
merged; make test (dune runtest), IR oracle and front end pass; Init
(66150) and Lean (212552) check with 0 errors cold, warm and with
LEANOX_CACHE=off.

- `lib/store_cache.ml`: `check FILE.olean` gets its store from a cache
  file per root and search path ($LEANOX_CACHE, else the user cache dir;
  `off` disables). Terms and `latest` map (MAP_FIXED, private) into their
  reservations; tables by Marshal (+cases/matchers); each proof a block a
  worker relocates, sharing within a session by object word exactly as
  decoding does. `tools/cache_compare.exe FILE.olean [session]` checks
  every proof relocates to the same ids, words, latest and arena tables
  as decoding (Init: 45,588 proofs, sessions 1, 64, all: the same).
- Validity: writer identity (format + executable stat), every part's
  dev/ino/size/mtime/ctime, every import re-resolved, hashed header and
  body, bounds; any failure rebuilds (`test/olean.sh` covers missing,
  changed source, corrupt, truncated, off). Temp file + rename. Trust
  model in ARCHITECTURE.md.
- Numbers (FASTER.md, last section): warm load 0.05 s Init / 0.14 s
  Lean; Lean -j 8 2.39 -> 1.66 s total; kernel -j 1 -10%; peak RSS Lean
  -j 1 981 -> 421 MB. Cold run ~3 s extra on Lean (decode all proofs +
  macOS flushing 570 MB in `close`).
- Deviations: blocks are read with `pread` into a per-domain buffer, not
  mapped, so they never count in RSS and need no reader counts or page
  dropping (that machinery stays only on the files' path). Include dirs
  are not stat'ed: every import is re-resolved instead, which also sees a
  new file shadowing a module in a nested directory. A bug found on the
  way: the pread/pwrite stubs must root their bigarray across the
  released runtime lock (another domain's GC freed a buffer mid-pwrite).
- Next: smaller blocks (the cold run and disk), e.g. share a module's
  common proof terms in one block, or recompute mask/latest.

## 2026-12-15 (night): line rule complete; cheap walk (branch cheap-walk)

State: branch cheap-walk off checkpoint/simp-index (f765de0), two
commits, not merged; make test, IR oracle, front end pass; Init (66150)
and Lean (212552) check with 0 errors.

- Commit 1: .olean stores keep `latest` (by term id, store and arena: a
  parallel pass per module after "order"; `Proof.add` for proof terms;
  string literals count String, Char.ofNat, String.ofList). `Nbe.closed`
  now holds every declaration's terms to earlier lines whatever the
  inference caches answer; eval and delta need no test (lines strictly
  fall along any chain of unfoldings). Cost: ~+0.8% instructions,
  +15-50 MB peak.
- Commit 2: the load's walk keeps, per object, the set of the module's
  own constants below it, walking each proof object once per module; a
  theorem's deps are its type's plus its proof's own-module constants.
  Found on the way: realized theorems declared in two modules
  (e.g. `...split._unary.induct_unfolding` in Split.Pred and Split.Char);
  the loader kept the later, whose proof mentions constants of the
  earlier module ordered after it: now the first is kept when the two
  subsume each other.
- Result: smaller than hoped. Only 26% of walked objects were re-walks
  (7.83 M -> 5.79 M on Init), walk 0.49 -> 0.40 s on one domain; load
  -5% at -j 8, kernel unchanged, peak RSS about as before the line rule.
  Numbers in FASTER.md's last section.
- Next: per-object cost of decoding (`where`, checks), which the walk and
  the workers share.

## 2026-12-15 (later): the line rule rests on complete load deps (finding)

An agent checking the argument for a cheaper proof walk found that the
kernel does not check the line of every constant a declaration reaches:
`infer` answers from `w.infers`/`seen_in`, kept for the session across
declarations and keyed without `w.limit`, and the guard meant for that
(`closed`, testing `store.latest`) is inert for .olean stores
(`latest = Ints.make 0 0`). Eval and delta read constants without a line
check. So forward references and cycles are excluded today only because
the load's deps include every constant of every term, proofs included.
That holds now (sound), but any change to the deps must first make the
kernel's rule complete: give .olean stores `latest` (one bottom-up pass
per module after "order"; arena terms from their children in
`Proof.add`), so `closed` covers cache hits. Then the cheap walk (own-
module deps only) is sound. In progress on branch `cheap-walk`.

## 2026-12-15: lazy proofs merged (user's choice: merge, then win back speed)

State: checkpoint/simp-index; lazy-proofs (82e5d32) merged plus a reader
count per module so pages are never given back while another domain
decodes a proof of that module (macOS remaps the file over the same
addresses). All tests pass; Init and Lean 0 errors.

- Memory, check -j 8: Init ~690 -> 660 MB, Lean 1.55 -> 1.27 GB; -j 1:
  Lean 1.42 -> 0.95 GB. Store holds 1.60 M terms on Init (was 7.39 M).
- Cost: kernel +12-16% (workers decode proofs, ~70 ns an object; 0.42 s
  of Init's one-domain kernel), load not faster (the walk re-walks an
  object once per declaration reaching it).
- Next (the user asked to win the speed back): decode faster; walk each
  shared object once at load; shrink per-worker state (~25 MB each).
- Measured after the merge: the extra kernel time is decoding itself
  (12.7% of samples), not page faults (keeping pages resident: same
  time, 810 MB). Ideas in FASTER.md's last section.
- slean (the old `_ref/slean` build) rerun after lazy proofs, wall
  seconds best of 2: Init 1T 3.88 vs 5.54, 8T 1.22 vs 1.06; Lean 1T 8.96
  vs 11.18, 8T 2.92 vs 2.61. Still ahead of slean at eight threads.
- Kernel fragility found by the agent: Lean.Grind.CommRing.Mon.mul_k_eq_mul
  did not finish when proof terms did not share ids with the module's
  terms (same structure): the kernel's heuristics depend on sharing and
  cache state. Worth understanding.

## 2026-12-21: lazy proofs built (branch lazy-proofs)

State: branch lazy-proofs off checkpoint/simp-index (627a1ce), one
commit, not merged; make test, IR oracle, front end pass; Init (66150)
and Lean (212552) check with 0 errors.

- Theorem proofs are not decoded at load. `S.Thm p` indexes
  `store.proofs` ({source module; root object; size}); `Store.proof`
  decodes into the worker's `Store.arena` on first use in a session
  (check, unfold, `relevant`). One decoder, `Olean_store.Decoder`, a
  functor over the target (segment, walk, arena).
- The load walks each proof for its constants (same deps and order as
  before), stops at objects the module's types already decoded, and
  records those terms and every Name's constant; the arena's memo pages
  are seeded from that, so proofs share the module's terms. Without that
  sharing Mon.mul_k_eq_mul ran into hugeFuel (see FASTER.md).
- Mapped modules with proofs stay mapped, pages given back after the
  load walk and once the module's last theorem is checked
  (`Compact.drop`: macOS remaps MAP_FIXED, since MADV_DONTNEED/FREE do
  not drop private file pages there; Linux madvise).
- Session lifetime: `Nbe.reset` calls `Store.clear` (chunks back to the
  store's free list, tables cleared); wide supports of arena terms are
  per session (`arena_wides`); `masks` holds only bit masks.
- Peak RSS: Init -j 8 686 -> 635 MB, -j 1 609 -> 462; Lean -j 8 1550
  -> 1219, -j 1 1416 -> 949. Kernel +12-16% (decode moved in); load
  unchanged (the walk costs what decoding did). ab.sh Init: cycles
  +13%, instructions +9%.
- Next: a cheaper walk; per-worker state at 8 domains (~25 MB each).

## 2026-12-20 (later): lazy proofs chosen (user), designed and bounded

The user chose lazy proofs (Gruszka's design) over a compact term layout
(which would save 5-20%). Bound, design and steps are at the end of
FASTER.md ("Lazy proofs, bounded and designed"): peak RSS Init 720 -> 350
MB, Lean 1.78 -> 1.09 GB with proofs not decoded; theorem unfoldings are
rare. Key decision: no branch in `node` (measured +5%); one reserved
index space, store in the prefix, worker chunks above from an atomic
counter. Step 1 done (store in a reservation, Ints.reserve, flat);
next step 2: the chunk allocator and S.Thm holding a proof reference
decoded by the worker. Note: Bigarray's CAML_BA_MAPPED_FILE finalizer
aborts outside the Unix library; reservations are CAML_BA_EXTERNAL with
a Gc.finalise unmap.

## 2026-12-20: .olean files mapped, unmapped per module after decoding

State: branch checkpoint/simp-index, olean-mmap merged (1330ccc); make
test, IR oracle, front end pass; Lean checks with 0 errors.

- Compact.part.data is a mapped bigarray (Unix.map_file) read through
  Compact's checked readers (u8/u16/i32/i64/word/sub/contents); one
  reader for the loader and the IR runtime. Olean_store.decode releases
  (munmap, C stub lib/compact_stubs.c, length set to 0 first) each
  module's parts right after decoding it: only the owner of an image may.
- Peak RSS, check -j 8: Init 985 -> 680 MB, Lean 3.08 -> 1.70 GB (1
  worker 1.45 GB). Lean load +5-10% wall on 8 domains (page faults);
  cycles -3%. Gc.compact after load measured and not kept (150 ms).
- Next for memory (FASTER.md): the peak is now decoding: per-module node
  buffers plus the assembled store copy. Decode into the final array (or
  release segment buffers as assembled) to reach the store plus modules
  in flight. Gruszka: 167 MB Init, 324 MB Lean.

## 2026-12-14 (night): casesOn and matchers reduced directly (from Gruszka)

State: branch checkpoint/simp-index, committed; make test passes, Init
and Lean check with 0 errors.

- b837a00: `Store.cases_of` recognises a casesOn from its value (recursor
  applied in order, minor wrappers dropping the induction hypotheses);
  `Nbe.unfold` applies the picked minor premise directly. Rule selection
  is one function, `with_rule`, shared with `reduce_rec`.
- 1e64d41: `Store.matchers_of` (a body that is a casesOn application);
  unfolding evaluates only the major premise and the picked minor.
- Together on Init, one domain: instructions 43.45G -> 38.61G (-11%),
  values 8.37M -> 6.75M, unfoldings 1.95M -> 1.58M. Lean: 92.4G -> 85.2G.
  Cycles are noisy (machine loaded); re-measure with tools/ab.sh when
  quiet and update FASTER.md's head-to-head table.
- Redesign phase B merged (5b80523): Ir_value is Lean_obj. Numbers Z.t;
  strings OCaml strings; constructors mixed blocks (fields, scalar words,
  one trailing identity word claimed by C CAS); host values (Float,
  Array, Bytes, Closure, Cell, Thunk, Foreign, Packed region objects) as
  an extensible variant. Floats are host values because flat float
  arrays are on. Lean_obj.t is abstract with kind `value non_float`
  (else arrays take the float-checking path, 10% slower). Tags read from
  the header inline (%get_header). set_tag fails clearly (unreachable:
  every object is shared). Interpreter bench 4.86 -> 4.29 s; --values
  AOT 3.66 -> 3.19 s; front end at parity. All tests pass after merge.
  Next for the runtime: compiled code reading fields directly once
  regions are frozen in OCaml format (step 4), and the memory plan in
  FASTER.md (map .olean files; free decoder memos; compact after load):
  1.03 GB -> about 200 MB expected on Init.
- 8b0b6e2: decoder memos from a pool (-40 MB peak). Measured phases on
  Init with one decoding domain: the file strings 346 MB, then per-module
  node buffers +280 MB at decode, the final store +146 MB at assembly;
  freed heap is never returned. Running: an agent mapping the .olean
  files (branch `olean-mmap`, worktree under .claude/worktrees). After
  it: avoid the assembly copy (decode into the final array) so the peak
  is the store plus the modules in flight.
- Unfoldings compared per constant with Gruszka (its `knobs` build at
  ~/src/lean/gruszka/target-knobs, `SK_UNFOLD_HIST=1`): our extra ones
  are repeats lost at session resets; larger sessions cut them below
  Gruszka's but cost more cycles (cache). The lever is a smaller working
  set (value and environment size), see FASTER.md.
- Next kernel ideas from Gruszka's tc.rs (~/src/lean/gruszka/src/kernel):
  see its other "direct" paths (rec_rule, unfold_raw, delta_info),
  hash-consed list environments (bound in FASTER.md).

## 2026-12-14 (late): Gruszka comparison; Ir_value abstracted

State: branch checkpoint/simp-index, everything committed. make build,
make test and the IR oracle pass after the merge below.

- **Ir_value is abstract in practice** (merge of `ir-value-abstraction`,
  1da9c43): no module outside lib/ir_value.ml builds or matches `value`'s
  constructors; access is `of_z/to_z`, `of_string`, `tag`, `field`,
  `scalar`, `set_field`, `classify` (generic code only), etc. This is
  phase A of redesign step 2. **Next (phase B):** reimplement Ir_value over
  `Lean_obj` (lib/lean_obj.ml: Nat = Z.t, String = string, constructors =
  mixed blocks tagged by ctor index, built at run time by the C stub
  `leanox_alloc_ctor`; host values as an extensible variant). Then
  `ir_aot --values` code and the prototype runtime (tools/aot/rt) become
  one backend, which measured 13x the interpreter on the bench.
  lib/ir_value.mli now makes `value` (and `packed`) abstract: the
  compiler enforces it.
  `ir_aot --values` output (tools/aot/values, gitignored) must be
  regenerated after interface changes (ir_aot emits the new calls).
- **Gruszka** (~/src/lean/gruszka, built by the user; counters build in
  target-cnt): about 2x our kernel on Init and Lean at 1 and 8 workers, a
  tenth of the memory (FASTER.md, table). Same values made (7.65 M vs
  8.37 M on Init). Tried and NOT kept: environment first child beside it
  (flat), lazy arguments (82% of thunks forced; 6.06 s vs 4.5 s),
  env_run 4 and 16 (8 is best). Profiles compared (FASTER.md): our
  environments 1.06 s vs 0.26 s and evaluation 1.59 s vs 0.55 s are the
  gap. Next idea there: Gruszka's hash-consed linked-list environments
  with trimming; the counters say 10.1 M pushes copy 33.2 M values and
  52 M lookups, 11.7 M of them at index 9 or deeper, so a plain list must
  keep deep lookups cheap (trim to support first).
- slean is in ~/src/lean/slean (newer than our comparison table).
- All of Init (668 modules) builds on LeanOx equal to Lean (3299 s, 8
  processes). Compiled front end over Ir_value passes front-end tests
  (41.5 s vs 46 s interpreted; build 570 s).

## 2026-12-14: what the redesign is worth, measured

- `Varray` is one polymorphic module for the interpreter and compiled
  code, locked by one compare-and-set; region arrays are frozen behind a
  reader.
- `Ir_eval` exposes its value operations (`field`, `scalar`,
  `set_scalar`, `tag`, `the_obj`) and a registry of compiled functions
  (`Ir_eval.register`): a machine runs a registered function in place of
  its IR. `ir_run`'s main is `Ir_main.main`.
- `ir_aot --values --emit ROOT DIR` compiles over `Ir_value` and writes a
  runner (`DIR/aot_run.exe`: `ir_run` with the functions registered).
  Everything compiled code does not define goes through the machine, so
  initializers, constants and evalConst work unchanged.
- Bench n=100000: interpreted 4.80 s, compiled over `Ir_value` 3.53 s,
  compiled over OxCaml values 0.36 s. Front end (`compileFile`, 11,751
  functions, 239 units, 570 s to build): front-end test 41.5 s against
  46.0 s interpreted, all equal. So the representation is the redesign's
  win (about 10x); removing interpretation about 1.3x.
- Next: the interpreter and runtime functions over OxCaml values (GOAL.md,
  redesign step 2).

## 2026-12-14: all of Init on LeanOx

- `test/init_build.py ... 8 Init`: 668 of 668 modules equal to Lean, 0
  different, 3299 s on 8 processes.
- Bench on the idle machine, AOT in units: 350-385 ms (min 350) over five
  runs; one file was 392 ms. Splitting into units costs nothing measurable.

## 2026-12-14: AOT compiles in units; Init on LeanOx

- Full `Init` build on LeanOx: 441 of 668 modules equal to Lean, 1
  different (`Init.Data.String.PosRaw`: the kernel bridge did not know
  `String.ofList`, a name the kernel introduces for string literals; now
  built from its components). Rerun in progress.
- `tools/ir_aot --emit ROOT DIR` writes one unit per Lean module, with
  modules that call each other through exports merged (strongly connected
  components), and functions within a unit in strongly connected groups.
  The runtime is its own library, `tools/aot/rt`. `--stub` replaces the
  runtime functions by typed stubs, to measure compiling.
- The front end as one file did not compile in 40 minutes (16 GB); as 235
  units it compiles in 85 s (4.7 GB peak). Compiling all of Lean ahead of
  time is practical.
- Out-of-heap blocks with `NOT_MARKABLE` headers, mixed layout included,
  survive full collections and compaction (scratch test): frozen regions
  can be OCaml's own format.
- Bench: 392 ms with sound version arrays (one file, idle machine); 513 ms
  as units on a machine busy with the Init build: compare interleaved.

## 2026-12-14 · Runtime redesign: AOT prototype, 15x over the interpreter

- User: "Start the redesign".
- Workload `$S/pr/Bench.lean` (`bench n`: 100k names `Lean.Meta.Simp.x{i%97}.i`, Std.HashMap, NameMap, quickLt), exe `bench` for native timing.
- `tools/ir_aot.ml`: `--list ROOT` (functions reached, runtime functions with IR signatures; an extern Lean exports code for is followed), `--emit ROOT FILE` (OxCaml: one `let rec` group, f_N per function, nullary object functions cached in `consts`, join points as local functions, `case` on `Aot_rt.tag_of`, shapes `s_N_K` as variants with inline mixed records whose constructor index is the Lean tag, views `v_I` for a word at absolute field index I, sub-word scalars by shift/mask, Num to immediates/`big_k` Z constants/int64 literals).
- `tools/aot/aot_rt.ml`: values (immediates, Z.t Nats, mixed-block ctors, `word` box for UInt64/USize/Float, `arr`, `clo`), 63 runtime functions reusing `Leanox.Hash64` and `Ir_runtime.char_at/chars/push_char` (Hash64 now exported from `Leanox`). Arrays updated in place (prototype: unsound when shared); ptrAddrUnsafe a counter.
- `tools/aot/dune`: `aot_bench` over the generated `bench_gen.ml` (gitignored).
- Results (n=100000, same machine state): AOT 0.30 s, interpreter 4.6 s, native Lean 0.15 s; outputs equal (2729021). n=20000: 39 ms vs native 18 ms.
- Open design points listed in GOAL.md.

## 2026-12-14 · test/init_build.py; the bound for compiling IR ahead of time

- `test/init_build.py RUNNER OUT JOBS MODULE...`: builds Front once (Lake), reads imports from the pinned sources, schedules modules in dependency order on JOBS processes (one LeanOx process per module, as Lake), each importing LeanOx's own outputs; Lean does the same in OUT/theirs; prints per-module times and "same"/"DIFFERENT".
- Run: Init.Data.List.Basic, Init.Data.Nat.Basic, Init.Data.Array.Basic → 45 modules, 45 equal, 309 s on 6 processes (LeanOx 15–35x Lean per module).
- Bound from the 2-domain sample of Basics: dispatch group (Ir_eval body/expr/run/invoke/arg/strip, Array.make, caml_c_call, _tlv_get_addr) 46%, GC 16%, IO 5.5%, hash/compare 4.7%, Zarith 4.7%, regions 3.9%, other 19%. AOT over today's values ≤ 1.8x; the gap needs a value-representation redesign together with AOT. Decision left to the user.

## 2026-12-14 · Init chain on LeanOx

- Scratch driver (`$S/prelude/chain.sh MODULE...`): copies 4.36 sources into ours/theirs, `lean -o` in theirs, `Front`'s `compileFile` on LeanOx in ours (LEAN_PATH = ours, so each module imports LeanOx's outputs), diffs messages.
- Init.Coe 2.8 s (Lean 0.1), Init.Notation 61 s (1.9; 30 M steps), Init.Tactics 44 s (1.4), Init.SizeOf 4.1 s (0.1), Init.Core 28.5 s (1.2): all messages equal, all .olean written. No new coverage failures.
- Next decision (asked of the user): bound an ahead-of-time IR → OxCaml compiler first, or build the parallel module scheduler and accept the current speed.

## 2026-12-14 · Init.Prelude compiled on LeanOx

- Lean's front end on LeanOx compiles the 4.36 `Init/Prelude.lean` (module `Init.Prelude`, `prelude`): no messages (as Lean), writes .olean/.private/.server/.ir (3.6 MB olean vs Lean's 3.4 MB; .ir bytes differ, .ir.sig equal). 28 s vs Lean 1.2 s; 56 M steps.
- Fix: `Primitive.check` accepts an axiom of the reference type for any reference kind (the elaborator's `addAsAxioms` before `Nat.add`, `Nat.ne_of_beq_eq_false`, …; the reference is a model). `test/primitive_test.ml` states the new rule (axiom of the reference type accepted; wrong type or arity refused, axiom or not).
- Front-end test: fixtures are modules (dotted names → paths; source from data/front or the toolchain's `src/lean`); `Init.Prelude` with `Init.Prelude.use.lean` (pp.all checks, `rfl` on Nat.add, `#print axioms`): Lean importing LeanOx's Prelude prints the same as with its own. Test now 46 s.
- Pitfall: `lean --print-prefix` outside a pinned directory gives elan's default (4.37) sources.
- Next: the rest of `Init`, many modules at once on LeanOx (Lake-like scheduler over the import graph), comparing with `lean -o`.

## 2026-12-14 · Kernel bridge: init_quot

- `Ir_kernel.quotient`: Quot, Quot.mk, Quot.lift, Quot.ind built with Lean's own constructors (`mkBVar`, `mkForallEx`, `mkAppEx`, `mkConst`, `mkSort`, `mkQuotValEx`), binder names and kinds exactly as Lean's kernel (taken from `repr` of Init's constants); refuses without `Eq`; then `Kernel.Environment.markQuotInit`. LeanOx's `Quotient.check` checks them; the four are decoded on successive lines (`decode_new ~sequential`), each seeing the previous.
- Front-end fixture `Quot.lean` (`prelude`, Eq, `init_quot`, pp.all checks, theorems using Quot.lift's reduction and Quot.ind): messages equal Lean's; Lean importing LeanOx's .olean prints the same.
- Next: compile `Init.Prelude` itself on LeanOx, then `Init` in parallel.

## 2026-12-14 · Runtime-call fast path: no gain

- Tried passing runtime-call arguments through unchanged when all are relevant and none packed (skip `strip`): 6.9–7.1 s vs 7.0 s. Reverted.
- Conclusion recorded in GOAL.md: the interpreter's remaining cost is spread (dispatch ~27%, GC ~20%, C calls ~15%); the next step worth taking is bounding an ahead-of-time IR → OxCaml compiler with unboxed scalars (Lean compiles IR to C the same way), rather than more evaluator tuning.

## 2026-12-14 · IR-level profile of the front end (measurement only)

- Temporary instrumentation (reverted): time per runtime function, calls per compiled function, on `Basics.lean`.
- No single hot spot. Self-heavy externs are tiny primitives called millions of times: `Nat.add` 2.8 M, `Nat.decLt` 2.5 M, `Array.size` 2.3 M, `ptrAddrUnsafe` 2.2 M, `UInt64.shiftRight` 2.1 M, `Array.ugetBorrowed` 1.3 M, `UInt64.xor` 1.3 M, `USize.land` 1.1 M, `Name.beq` 1.0 M. Each goes through an argument list, `strip`/`view`, a list-matching native and an option.
- Hot Lean code: `Name.quickCmpImpl` 0.88 M calls, `Trie.upsert` loop 0.51 M (token table), `Name.quickLt` 0.39 M, `NameMap.find?` 0.34 M, `Kernel.Environment.find?` 0.32 M, `FilePath.normalize` 0.2 M (path normalization per lookup), parser `andthenInfo`/`epsilonInfo` 0.13 M.
- A per-call `Array.make`-free calling convention (caller writes the callee frame) measured 1%: not kept.
- Next: a calling convention for natives by arity (no list, no option) shared by all of them, so the hot primitives are one closure call; that is the general form of the remaining overhead, not a list of special cases.

## 2026-12-14 · IR frames by lexical depth, static join points

- Profiled `Front.compile` on `Basics.lean` (`sample`, per-thread): the main thread waits on the elaboration task, ~1.4 cores busy, critical path is interpretation; GC pace (`o=`) no change; LEANOX_MAX_DOMAINS 4 best (7.7 s) vs 18 (8.5 s; STW minor GC barrier across domains). C calls (`_tlv_get_addr` on macOS, `uniform_array_make`) ~15%.
- Instrumented (not kept): 21.5 M calls, frames 476 M words (avg 22; 419 k over 128 words) because frame = max var index + 1.
- `Ir_eval.resolve`: slots by lexical depth (`scope = {slots; depth; joins}`); case branches share; join params bound at the Join, its body after them; `Jump` carries the `join` record (no per-call join table, no Join step). Variables out of scope fail at resolve time.
- Basics: 8.0 s → 7.0 s run, max RSS 3.0 GB → 1.8 GB. Oracle ×2, front-end test, make test pass.
- Kernel.check/whnf/isDefEq stay open: kernel terms keep no binder names/info, so results can't be Lean's Exprs; only grind's `checkWithKernel` reaches check (ok/error only).
- Next for speed: per-call arg lists and `strip`/`view` for externs; C-call cost of `Array.make`; an IR-level profile to find hot Lean functions.

## 2026-12-14 · runInit

- `Lean.runInit` (`Ir_env.run_init`): `define` the initializer from the environment, run it (nullary value or closure applied to the world), and `context.set_initialized decl v` (program `initialized` table under `values_lock`, and this machine's fn becomes `Constant`). Unit initializers go through `evalConst` already.
- Front-end test fixtures may have dependencies compiled by `lean -o` first (`LEAN_PATH` = the work dir for both sides); `InitUse` imports `Inits` (a ref, a string and a unit initializer), output equal. dune deps: `(glob_files data/front/*.lean)`.
- Reach 16 open (Cadical 10, Dynlib 3, Windows 2, Kernel.check); census 201.

## 2026-12-14 · Front-end test

- `test/front_end.py` (oracle alias): Lake builds `test/data/front/Front.lean` (`Front.compile`: runFrontend with `oleanFileName?`, file/module/olean from `LEANOX_FILE`/`LEANOX_MODULE`/`LEANOX_OLEAN`); for each fixture (`Basics.lean`: t1 + t4) LeanOx's messages equal `lean -o`'s, and `lean` importing LeanOx's `.olean` prints what it prints importing its own (`Basics.use.lean`). Each work directory carries `lean-toolchain`: elan's default in a temp dir is 4.37, which both `lean` and Front's `lean --print-prefix` would pick. 11 s.

## 2026-12-14 · CompactedRegion.save: LeanOx writes .olean files Lean imports

- `Ir_region.save` writes a runtime value graph with `Compact_write` at base = Name hash (`u64_of key 0`, anonymous 1723) urem 0x7f0000000000, 64 KiB aligned (as `Lean_hash.base`); memo by `address` (sharing by identity; Compact_write also hash-conses ctors and strings); Packed values copied (`view` for non-ctors); Nat via `Compact_write.nat`, small negative Int as the boxed 32-bit pattern, Float as a boxed 8-byte ctor, ByteArray as sarray 248 width 1, Thunk 251 (value, null closure); closures and other kinds fail loudly. `Compactor {written; next}` chains parts (next = end rounded to 64 KiB, as olean_write). allowClosures=true is refused.
- Scratch `Dbg.compileFile` (`LEANOX_FILE`, `LEANOX_OLEAN`, `LEANOX_MODULE`): runFrontend with `oleanFileName?`. t1 compiled on LeanOx (5.9 s) → `T1M.olean` 184 KB (Lean's 170 KB); `lean` importing it prints the same as importing Lean's own (md5 equal) for #eval/#check/#print axioms.
- Probe `regionSave`: save, chained second part sharing objects, read both back: equal to Lean.
- Reach 17 open (Cadical 10, Dynlib 3, Windows 2, runInit, Kernel.check); census 202.
- Next: a test that compiles a module on LeanOx and imports it with Lean; `runInit` (user `initialize`); then compile a real package (Lean's own `Init` needs `prelude` + quotient declarations).

## 2026-12-14 · Front end 3× faster: precise stuck detection, IR decoded on demand

- Sampling t1 (`sample PID 10`) showed every thread idle and the collector domain asleep in its spacing pause: the front end waited on dropped promises, and `stuck ()` was true in gaps between jobs, so collections ran early, found nothing, and spaced the needed one 9× its 1.3 s later. Now `queued` counts queued jobs (`push` incr; `take` incr busy then decr queued), `stuck = busy=0 && queued=0 && waiting>0`, a fiber's continuation pushes its resume before ending its wait, and a main-thread wait is ended by the filler (`on_fill … decr waiting`). t1: 16.1 s → 5.0 s run. 20/20 8-domain runs of droppedPromises/tasks/timers equal the 1-domain output.
- The linked program was 700 MB of decoded IR; a full collection cost 1.1 s before anything ran. `Ir.t.decls` is now `entry iarray` (`id`, `decode`), indexed at load (`Ir.index`, names from the module's table, decode under a per-module lock); the files stay in memory (387 MB of strings, one block each). `Ir_eval.program` keeps `decls : entry` and a shared `decoded` cache (`compiled_decl`). Tools use `Ir.decoded`. Link 1.4 → 0.6 s, full collection 1.5 → 0.7 s.
- t1 5.5 s, t4 8.0 s wall (were 19.6 s, 23 s). Remaining: 0.6 s link, 0.6 s init, 0.7 s one full collection (31–58 promises the elaborator drops), evaluation. Next for speed: map .ir/.olean files instead of reading (Compact over bigarrays), then profile evaluation.

## 2026-12-14 · Nested inductive types

- `Ir_inductive.build` works over **families**: the declared types, then one per nested occurrence (`J As` with As mentioning the block, J's whole mutual block added, J's level params instantiated with `Lean.Expr.instantiateLevelParams`, parameters instantiated syntactically), discovered while processing each family's constructors' fields in order, as `Recursor.analyze` does. Aux recursors are `Main.rec_k` (`Name.appendIndexAfter`). `family_of` matches name, levels (`levels_eq`), parameter args (`Ir_expr.equal ~binders:false`), arity, and no block occurrence in indices. The family count is checked against LeanOx's `nested` before building. `build` takes `~find` (ConstantInfo lookup in the kernel env).
- Kernel messages no longer say "(kernel)" twice: Lean adds the prefix.
- Probe `inductiveAdds` gains a tree nested in `L` and a type nested twice (`L (L R2)`): constants identical to Lean's (`Tr.rec_1`, `R2.rec_1`, `R2.rec_2`).
- Scratch `$S/pr/t4.lean` (namespaces, class/instance, structure extends, deriving, fib, well-founded gcd with termination_by/decreasing_by, mutual even/odd, nested Tree with structural recursion, macro, notation, decide, omega, #print axioms, #check @Tree.rec, 6 #evals): output identical to Lean's, 21 s.
- Probe `timers`: compare the reset timer's wait with 5×ms (true ≈ 6×ms, without reset 4×ms): `monoMsNow` rounds down, and an 8-domain oracle run read 59 ms once.

## 2026-12-14 · evalConst, inductive types and casesOn in the kernel bridge

- **evalConst** ([lib/ir_env.ml](lib/ir_env.ml)): `Ir.Decls` is now a functor over `Decode.OBJECTS` (`Ir.Compacted` for `.ir` files; `Ir_env.Decls` over runtime values via the new `Ir_objects`, moved out of Ir_kernel; `OBJECTS` gains `array`). The program gains a `defined` table (`Ir_eval.define`, `find_decl`; `fn.decl` mutable, re-resolved when a name was looked up before being defined). `context` gains `decl`, `compiled_in` (the module the program compiled a name from) and `define`. Rules: compiled code is used only if `getModuleIdxFor?` names the same module (the program links every `.ir` on the search path, e.g. Probe's own `Point`); declarations differing from the program's under the same name, and their callers (fixpoint), get a fresh version `name\000k` (`Ir.rename`). Nullary → value, else closure. Unknown → `Except.error "unknown declaration 'n'"`.
- **Inductive types** ([lib/ir_inductive.ml](lib/ir_inductive.ml)): builder (locals as fvars `_ind_fresh.k`, `bind` via `Ir_expr.abstract` + `Lean.mkForallEx/mkLambdaEx`) following slean's `inductive.rs` (`mk_rec_infos`, `mk_rec_rules`, `declare_recursors`, `infer_implicit` = `Lean.Expr.inferImplicit _ big false`). Types read syntactically (Lean whnfs): a difference fails LeanOx's check. `Ir_kernel.analyze` decodes the types/constructors (placeholder flags), runs `Recursor.generate` with a checker whose decl is the main type at line 2, and returns elim param / k / flags. The final block (types, constructors, recursors) is decoded and every decl checked (`Kernel.verdict` → `Inductive.check` → `Recursor.validate`). Nested types fail with "not supported yet".
- **mkCasesOnImp** (`Ir_inductive.cases_on`, port of cases_on.rs), safety from `ConstantInfo.isUnsafe` of the constants used.
- Probe `inductiveAdds`: 9 inductive declarations (enumeration, recursive, parameter+universe, K, indexed Prop family, reflexive, mutual, two refused), every constant printed with `dbgToString` (binder names, infos, flags, rules) plus `casesOn`: identical to Lean's.
- A task that raises prints `LeanOx: a task failed: …` with the backtrace (`OCAMLRUNPARAM=b`): Lean never fails a task, so this is always LeanOx's error, and the waiter may only see a dropped promise.
- Front end: scratch `$S/pr/t1.lean` (inductive, structure, deriving Repr/DecidableEq, match, cases, induction+simp, three #eval) prints exactly Lean's output via `frontFile` (Dbg.lean: `LEANOX_FILE=t1.lean ir_run --init Lean frontFile 0`) in 17.5 s.
- Reach: 18 open externs (Cadical 10, Dynlib 3, Windows 2, runInit, Kernel.check, CompactedRegion.save). Census 203 open.
- Next: larger files (namespaces, classes/instances, `initialize`, mutual/well-founded recursion), nested inductives (`elim_nested_inductive`), quotients; then profile the 17 s.

## 2026-12-14 · Kernel bridge, shared decoder, runModInitCore, thread-safe arrays

- **One decoder** ([lib/decode.ml](lib/decode.ml)): `Decode.Make (O : OBJECTS)` decodes Name/Level/Expr/ConstantInfo into `Env.decl`; `Olean_decode` is its compacted instance (`Objects`, pointer keys; `names.ctx` replaces `names.image`; decoder `label` replaces `src`; `header src ptr` wrapper). `native-list-lookup` (uses this loader) 10.5–11.9 s after vs 11.0–12.7 s before: no regression. `olean_store.ml` remains a separate tuned decoder of the same format (for `leanox check`): a DRY debt to weigh with measurements.
- **Kernel bridge** ([lib/ir_kernel.ml](lib/ir_kernel.ml)): runtime-value instance `Values` (key = address lsr 2), per-domain decoders with interleaved shared arenas (stride 2^16, fails loudly beyond), names back-table (string → Name object, via the decoder's new `on_name`), constant cache by ConstantInfo object. `add` checks duplicates (`alreadyDeclared`), checks safe declarations with `Kernel.verdict` against an `Env` whose `fallback` reads Lean's `Kernel.Environment.find?` (unsafe/partial use refused), then folds Lean's private `Kernel.Environment.add`. Checked declarations get `line=1` (found constants are line 0). `required` primitives computed once against the pinned reference (mutex, not Lazy: Lazy raced across domains). Elab variants go through `Environment.toKernelEnv` and `updateBaseAfterKernelAdd`. Quot and inductive declarations return `other "... not supported yet"`.
- **runModInitCore**: `context` gains `initialize : string -> bool`; `Ir_runtime.module_of_symbol` reads the symbol with Lean's `Name.demangle?`. `Ir_eval.initialize_module ~startup` (IO.initializing only at startup); `init_lock` serializes initializations, `values_lock` guards `initialized`; a nullary declaration resolved before its module was initialized still gets the value.
- **Thread-safe persistent arrays**: the oracle caught `mkEmptyEnvironment` on 8 domains corrupting the shared `envExtensionsRef` array (`Array.mapMUnsafe` updates; rerooting mutates cells). Each family now has a lock (`cell.lock`, `Varray.locked`); `Frozen` region arrays read without it.
- `Clear` (from `dec`) no longer spends fuel. Importing `Lean`: 4.9 s, 96 M steps (was 9.4 s).
- Probe gains `kernelAdds` (9 declarations: axioms, definitions, a type mismatch, a non-Prop theorem, a duplicate, an unsafe axiom and its safe use, a universe-polymorphic definition), equal to Lean.
- Front end: `runFrontend` on `def x : Nat := 1 + 1 / #eval x / theorem / #print axioms` now stops at `evalConstCore` (#eval). Next: evaluate IR decls from the environment (`Lean.IR.findEnvDecl`): decode `Lean.IR.Decl` runtime values (share `Ir.decode_decls` through the object view), machines whose lookup falls back to an environment, closures that keep it.

## 2026-12-14 · Front end runs to the kernel: init all of Lean, dropped promises, bounded arrays

`Lean.Elab.runFrontend` on a one-command file now parses and elaborates until it calls `addDeclCheck` (the kernel bridge, next). Three general fixes got it there:
- **Persistent arrays bounded** (`Ir_value.Varray`): `Root of buffer * count`; once the differences against a buffer reach its length (min 4), the next update copies into a fresh root; growth also detaches. Old `PersistentHashMap` node versions had been 20–44k differences away from 32-slot buffers: initializing `Lean.Elab.Frontend`'s closure took 80 s, all of `Lean` now 0.55 s.
- **`ir_run --init MODULE`** initializes a module first, as a program linking it does; the front end needs `--init Lean` (its elaborators register from modules outside `Lean.Elab.Frontend`'s closure, e.g. `Lean.Elab.Declaration`). The `initialized` count line is flushed.
- **Dropped promises** (`Ir_task`): the finaliser mechanism (`drop`/`drain`, which ran only on the registering domain, so idle workers never noticed) is replaced by a weak table of unresolved promises; `busy` (workers in a job) and `waiting` (blocked main waits plus suspended fibers) define `stuck`; a worker finishing or suspending a job and a main wait call `request_collection`, which wakes a collector domain (started by atomic flag): minor collection and sweep, then if nothing found a full one, spaced to ≤10% of time. `LEANOX_GC_TRACE=1` prints the counts. The evaluator's new `Clear` (from `dec`/`del`) makes dead frame slots collectable; without it a dropped promise stayed reachable from its frame.
Probe gains `droppedPromises` (main thread and pool task), equal to Lean; oracle clean 4/4 and 20/20 repeated runs on 8 domains. Front-end probe (scratch Dbg.lean `frontProbe`, a `prelude` file): `--init Lean` 0.55 s, run 9.9 s to the kernel call with 6 minor and 1 full collection, so the time is evaluation, to profile.

## 2026-12-14 · importModules runs

With compacted regions read in place, Lean's own `importModules` runs on the IR runtime unchanged: `Init.Prelude` (2,352 constants), `Init` (66,150 constants, 668 modules) and `Lean` (212,552 constants, 2,419 modules) give the same constants, types and module counts as Lean. Time: `Lean` 9.4 s of evaluation, 95 M steps, 1.5 GB RSS; Lean's whole `lean R.lean` run takes 2.0 s. Probe gains `imported` (import `Init.Prelude`, the n-th constant by name with its type and module index), equal to Lean. Next: the kernel bridge (`Kernel.Environment.addDeclCore`) and `runFrontend`.

## 2026-12-14 · Compacted regions read in place

Decision recorded in GOAL.md (user, 2026-12-14): run Lean's own compiled front end on the LeanOx runtime with LeanOx's kernel.

`Lean.CompactedRegion.read`/`free` ([lib/ir_region.ml](lib/ir_region.ml)) load a part once per process (registry by path) and return its root as the new `Ir_value.Packed {region; at}`, `region = {part; deps}`. Measured first: an eager forward-sweep decode of all Init/Std/Lean parts took 28.4 s (1 domain) / 14.4 s (8) and 9.4 GB RSS, so it was replaced by in-place reading: 1.64 s / 0.16 s and 1.7 GB (the file bytes), walking all 524,698 constant names. `Ir_value.Region` reads pointers (odd = scalar, else an object in the part or a dependency), tags, checked shapes, fields, scalar areas and array lengths. `view` decodes one level (ctor with packed fields and its region address as id; array as a `Frozen` varray root, copied on first update; ByteArray/FloatArray; string; bignum; thunk); compacted refs and tasks fail loudly. `leaf`, `tag_of`, `field_of`, `scalars_of`, `u64_of`, `u8_of`, `is_ctor`, `same` (identity across reads). The evaluator reads Case tags, fields and scalars of packed values directly (`read_scalar` now takes bytes, start, length) and views extern arguments. Ir_expr/Ir_mvars go through the helpers and `same` instead of `Obj` patterns and `==`. Fresh addresses are now 4 mod 8, disjoint from region objects. `Compact.bignum` (signed, shared with `literal_nat`). Probe gains `oleans` (Lean's `readModuleData` of Init/Prelude: counts, names, a type's `dbgToString` and hash), equal to Lean. Open externs 210, reached by the front end 24.

## 2026-12-14 · Module initialization

`Ir.t` gains `imports` and `inits` (`Ir.init_entries` reads `Lean.builtinInitAttr` and `Lean.regularInitAttr` entries, (decl, initFn or anonymous), from the .olean main part and the .ir, deduplicated). `Ir_eval.program` gains `modules` (by name, from the path under a search directory), `owner` (decl to module), `initialized` (decl to value) and `started`. `Ir_eval.initialize m root` runs the import closure in order, each module once, calling init functions with the world argument and storing ok values; an error fails with `IO.Error.toString`. `lookup` gives initialized declarations their value; `Ir_os.initializing` is true meanwhile. `ir_run` initializes the modules of the called functions before running calls, reports `init` time, and with LEANOX_INIT_COUNT=1 prints module and value counts. Before this, every `builtin_initialize` reference (e.g. `envExtensionsRef`) reached `unreachable`; now `mkEmptyEnvironment` works and adding a declaration reaches `Lean.Kernel.Environment.addDeclCore`, the kernel bridge. Probe gains `initialize` declarations and `initialized`, equal to Lean.

## 2026-12-14 · TCP sockets

`Ir_async` gains Std.Internal.UV.TCP.Socket (all 17 operations): nonblocking descriptors created on bind/connect for the address's family (options such as noDelay queued until then), one-shot read/write watchers on the loop, promises of `Except IO.Error _` (error tag 0, ok tag 1), recv up to min(size, 1 MiB), EOF as none, cancelRecv/cancelAccept resolve the pending promise to none, SO_REUSEADDR on bind as libuv does, keep-alive delay through a C stub (`leanox_keepalive`, TCP_KEEPALIVE on macOS, TCP_KEEPIDLE elsewhere), SIGPIPE ignored when the loop starts. Addresses: SocketAddress v4/v6 tag 0/1, each obj [ip array] + u16 port scalar. Probe `sockets` (echo, tryAccept empty and after waitAcceptable, shutdown then EOF, peer address, refused connection with Lean's message) equals Lean; 20 runs clean.

The `tasks` probe was racy in Lean itself: `IO.waitAny [never.result?…, pure (n+7)]` sometimes returned 0 because Lean's reference counts dropped the `never` promise (resolving it to none) before the wait; it now resolves `never` after the wait. Open 229 to 212; reached 40 to 25 (SAT solver 10, Windows 2, the rest the front-end bridge).

## 2026-12-14 · Event loop and timers

New `lib/ir_async.ml`: one loop domain (spawned on first use; the wake pipe is created under a mutex before the domain, a lazy pipe forced from two domains raised CamlinternalLazy.Undefined and killed the loop, hanging later waits) selects on watcher descriptors plus the pipe, timeout from a `Map` of alarms keyed (deadline ns, sequence). `at ms f`/`disarm`, `readers`/`writers` one-shot watcher lists are ready for sockets. Timers (Std.Internal.UV.Timer mk/next/reset/stop/cancel) follow the docstrings; a repeating timer's first tick is resolved by the loop (Lean resolves it asynchronously too). Probe `timers` (an IO action) checks firing, same promise after firing, the next repetition, that stopped/cancelled promises never fire, and that reset delays; it avoids asserting when dropped promises resolve to none, which Lean's reference counts do at last use and the collector later. 40 consecutive runs clean. Open 234 to 229; reached 43 to 40.

## 2026-12-14 · instantiateMVars

New `lib/ir_mvars.ml`: `Lean.instantiateExprMVarsImp` and `instantiateLevelMVarsImp`, ported from slean `slean-frontend/src/cpp/instantiate_mvars.rs` (Lean's instantiate_mvars.cpp). Context access through Lean's exports (`Lean.MetavarContext.getExprAssignmentExp`, `getDelayedMVarAssignmentExp`, `Lean.assignExp`, `Lean.getLevelMVarAssignmentExp`, `Lean.assignLevelMVarExp`, `Lean.DelayedMetavarAssignment.fvarsExp/mvarIdPendingExp`), constructors `Lean.mkSortEx/mkConstEx/mkLevelSuccEx/MaxEx/IMaxEx`; the kernel's simplifying `mk_max`/`mk_imax` and `apply_beta` (zeta, through mdata) are here. Differences from the C++ that do not change results: pass 2's scope cache is a stack of tables (entries degrade to the level of their result scope when a scope ends) instead of generation lists; lifting of substituted values is cached per (value, amount) without the #14329 origin redirection; caches key every node rather than only shared ones. Probe `metavariables` (15 terms: direct, beta heads, levels, unresolvable and resolvable delayed assignments under binders, nested delayed, write-back of normalized assignments) equals Lean. Open 236 to 234; reached 45 to 43.

## 2026-12-14 · Expr.dbgToString

`Ir_expr.to_string` ports the kernel printer (slean `slean-frontend/src/cpp/print.rs`): binders opened as fresh free variables named by `Lean.Name.appendIndexAfter` against names used in the body, numerical binder names become `x`, numerical mvar roots `M`, arrows for non-dependent explicit Pi, `Type.{l}`/`Sort.{l}`, explicit levels as numbers, `max`/`imax` chains flattened, `[mdata k:v ...]`, projections 1-based, `"` escaped. Level zero is a scalar in the IR: `Ir_expr.tag` and `data` accept scalars (data 0). OxCaml locality: a local closure in tail position needs `[@nontail]`, and a closure passed to `String.iter` cannot capture a local one. Probe `printed` (24 forms) equals Lean. Open 237 to 236; reached 46 to 45.

## 2026-12-14 · Expression and level operations

New `lib/ir_expr.ml` (resolved after `resolve_object` in `Ir_runtime.resolve`): Expr.data/mkData/mkAppData, Level.mkData/beq, Expr.eqv/equal/lt/quickLt, instantiate/instantiate1/instantiateRev/instantiateRange/instantiateRevRange, abstract/abstractRange, hasLooseBVar, lift/lowerLooseBVars, findImpl?/findExtImpl?, replaceImpl. Semantics from slean's ports of Lean 4.36's C++ (`_ref/slean/crates/slean-leanobj/src/{expr,level,expr_eq,expr_lt,instantiate,abstract_,loose_bvars,for_each,replace}.rs`, entry conversions in `slean-frontend/src/cpp/`). Layout: tags bvar0 fvar1 mvar2 sort3 const4 app5 lam6 forallE7 letE8 lit9 mdata10 proj11; data word is scalar offset 0, binder info / nonDep byte at 8; levels zero0 succ1 max2 imax3 param4 mvar5 with data at 0. Constructors go through `ctx.call "Lean.mk*Ex"`, so Lean computes hashes. `name_eq` moved here from ir_runtime. Probe `expressions` (every operation, 196 order/equality pairs, hashes) equals Lean. Open 259 to 237; reached 68 to 46.

Next on this path: `Expr.dbgToString` (slean ports the C++ printer in `slean-frontend/src/cpp/print.rs`, 489 lines) and `instantiateExprMVarsImp`/`instantiateLevelMVarsImp` (`instantiate_mvars.rs`, 966 lines). The rest (kernel, environment, initializers, regions, dynlib) is the front-end bridge proper.

## 2026-12-14 · Pointer identity

`ptrAddrUnsafe`, `ShareCommon.Object.eq/hash` are implemented. `Obj`, closures, `varray` and references (now a record `reference`, was `value ref`) carry `mutable id : int [@atomic]`, zero until `Ir_value.address` claims a fresh multiple of 8 by compare-and-set; `obj`, `with_scalars`, `closure` constructors start it at 0, and `Varray.set/push/pop` give the new version id 0 (a new version is a new object). Small Ints are their boxed form `2n+1`. Strings, bytes, floats, big Ints use a weak ephemeron table under a mutex: equal content shares an address while the first keyed copy lives; afterwards an address may change, which only causes a cache miss. Thunks and host objects fail (Lean never asks). ShareCommon eq/hash compare one level: tag, scalars and field addresses. Probe `identities` (ptrEq, PtrSet membership) equals Lean. Open externs 262 to 259; reached 71 to 68. No measurable cost is expected (one word per object, untouched unless asked), but the kernel evaluator does not use these types.

## 2026-12-14 · Runtime odds and ends; pointer identity is a design question

`resolve_object` in `lib/ir_runtime.ml`: Nat.powMod, String.get?/Pos.Raw.get?/isValid, String.Slice hash and order, ByteSlice.beq, isExclusiveUnsafe (false: callers copy), isScalarObj, ShareCommon as identity (sound: sharing only saves memory), Void.mk, sorryAx (fails "executed 'sorry'"), BinderInfo.toUInt64 and Lean's limits (closure args 16, ctor tag 243, objs 255, scalars 1023, usize 8, from lean.h and Lean). `lib/ir_os.ml`: IPv4/IPv6 parse and print as libuv's inet_pton/inet_ntop (embedded IPv4, longest zero run, zone ids, leading zeros rejected), timeit (to the current stderr stream, Lean's ms/s format), allocprof, githash (`Compact.commit`), libuv/OpenSSL versions. test/ir_eval.py gains `runtimeMisc` (26 IPv6 and 11 IPv4 strings, UTF-8 positions, slices), equal to Lean. Open externs 291 to 262; reached 86 to 71.

Left open on purpose: `ptrAddrUnsafe` and `ShareCommon.Object.eq/hash`. Lean's `ptrEq` is `ptrAddrUnsafe a == ptrAddrUnsafe b`, and ReplaceLevel, ForEachExprWhere, PtrSet and Canonicalizer key caches on addresses, so equal addresses must mean the same object; a structural hash would make caches answer for a different expression. OCaml's moving collector has no stable address. The sound options are an identity word per object assigned on first use (Atomic counter, +1 word per Obj) or native expressions; this belongs with the decision on how Lean's front end runs.

## 2026-12-14 · Child processes

`IO.Process.spawn`, `Child.wait`, `tryWait`, `kill`, `pid`, `takeStdin` in `lib/ir_os.ml`, with `posix_spawnp` and `waitpid` in the C stub (fork is refused once domains run; create_process cannot set cwd or setsid). Exit status: code, or 128 + signal. A program that cannot run or a cwd that cannot be entered spawns `/bin/sh` printing Lean's own message ("could not execute external process 'x'", "could not change directory to d") and exiting 255, as Lean's child does. Lean closes a taken stdin when its last reference drops (`IO.Process.output` and the server's `lake setup-file` call rely on it); without reference counts, a taken stdin closes when the parent first reads that child's stdout/stderr or waits for it (handle field `closes_first`). Handles now carry `closed`, so an explicit close and the GC finaliser never close a reused descriptor twice, and operations on a closed handle fail with EBADF. Lean 4.36 rejects a structure instance with a trailing comma before a newline. test/ir_eval.py gains `processes` (output, exit codes, fed input, cwd, env changes, empty env, kill → 137, missing program and directory), equal to Lean. Open externs 297 to 291; reached 90 to 86.

## 2026-12-14 · Tasks, promises and locks on domains

New `lib/ir_task.ml`. A task is a cell filled once (spawn by a pool job, promise by resolve, map/bind by continuations). Pool workers (capacity − 1 domains, started on first use) run jobs as fibers: waiting for an unfinished task performs `Await`, the continuation waits on the cell and resumes on its home domain (whose interpreter machine it uses; `context.local` gives each domain its own machine). Mutex, recursive and shared mutexes and condvars wait on cells too, so fibers never trip OCaml's error-checking mutex. Main-domain waits block. Unresolved promises reclaimed by the GC resolve to none at the next safe point (finaliser only pushes onto an atomic list). Dedicated priority shares the pool (spawning domains beyond the core count hurts OxCaml's GC). test/ir_eval.py gains `tasks`: 3^5 nested waiting tasks, bind/map chains, failing IO tasks, promises, waitAny, cancellation, contended mutex, condvar; equal to Lean, and 20 repeated runs of the widest case agree. Open externs 333 to 297; reached by the front end 108 to 90.

## 2026-12-14 · The operating system for compiled Lean code

New `lib/ir_os.ml` with `lib/ir_os_stubs.c`: file handles (read-ahead like C's FILE; a write after reading lands at the OS position and truncate at the logical one, as Lean on macOS), the standard streams per domain (setStdout and friends, so `withIsolatedStreams` works), paths, directories, metadata with nanosecond times, rename, links, permissions, temp files and dirs, flock, environment, pid, cwd, exit, random bytes, monotonic and wall clocks, platform and target triple, Lean's version and shell defaults (read from Lean itself), dbgTrace and profileit. IO errors carry Lean's constructor and wording: the stub's table was read from Lean 4.36's own `lean_decode_io_error` (a C program against libleanshared) and is keyed by errno name; all 106 macOS errnos match. `Ir_value.foreign` is an open type for host objects; the runtime context gains `call` (a compiled function by name). ByteArray now resolves per operation (the family had claimed every name, hiding copySlice and compare from the census), gains both, and FloatArray is a persistent array of floats. test/ir_eval.py gains `files` (real files in a temp dir, errors, locks, truncate, captured streams), equal to Lean on 1 and 8 domains. Open externs 424 to 333; reached by the front end 154 to 108. Heartbeats are not counted (limits never fire); processes, tasks and promises are next.

Note: running `lean` in a directory without `lean-toolchain` made elan resolve `stable` and download 4.37.0 into ~/.elan; scratch Lean work belongs in a directory pinned to 4.36.0.

## 2026-12-14 · Float32 as the Float family rounded to single precision

`float_op ~single` serves Float and Float32: each result is rounded once to single precision (exact for arithmetic and sqrt; library functions such as sin are the double ones rounded). New operations from lean.h: frExp, scaleB, fma, IEEE minimum/maximum (a NaN operand is the result, -0 below +0) and their Number forms, saturating conversions to signed words (NaN to 0), ofModel/toModel (the bit pattern). Integers past 2^53 convert to floats with one rounding (leading bits plus a sticky bit), for words too. Families now choose their operation when the function is resolved. test/ir_eval.py gains `floats`, compared by bit patterns, matching Lean. Open externs: 424 (was 485); reached by the front end: 154 (was 159).

## 2026-12-14 · Signed machine words in the IR runtime

Int8, Int16, Int32, Int64 and ISize are the unsigned word family read through their sign (Lean stores them as bit patterns): `word ~signed bits`. Only division (truncating, by zero 0), remainder (sign of the dividend, by zero the dividend), abs, arithmetic right shift, shift amounts (modulo the width, non-negative), comparisons, toInt, toFloat, repr and widening conversions (sign-extending) read the sign. test/ir_eval.py gains `signedWords` (every width, minimum values, zero divisors, negative shifts, conversions) and arguments 41, 168, 300; it matches Lean byte for byte. Open externs: 485 of 1,029 (was 610); reached by the front end: 159 (was 235).

## 2026-12-14 · Toward elaborating Init: what Lean's own front end needs

`leanox native` on Init/Prelude.lean stops at line 35 of 6,168 (`set_option bootstrap.inductiveCheckResultingUniverse false in`): the hand-written front end covers a subset, while Init depends on syntax, macros and tactics defined in Lean.

The general path is to run Lean's own compiled front end on the OxCaml runtime (lib/ir_eval.ml) with our kernel. tools/ir_reach.exe measures what that needs: from Lean.Elab.runFrontend plus every initializer and built-in registration (39,775 roots), 195,233 compiled functions are reached and 235 of the 610 open externs. By family: fixed-width signed integers and Float32 about 81 (one shared implementation, as for unsigned words); Lean.Expr and Lean.Level operations 23; kernel entry points, metavariable instantiation and module initialization about 15; tasks, promises, mutexes 14; IO, files, processes, platform and time about 45; sockets, CaDiCaL and dynamic libraries about 30, not needed for Init.

`_build/default/tools/ir_reach.exe "$(lean --print-libdir)" 8` (4.4s).

## 2026-12-14 · Benchmark on Morrobay (Xeon W-2191B, 18 cores)

bench/morrobay.json, at ac21019 with slean b88a41db built there; Talmud's replay paused for it, load about 5 from system daemons (Photos media analysis, analytics).

| Seconds | LeanOx 1T | slean 1T | LeanOx 8T | slean 8T | LeanOx 16T | slean 16T |
| --- | --: | --: | --: | --: | --: | --: |
| Init | 6.56 | 5.00 | 1.70 | 1.53 | 1.27 | 1.29 |
| Std | 9.80 | 8.22 | 2.52 | 2.61 | 1.80 | 2.24 |
| Lean | 13.19 | 11.52 | 3.81 | 3.68 | 2.93 | 3.02 |

Sixteen-thread figures are three runs each, all close (LeanOx 0 errors). On this Intel machine LeanOx trails at eight threads on Init and Lean, unlike on the M1 Max, and pulls ahead at sixteen: it scales further (Lean 4.5x from 1 to 16 threads against slean's 3.8x). Stock leanchecker on one thread: 70.9s, 110.6s, 142.2s.

## 2026-12-14 · Design review: what each kernel layer is worth

Each layer switched off in turn; Init one domain instructions, and Lean (and Std) eight-domain kernel seconds, interleaved best and median of five against the same baseline build.

| Layer | Without it | Verdict |
| --- | --- | --- |
| Prefix-type cache (and the store's shared bit) | Init +1.3% instructions; Lean 8T no worse | Removed (96d6a52), 60 lines of kernel |
| Open applications reused where environments agree (seen_in, seen_ty) | Init +5.7% instructions; Lean 8T +3% best | Kept |
| Front table for closed terms | Init +10% instructions; Lean 8T +6% | Kept |
| Exact table for closed applications, lets, projections | Init +0.8%; Lean 8T +3% best, +6% median | Kept |
| Smaller tables above two domains (crowded) | Lean 8T +9%, Std 8T +10% | Kept: per-domain footprint is what eight domains pay for |

Not measured, kept as structural: per-value results (reduct, unfolding, type) beside each value; wide supports (without them one Std declaration made four times slean's comparisons); counters in an off-heap array, reached only through named accessors.

## 2026-12-14 · One evaluator again; design review against AGENTS.md

The user set the bar (AGENTS.md): beauty that enables performance; many threads are what count (losing to slean on one thread is acceptable if we win on many); sound and DRY over many small brittle optimizations.

Done under it:
- 62d9c33: fixed arena reservations (stage 1 of SHARED.md, neutral) reverted to growable arrays, since they added an "arena exhausted" failure on larger declarations; the run-values position moved out of packed bits in the marks word (silent overflow past 2^25 slots) into a sixth environment word. +0.4% instructions.
- Nbe2 merged into lib/nbe.ml, the duplicate (about 2,300 lines, 161 differing) deleted, the evaluator functor and LEANOX_EVAL removed; the export path and tests now use the improved evaluator too. tools/ab.sh compares two executables. Checks: make test, make arena and make arena-store (223 each, 0 failures), Init, Std, Lean at eight domains 0 errors.
- Not kept: counting compiled out (-1.2% instructions, but LEANOX_STATS would be lost).
- SHARED.md marked shelved.

Still to review against the bar (each a layer that needs its own invariant; measure what each is worth before keeping or removing): two caches for closed terms (front table and the exact closed table); seen_in/seen_ty with agree; the prefix-type cache in infer; per-value memo words; wide supports in two halves; the counters kept in a Bigarray (regs) to avoid write barriers, read through numbered accessors; crowded (smaller) tables above two domains.

## 2026-12-14 · Benchmark 4; operation counts against slean; compiler flags

ed1041e: chart rerun with Nbe2 (iCloud slean-vs-leanox-4.png). One domain against slean: Init 4.83s/3.38s (1.43x), Std 7.04s/5.75s (1.22x), Lean 10.94s/9.20s (1.19x); eight: Init 1.02/1.13, Std 1.57/1.88, Lean 2.51/2.89 (the machine was busier than for chart 3, slean included).

Init, one domain, counts: evaluations 52.6M (slean 44.7M), misses 13.7M (14.7M), new values 8.6M (6.75M), environments 11.3M (10.7M with frames), inferences 9.0M (12.3M), comparisons 2.43M (2.69M), unfoldings 1.95M (1.25M). The extra unfoldings are what slean's derived rules save; with them off its counts match ours (FASTER.md), so the gap is cost per operation.

Compiler flags on the leanox library, Init one domain, instructions: -O3 43.15G; -O3 -unsafe 42.74G (-1%, not worth losing bounds checks in the kernel); -inline 400 43.19G; flambda2 inline-large-function-size 400, max-depth 3: 43.17G.

## 2026-12-14 · Evaluation cache size at one domain

Nbe2, Std, one domain: evaluation cache 2^16, 2^17, 2^18 entries give 68.85G, 68.67G, 68.54G instructions, but 2^18 is slower in cycles (4 interleaved runs: 22.25-22.57G at 2^16, 22.96-24.41G at 2^18). Kept 2^16.

## 2026-12-14 · Nbe2 is the default store checker

Kernel.run_store uses Nbe2 unless LEANOX_EVAL=1. Checked with Nbe2 as default: make test exit 0, make arena-store 223 exports 0 failures, Init, Std, Lean at eight domains 0 errors. One domain against Nbe: instructions about -5% on Init, Std and Lean, cycles about -3% on Init and Std. Against slean on Lean: 93.5G instructions against 76.5G (1.22x).

## 2026-12-14 · Environment pushes: counted; not interning them is ruinous

Init, one domain, Nbe2: 24.8M pushes, 14.5M of them found already interned (59%), 80k collapse a full run into a frame; extend is 4.57M calls of 13.5M values (about 3 each); 3.0M trims miss their cache. Allocating every push without looking it up (closures stay canonical through trim) raised evaluations 20% (53.0M to 63.9M) as identical pushes stopped meeting in the evaluation cache, and instructions tenfold (table clustering): reverted. Interning pushes earns its probe.

## 2026-12-14 · Nbe2 profile; placeholder cached

Time Profiler, Init, one domain, Nbe2 (self time): eval 10.6%, infer 8.2%, intern_join 5.1%, eval_node 4.4%, Olean_store.expr 3.9%, extend 3.4%, check_chain 3.1%, trim 3.1%, frame_at 2.4%, check_args 2.2%, apply_from 2.2%, alike 2.1%. Environment work together (extend, trim, frame_at, add_env, agree, dummy) is about 12%.

Kept: dummy (the placeholder value) is cached per session in register 30 instead of interned at every call (it was 1.1% self): instructions -0.3%. Tried and reverted: env_run 4, 6, 11, 15 (8 is the fewest instructions); a branch-free trim that reads every variable and masks the unread ones (+1.6% instructions).

## 2026-12-14 · Nbe2: runs keep their values side by side

A new push also writes its run's values (at most env_run = 8), innermost first, to the slot pool, and records where in its marks word (bits 6 and up; slot pool reserved at 2^25). lookup is then one comparison and one indexed read inside the run, or one read in the frame below it: no walk down the chain, which was among the worst mispredicting sites. Only new pushes pay, since pushes are interned. One domain, Nbe2 against Nbe, interleaved (tools/ab.sh, minimum and median of 7 and 5 runs): Init instructions 43.6G against 46.1G (-5.4%), cycles 14.36G against 14.57G minimum, 14.55G against 14.94G median; Std instructions 68.6G against 72.7G (-5.7%), cycles 22.79G against 23.51G minimum (-3.1%). Init, Std, Lean at eight domains: 0 errors.

Measuring on the busy Mac: tools/ab.sh interleaves the two evaluators and reports minimum and median cycles; background load only adds cycles, so minima resolve 1-2%. Single runs vary by about 6%.

## 2026-12-14 · Shared closed values: stage 1 in, bound measured

b746bc1: Nbe2 reserves its arenas at full size and never moves them (neutral at one domain, 25MB less resident memory). Then measured what sharing could win: Lean at eight domains executes only 9% more instructions than at one (108.5G against 99.4G) but takes 27% more cycles (50.6G against 39.7G). Most of the eight-domain overhead is contention for caches and memory, not repeated work, so a shared closed-value store is bounded at about 7% of the eight-domain kernel. Stages 2-4 of SHARED.md are not started.

## 2026-12-14 · Duplicated work across domains is mostly closed

Lean, Nbe2, one domain against eight: closed values 6.90M against 9.22M (+34%), open values 9.25M against 10.11M (+9%); unfoldings of closed values 1.97M against 2.61M (+32%), of open ones 1.01M against 1.11M (+10%). About three quarters of the values and 86% of the unfoldings that eight domains repeat are closed: they depend only on frozen store terms and a universe instantiation, so one domain could compute them for all. Closed values are 43% of all values on one domain too, and are rebuilt after each of 118 session resets. This is the case for a shared, append-only store of closed values with published unfoldings and weak head normal forms (monotone facts about the frozen store), with environments, locals and lossy caches staying per domain.

## 2026-12-14 · Nbe2: joined applications; shared checked terms measured

7b01314: Nbe2 interns an application of an application in place (head's arguments in the spine arena, new ones on the stack), copying only new values. Init one domain: cycles about -2% against Nbe.

Idea measured, not built: a store-wide, cross-domain table of closed terms already checked (per term, safety mode and universe scope), so a repeat could be inferred without checking. Probe at one domain: repeated closed inference misses 93k plus 24k beneath them on Init (about 3% of 3.6M misses), 145k plus 46k on Std (3% of 5.75M). Session caches already catch most repeats.

## 2026-12-14 · Two evaluators side by side

cb6925b: Kernel.Store_check is a functor over an EVALUATOR signature; LEANOX_EVAL=2 checks the store with lib/nbe2.ml, which starts as a copy of lib/nbe.ml. Redesign experiments go into nbe2 and are compared with the current kernel in one binary (instructions and cycles with LEANOX_LOAD_JOBS=1 /usr/bin/time -l). The export path (Kernel.run) still uses Nbe.

First experiment, reverted: value-table slots of two words (id and 30 hash bits the index does not use, as slean's SwissTable rejects slots by tag). Init: instructions +0.5%, cycles about +2%; collisions are already rare and the larger table costs cache.

## 2026-12-14 · Evaluation misses by kind

Std, one domain, eval_node calls by kind against slean's misses_by_kind: sort 1.99M against 49k, const 2.28M against 280k, app 19.6M against 17.8M, lam 4.42M against 3.18M, pi 2.00M against 1.35M, proj 484k against 336k. Closed sorts and constants missing the front table are rebuilt (level substitution and intern), where slean keeps an exact table for every closed term. Routing them through w.closed as well: instructions -0.4%, cycles slightly worse (the exact table's probes miss the processor cache), so reverted. bf72394 looks up bound application arguments in place, slean's inlined fast path: instructions -0.9%, no measurable time.

## 2026-12-14 · Hardware counters and mispredictions

Instruments' CPU Counters template, calibrated on small C programs (columns: useful, processing, delivery, discarded), splits the Init checking thread: LeanOx 4.79s against slean's 2.79s, with useful work +0.93s, mispredicted branches +0.60s, backend stalls +0.47s. The gap is not mainly memory latency (FASTER.md corrected).

Misprediction sampling from the command line: copy the template, change its embedded JSON to "countingMode":"discarded_sampling", record, export the pmi-sample table, and find the load offset as the one that puts sampled addresses on branch instructions (scripts were in the scratchpad: pmiagg.py). LeanOx mispredicts more than slean in evaluation (3,100 against 1,820 samples), applications (870 against 320), environments (900 against 390) and trim (370 against 145); less in inference.

Kept:
- 661f94c: eval drops an irrelevant substitution with a mask, not a branch (mispredictions -2%).
- d63e36a: application nodes keep their spine length in the third word (store.ml, olean_store.ml decode and assemble); eval_node walks a spine once. Instructions -1.2%, mispredictions -2%.

Remaining big sites are inherent tests (bound variable at the top of eval, env chain walk shared with slean, hash probe hit or miss). Wall-time checks were not conclusive: the desktop load average was 9.

## 2026-12-14 · Unboxed locals tested; scheduling and import discovery for many threads

Unboxed locals: each Ints load is followed by two tagging instructions (about 10% of the static instructions in the hot functions; an Int64_u probe of an env walk is 10 instructions per iteration against 12). Compiling with -disable-poll-insertion removes 4% of instructions on Lean but only about 0.6% of cycles, so the extra instructions hide behind memory stalls and an unboxed rewrite would be worth about 1%. Not done; details in FASTER.md.

Eight threads, Lean: summed per-declaration time grows from 11.4s at one domain to 15.5s at eight; spreading is within 12% of ideal. About 1.2x is repeated work (values +28%, unfoldings +31%): each worker rebuilds what its neighbours' runs built. Crowded (half-size) caches still win at eight (kernel 1.65s against 1.84s); smaller still is noise.

Kept:
- be31b7c: Olean.closure discovers imports from a shared queue (Mutex + Condition) instead of breadth-first levels; open 0.29s to 0.24s on ten domains. Order is still fixed afterwards from the roots.
- 6860bcf, 3f9c9c3: Parallel.init_near. Largest 512 declarations first from a common cursor, then one contiguous share of the order per domain, claimed in runs of 64 shrinking towards one as a share runs out (guided), helping other shares when done. At eight threads kernel time falls 5-8% (Lean 1.74s to about 1.62s, Std 1.29s to 1.21s, Init 0.84s to 0.80s), values -7%. Heavy ranking is one sort of packed integers.

Tried and dropped:
- Memory-mapping .olean files (Unix.map_file): open falls 0.3s at one domain but decode rises 0.55s (page faults cost more than the copy, and decode touches nearly every page).
- The decoder's per-file memo zeroing: 0.08s of 2.1s, left as is.
- Longer fixed runs (grain 256-4096): fewer values but worse balance; 4096 is clearly slower.
- Morrobay at 16 domains is too loaded by other jobs (load 9-18) to resolve 5%; plain shares once looked 18% slower on Lean there, which motivated guided claims, and did not reproduce.

## 2026-12-14 · Evaluations by kind against slean

Std, one domain, evaluations by term kind (ours, then slean with derived rules, then slean without: SLEAN_HOT=4000000000 in the target-stats2 build): const 27.1M / 26.8M / 28.6M, app 32.0M / 31.4M / 33.5M, lam 8.5M / 4.1M / 5.1M, pi 5.5M / 2.8M / 2.8M, sort 5.1M / 3.7M / 3.7M. Without derived rules slean unfolds 2.38M times (ours 2.49M), so they account for the unfold gap, not for the closures. Sampled call stacks: our extra lambdas are arguments evaluated in bodies after beta reduction; our extra Pis come from check_chain evaluating domains to check arguments and evaluating the type at shared prefixes (prefix_type). Disabling the prefix-type cache: instructions and time unchanged (99.6G vs 100.0-100.7G), so it was left in.

## 2026-12-14 · Inference caches keyed by mode

Commit "Keep inference results by mode instead of clearing them at each switch": `start` cleared the inference caches whenever a declaration's safety differed from the previous one's, 6,711 times on Lean.olean. The mode is now in the key (`ikey`: scope shifted left two, or the mode). About 1% fewer instructions. The test "safe mentions unsafe" changed safety marks under a live worker; it now uses a fresh worker for the marked store, keeping its point (memory from an unsafe declaration must not let a safe one through).

## 2026-12-14 · Open closures cached; instantiation cache not needed

Commit "Cache the values of open closures too": slean's eval_open cache answers for every kind; ours skipped lambdas and Pis, which were trimmed and looked up each time. Lean.olean, one domain: kernel 9.08-9.36s to 8.86-8.94s. Tried, reverted: slean's instantiation cache, (closure, argument) to result in front of apply and pi_apply: same instructions and cycles (100.6G, 32.0-32.5G). Morrobay at 575ad07: test=0, 0 errors on 1 and 16 domains. Comparison rerun (b43ab7e): one checking domain Init 4.73s vs 3.35s, Std 7.56s vs 5.53s, Lean 9.77s vs 7.89s; eight: 1.11s vs 1.07s, 1.68s vs 1.86s, 2.43s vs 2.71s.

## 2026-12-14 · Line-level comparison with slean's hot paths

Commit "Read whether an application or frame is open only when it is new": intern_app and frame_at read every argument's value record for its free-variable mark while hashing, though most lookups hit; slean's mk_spine reads the marks only in mk_spine_new. Lean.olean, one domain: kernel 9.14-9.18s to 8.85-9.14s.

Tried, reverted: environment table slots of two words (id and 30 hash bits, like hashbrown's control bytes) so mismatched candidates are skipped without reading their records: kernel 9.34-9.50s vs 8.77-9.10s; the doubled table costs more misses than it saves.

Current top lines on Std, one domain (samples): term node loads in eval/eval_node/infer (~1,140), value and environment table slots (~260), environment lookup chains (~70), caml_ba_fill from session resets (82, about 1%).

## 2026-12-14 · Cross-module term sharing, in parallel: not kept

Store layout first: over Lean.olean's 16.8M terms, 41% of child links point at most three terms away, but 40% point more than 256 away (shared subterms), so reordering cannot make children adjacent to all parents. slean holds 14.0M terms because it shares equal terms across modules.

Built (and reverted) a parallel sharing pass after assembly: levels and level lists canonical in one sequential pass (zero must stay level 0, which the kernel reads as zero), then each module's terms in decode order, children rewritten in place and the term entered in a table of 256 shards. What made it fast: a lookup without the lock (a stale read can only miss, so misses take the lock and look again), the shared bit written only when unset, the hash beside the id in each slot, and tables sized up front and filled in parallel. Without those, popular terms (`Nat`, `Eq`, `Prop`) sent every domain to the same shard and the same cache line. Final cost: 0.42s on 10 domains (1.6s on one).

Lean.olean: comparisons 5.38M to 4.80M, inferences 21.0M to 20.4M. One checking domain: load +0.5s, kernel -0.23s (9.32 to 9.10). Eight: kernel 1.63-1.66s to 1.73-1.83s, probably locality (canonical terms scattered across modules). Net loss on both.

## 2026-12-14 · Where the one-domain time goes, against slean

Time Profiler on Init.olean, one checking domain, both checkers; leaf samples (1 ms) on the checking thread grouped by operation. Export the time-profile table; rows refer back to earlier backtraces by `<tagged-backtrace ref=...>`, which must be resolved or most samples are lost; the binary's load address is in the export's `<binary load-addr=...>`.

| operation | slean | LeanOx |
|---|---|---|
| evaluation (eval, apply, application and value interning, extend) | ~1,010 | ~2,580 |
| inference (infer, argument checks, check_lam) | ~770 | ~890 |
| environments (trim, push, frames) | ~200 | ~430 |

We make fewer evaluation misses than slean (20.1M vs 23.1M on Std), so each evaluation costs about 2.5x. Within `eval`, most self time is on the first load of a term's node from the store (`ldursw` of `node w t 0`) and on the target of the kind test's branch: cache misses into the term store and branch mispredictions. Tried, no gain, reverted: dispatching eval_node with a `match` (a jump table) and a mask test for computed kinds; touching every argument's node during the spine walk so the misses overlap. flambda2's prefetch builtins are not recognised on arm64. A C stub (`__builtin_prefetch`, noalloc, untagged index) prefetching each argument's node during the spine walk: no gain either (Init kernel 4.57-4.83s vs 4.52-4.74s).

## 2026-12-14 · Diffing comparisons against slean

Commit "Trim closures over wide scopes too". Method: per-declaration times from both checkers (LEANOX_SLOWEST; slean's target-slowest build with SLEAN_SLOWEST and --stats), ranked by ratio; for an outlier, both checkers print the heads of every comparison that misses the cache (LEANOX_TRACE=1; slean's target-stats2 build, SLEAN_TRACE=1 with SLEAN_ONLY and SLEAN_HOT, source reverted), and the two lists are aligned. On Std.Iter.toList_intermediateZip_of_finite, ours asked 47,067 distinct comparisons against slean's 12,066, uniformly over every head: closures whose term reaches past the store's 30-variable support mask kept their whole environment, so equal closures were distinct values. wide_support now gives an exact 60-variable mask. That declaration: 11,864 comparison misses, fewer than slean. Library-wide the effect is small (wide scopes are rare).

Checked and not the gap:
- An exact (term, environment) to type table behind the inference cache, as slean's infer_memo: inference misses 5.96M to 5.84M on Std, 3% more instructions on Lean. Reverted.
- Derived rules: with SLEAN_HOT=4000000000, slean's comparison counts on the outlier are unchanged.
- Remaining outliers (size_glue, balanced_singleL, the UTF-8 lemmas) do about slean's work in isolation; their full-run ratios come from cache warmth.

- Inference misses traced by kind and head over all of Init in both checkers (3.73M vs 3.42M): the excess is mostly closed terms (constants 281k vs 162k, closed applications 160k vs 94k). An exact table of closed terms' types: no change in kernel time. Reverted.

Std, one domain, library-wide: comparison misses 2.41M vs slean 2.51M, evaluation misses 20.1M vs 23.1M, inference misses 5.96M vs 5.36M, values made 12.6M vs 10.2M, environments made 15.6M vs 12.2M (nearly all by push). So the work is at most a few tenths of a second apart; the rest of the one-domain gap is per-operation cost.

## 2026-12-14 · Fixed arenas do not help

Commits since the last entry: "Load .olean files on every core; -j sets the checking domains" (slean's -j sets only its checking threads; its loader decodes with rayon on every core; LEANOX_LOAD_JOBS overrides ours) and the rerun chart: one checking domain Init 4.67s vs slean 3.44s, Std 7.84s vs 5.73s, Lean 9.86s vs 7.83s; eight: 1.10s vs 1.09s, 1.74s vs 1.94s, 2.43s vs 2.71s.

The test for the proposed rewrite of the evaluator around fixed-capacity arenas: worker arrays made immutable and preallocated (growth turned into a failure), first over Bigarrays, then with Ints as `int32_u array` so an access is one load from a pointer the compiler can keep. Lean.olean, one checking domain, kernel phase: 9.3-9.5s before, 9.7s immutable, 9.5-9.6s both. No gain: the cost is not the loads that reach the arrays. Reverted.

## 2026-12-14 · Inductive blocks in the evaluation kernel

Commits "Check inductive types and constructors with the evaluation kernel", "Check the recursors of non-nested blocks ...", "Check nested blocks' recursors ...", "Check recursors nested under a binder too". Nbe.check_inductive and Nbe.check_recursors (see ARCHITECTURE.md, Recursors) replace Inductive.check and Recursor.generate on the .olean path: no recursor is generated, each declared one is walked and compared up to definitional equality. Only the four quotient signatures still use type_checker.ml there. `make arena-store` runs the Arena suites through the flat store (LEANOX_STORE=1): 223 exports, 0 failures. A probe that rejects every recursor there fails 72 tests, so the path is exercised.

Lean.olean, one domain: 105.0G to about 101.5G instructions; inductive blocks and quotients 0.46s to 0.12s.

Quiet machine, interleaved, totals (load + kernel): Init 1T 5.47s vs slean 3.39s, 8T 1.07s vs 1.09s; Std 8.96s vs 5.59s, 1.67s vs 1.88s; Lean 13.30s vs 8.53s, 2.39s vs 2.68s. Kernel phase alone on one domain is still about 1.5x slean.

## 2026-12-14 · The gap is uniform per operation

Per declaration against slean on all of Lean, one domain (LEANOX_SLOWEST=300000, now in microseconds; slean needs a temporary SLEAN_SLOWEST in slean-kcheck/src/olean_check.rs, where the count is fixed at 10): the ratio is about 1.5x at every size, from declarations under 10 µs (0.85s vs 0.46s over 131k) to those over 10 ms (0.90s vs 0.54s). There is no time outside declarations (scheduling wall 10.03s, summed 9.96s). Inductive blocks are faster here (our old path 0.42s, slean's reference checker 0.73s), so porting recursors to Nbe is for the architecture, not the gap.

Line-level profile: `xcrun xctrace record --template 'Time Profiler' --launch -- main.exe ...`, export the time-profile table, take each backtrace's first frame, and symbolise with `atos -l` (slide = return address in _main at the stack bottom - 0x10 - nm _main). A quarter of samples are on Ints.get loads spread over eval, infer and the environment code: no single hotspot.

Tried and dropped: value memo words in an array apart from the value records (as slean keeps them; records 16 bytes instead of 32): no change in instructions or cycles. immutable record fields (flambda2 then reuses the field load but still reloads the Bigarray data pointer), evaluation/inference caches at 2^14/2^13 and 2^18/2^17 (no clear change), flambda2 inlining limits.

## 2026-12-14 · Same work as slean, more instructions per operation

Commit "Inline environment lookup and push, value interning and table lookup": Lean.olean on one domain 108.5G to 105.4G instructions.

Operation counts, settled: run cold, one declaration at a time (LEANOX_ONLY / a temporary SLEAN_ONLY filter in slean's nbe/decl.rs `check`), the 1,541 ordinary Init.Prelude declarations take 18,965 inference misses here and 18,937 in slean. The whole-library excess (9.3M vs 7.4M on Lean) is recursor rules, which slean checks in its reference checker (ref_ns 0.73s on Lean, outside its counters), and unsafe declarations. slean's derived rules explain its fewer unfoldings (2.9M without them, ours 3.0M) but not its time (7.12s without them). So the one-thread gap is instructions per operation: 105G vs 76.5G, and a lower IPC.

About 17% of the instructions in eval, infer, intern_app, push and lookup are integer tagging or the load of a Bigarray's data pointer. Tried: Ints as OxCaml `int32_u array` (elements inline, no barrier; `%makearray_dynamic_uninit`, memset through `%identity` to Bytes). It loses: +3% instructions and +700 MB, because the arrays move onto the OCaml heap. Reverted.

The old checker on the .olean path: 0.42s of 11.9s on Lean, one domain (recursors 0.33s, spread over ~3,000, largest Cutsat.EqCnstr.rec 46ms).

## 2026-12-14 · Loader and counters

Commits: "Read an .olean file in one read of its known size", "Find a declaration's constants without a table per declaration" (loading Lean.olean on one domain 26.5G to 23.7G instructions), "Count operations only under LEANOX_STATS, and meet past forms in lazy delta" (counters were 1.7% of instructions; met_past as in slean). Lean.olean on one domain: 112.3G to 108.4G instructions (slean 76.5G).

Morrobay at 23c50c4 (x86, 16 domains): build, test=0; Init 1.63s, Std 2.32s, Lean 3.31s; 0 errors.

Where the remaining one-thread gap is, by module closure against slean's counters: up to Init.Omega we make fewer values than slean. From Init.Data.UInt.Lemmas on (bitvector and omega-generated proofs) we unfold 60% more (845k vs 526k) and make a third more values. The heaviest of those, Array.extract_append._proof_1_1, takes 2.7x slean's time with comparable counts (111k values vs 97k, 31k unfolds vs 27k), so it is cost per operation: the time is spread over intern_app, eval, push and lookup. Per-declaration slean counters: a temporary SLEAN_ONLY=NAME filter in nbe/decl.rs `check` (reverted; target-stats binary has it).

Tried and dropped: mapping the .olean files (decoding got slower: the reads move into decode), a per-domain decoder memo cleared by a list of written words (no gain), 64-byte environment records, -unsafe (1%).

## 2026-12-14 · Faster than slean on eight threads for Std and Lean

Through commit "Compare closures as terms first, and reuse types across deep environments". tools/bench_compare.py (median of three interleaved runs, M1 Max): eight threads Init 1.18s vs slean 1.16s, Std 1.78s vs 1.86s, Lean 2.60s vs 2.69s; one thread 6.05s, 9.45s, 13.05s vs 3.53s, 5.67s, 7.84s; stock leanchecker 42s, 68s, 87s. The chart is bench/compare.png. vjeux's harness for his chart is not public; this one recreates it.

Found on the heaviest declarations, by counting against slean's counters (`SLEAN_NBE_STATS=1 slean-kcheck ... --modules=MODULE`):
- goCache_Inv_of_Inv._mutual: equal closures over different terms (one type at two binder depths). Fixed by `alike`. 0.82s to 0.35s (slean 0.19s).
- fromUTF8Lossy_surrogate_append._proof_1_10: 3x slean's unfoldings, a decide-style proof over Bool/Decidable/UInt32 matchers. Probably slean's derived rules (nbe/derive.rs), which are worth 4% overall to slean; not ported.

Tried and dropped (each measured on instructions): an exact inference memo, a union of equal values to pick shared variables, structural sharing of equal terms at load, environment records padded to 64 bytes.

Next:
1. One thread is still 1.7x slean, and that is cost per operation (see ARCHITECTURE.md).
2. Port Recursor.generate so type_checker.ml leaves the .olean path.
3. Parallelism inside the largest declarations for more than eight cores.
4. The slean front end does not link here (missing Std runtime symbols), so section 2 of the chart has no slean bars.

make test and make arena (223, 0 failures) pass on this tree. Morrobay last ran at fcea7cb.

No jobs active. Alpha unchanged.

## 2026-12-13 · Same declarations as slean, a soundness fix, where the time goes

Through commit "Check unsafe, partial and module-internal declarations". We now check every constant of every module, as slean does: Lean.olean is 212,552 declarations (was 175,539), zero errors. On that set, eight domains on the M1 Max: Init 1.18s against slean's 1.10s, Std 1.99s against 1.91s, Lean 2.86s against 2.71s. One domain: 6.2s, 10.9s, 14.9s against 3.7s, 5.8s, 7.9s. make test and make arena (223, 0 failures) pass.

Soundness fix (commit "Refuse a forward reference even when the term's type is remembered"): the test that a constant is declared earlier ran only on an inference cache miss, and a worker's cache outlives a declaration. Kernel.run's ascending order per domain hid it. Stores built from exports now carry `latest` and Nbe.closed tests against it; test/test.ml has the case, which fails without the fix. The safety rule has the same shape and is handled by clearing the inference caches when the mode changes; test/test.ml covers that too.

Also since the entry below: evaluation remembers every node and keeps closed terms exactly (slean's policy, 1.5% fewer instructions).

The one-domain gap is cost per operation, measured: slean with derived rules off does the same operations within 10 to 15% and retires a third fewer instructions. See ARCHITECTURE.md.

Next:
1. The kernel on eight domains is 2.0s against slean's 1.1s; the loader is 0.8s against 1.6s. Ideas not yet tried for the kernel: unboxed `int32#` locals and `[@zero_alloc]` checks to find hidden boxing, a profile of the generated code for eval, push, intern and lookup (half of all samples).
2. Port Recursor.generate so type_checker.ml and the bridge leave the .olean path (0.36s of 11.7s on Lean, and unsafe inductive types).
3. Parallel checking inside the largest declaration for more than eight cores.
4. The loader's dependency walk revisits terms shared between declarations (10% of loading).

Not re-run on this tree: Morrobay, test/eval_command.py --oracle, test/ir_eval.py, the Arena perf suite, the core exports through Kernel.run.

No jobs active. Alpha unchanged.

## 2026-12-13 · Level with slean on eight domains for Init, Std and Lean

Through commit "Decode into 32-bit buffers off the heap". Eight domains, total wall time against slean-kcheck on the same M1 Max: Init 1.13s and 1.14s, Std 1.87s and 1.89s, Lean 2.67s and 2.97s. One domain: 6.9s, 10.9s, 13.9s against 3.6s, 5.7s, 8.1s. Zero errors, make test and make arena (223, 0 failures) pass.

Since the entry below:
- An open application's type is reused where the environment agrees on what it reads (inference misses 10.6M to 8.1M on Lean).
- Recursor types and computation rules are checked by Nbe.check_recursor. The substitution checker still regenerates recursors (Recursor.validate) and checks inductive types and constructors: 0.36s of 10.7s on Lean.
- ARM memory barriers: OCaml 5 emits `dmb ishld` before each store to a heap word, a mutable field, or a word-sized Bigarray cell, and none before a 32-bit Bigarray store. Worker counters, the argument stack and the loader's buffers moved to Ints.t. About 4% fewer instructions in the kernel, 14% off loading. This does not matter on x86 (Morrobay).
- Measured and dropped: slean's derived rules (2 to 4% in slean itself).

Next:
1. Barrier removal is done where it pays. Moving the level, level-list, substitution and local pools off the heap as well changed nothing measurable, and the kernel part of the earlier move is worth little time on one domain (4% of instructions); the loader's 14% is real.
2. Port Recursor.generate to values or give Nbe a per-worker term overlay, so type_checker.ml and the bridge leave the .olean path. Then `[@@@zero_alloc all]` on nbe.ml.
3. One domain is still 1.7x slean. This is cost per operation: slean with derived rules off does the same number of operations as we do within 10 to 15% and retires a third fewer instructions (ARCHITECTURE.md has the counts). Porting more of its rules will not close it. Evaluation now uses slean's memo policy (every node, closed terms exactly).
4. The loader's dependency walk (`dependencies`, 10% of loading) revisits terms shared between declarations.
5. Parallel checking inside the largest declaration for more than eight cores. Unsafe and partial constants are still skipped.

Not re-run on this tree: Morrobay, test/eval_command.py --oracle, test/ir_eval.py, the Arena perf suite, the core exports through Kernel.run.

No jobs active. Alpha unchanged.

## 2026-12-13 · Parity with slean on Lean.olean at eight domains

Through commit "Keep a value and what is known about it in one eight-word record". Lean.olean on eight domains: 2.90s against slean-kcheck's 2.88s. Std 2.16s against 1.81s, Init 1.29s against 1.11s. One domain: 15.0s, 11.3s and 6.4s against 8.2s, 5.9s and 3.6s. Zero errors everywhere, make test and make arena (223, 0 failures) pass here, build, tests and all three libraries pass on Morrobay. ARCHITECTURE.md has the full table.

Since the last entry: expressions are decoded in place (loader allocation 323M to 115M words), environments are runs of at most eight pushes over complete frames, binder chains are walked when two closures are compared, values and their memo words are one record, workers on more than two domains use smaller tables, LEANOX_ONLY=NAME checks one declaration.

What the measurements say about the rest:
- The kernel on eight domains is 2.0s against slean's 1.14s, and the loader 0.9s against 1.74s. Further gain has to come from the kernel.
- Footprint per worker matters more than instruction count on many domains. Smaller tables retire 4% more instructions and run 8% faster.
- On single heavy declarations we were 4 to 6 times slower than slean with similar operation counts. Deep environments were part of it (fixed). The rest is not yet explained: compare LEANOX_ONLY=NAME LEANOX_STATS=1 with slean's --modules=MODULE and SLEAN_NBE_STATS=1 on Init.Data.String.Lemmas.Pattern.String.ForwardSearcher (isValidSearchFrom_toList, about 100ms here and 25ms there).

Next, by expected gain:
1. Inference in slean has an infer-only mode that skips argument checks, used to instantiate the type of a lambda. We evaluate the lambda's body instead (pi_apply on vpit). Port it.
2. Derived rules for hot matchers and casesOn (slean nbe/derive.rs).
3. Port inductive and quotient checking to Nbe, then `[@@@zero_alloc all]` on nbe.ml. The bridge is the only allocation left in the check path.
4. Parallel checking inside the largest declaration, for machines with more than eight cores (it is 0.7 to 1.0s here and bounds the 16-domain run).
5. Unsafe and partial constants are still skipped. slean checks them.

Not re-run on this tree: test/eval_command.py --oracle, test/ir_eval.py, the Arena perf suite and the three core exports through Kernel.run.

No jobs active. Alpha unchanged.

## 2026-12-13 · Kernel within 1.15x of slean on eight domains, 2x on one

Commits 2f70522, 403b427, 58ebc7e and the check_lam commit after it. Lean.olean: 16.1s on one domain, 3.16s on eight (slean-kcheck 7.9s and 2.75s). Init: 6.9s and 1.34s (slean 3.6s and 1.15s). Zero errors, make test passes, make arena 223 exports and 0 failures. ARCHITECTURE.md, The evaluation kernel, has the table, the list of work-skipping rules, operation counts beside slean's, and what was tried and dropped.

How to compare with slean count for count: LEANOX_STATS=1 on our side. On theirs, `cargo build --release -p slean-kcheck --features slean-kernel/nbe-stats --target-dir target-stats` in _ref/slean (already built), then SLEAN_NBE_STATS=1 target-stats/release/slean-kcheck check --olean --roots=Lean -j 1 --stats "$(lean --print-libdir)". `--roots=Init.Prelude` gives a 2,300-declaration case that is quick to compare.

Findings that should steer the next step:
- Evaluation misses now equal slean's. The 1.8x in instructions on one domain is mostly cost per operation, not extra operations.
- The largest declaration (Std.Tactic.BVDecide.BVExpr.bitblast.goCache_Inv_of_Inv._mutual, about 1s) is the floor on many domains. No checker on the Arena parallelises inside a declaration.
- Inductive blocks and quotients take 1.1s of 12s on one domain through type_checker.ml and Store_bridge, and they are the only heap allocation left in the check path (150M words on Lean).
- A survey of OxCaml features and the checker literature found no better term representation. Unboxed int32 arrays are no faster than Bigarray here, arrays of unboxed records are not packed, SIMD is x86 only. `[@zero_alloc]` and unboxed tuple returns are the useful parts. The Arena's fastest checkers are in Julia and Common Lisp, about 2.6s for Init.

Next, by expected gain:
1. Check the arguments of one application in parallel for the heaviest declarations (fork-join, per-domain workers, results are verdicts only).
2. Port inductive and quotient checking to Nbe, then put `[@@@zero_alloc all]` on nbe.ml.
3. Rules still missing from slean's list: derived rules for hot matchers and casesOn (nbe/derive.rs), infer-only instantiation of a lambda's type (we evaluate the body), a recorded domain value on Pi values, the "met past" check in lazy delta, eagerReduce.
4. The loader on one domain is 3.9s against slean's 1.9s: Compact.locate allocates a record per object (323M words).
5. Unsafe and partial constants are still skipped. slean checks them.

Not re-run on this tree: test/eval_command.py --oracle, test/ir_eval.py, Morrobay, the Arena perf suite and the three core exports through Kernel.run (which still builds the store sequentially with Store.of_env).

No jobs active. Alpha unchanged.

## 2026-12-13 · Direct .olean loader, flat spines, Arena on the evaluation kernel

leanox check FILE.olean now decodes modules straight into the flat store (lib/olean_store.ml) and never builds the Term graph. Inductive blocks and quotients still go to type_checker.ml through lib/store_bridge.ml, which converts a declaration to terms when Env.find first asks for it (new Env.fallback field). Kernel.run_store drives it. Explicit roots, --oracle and LEANOX_KERNEL=subst use the old loader and Kernel.run. Application values are flat spines and a spine is checked in one walk of the head type's Pi chain.

Lean.olean here: 22.0s total on one domain and 5.2s on ten, from 117.7s and 23.2s this morning. slean-kcheck on this Mac: 7.9s and 2.8s. Init: 9.0s and 1.9s against slean's 3.6s and 1.2s. All 175,539 and 59,979 declarations accepted, counts identical to the old path. Morrobay, 16 domains: Lean in 6.2s, zero errors; release runtest passes there and here. make arena: 223 exports, 0 failures. See the table in ARCHITECTURE.md under The evaluation kernel.

Not re-run on this tree: test/eval_command.py --oracle and test/ir_eval.py (they do not touch the changed paths except Env.find's fallback). The Arena perf suite and the three core exports (init, std, cedar ndjson) have not been run with the new kernel. Kernel.run on an Env (ndjson and native paths) still builds the store sequentially with Store.of_env.

Next for parity with slean, by expected gain:
1. Worker interference: summed kernel time is 17.6s on one domain and 31.3s on ten for Lean. Find out how much is the two efficiency cores, how much is stop-the-world minor collections (Store_bridge, Zarith and closures in reduce_rec allocate), and how much is memory bandwidth.
2. Derived rules for hot matchers and casesOn (slean nbe/derive.rs), then relevant-argument masks in conversion, then namespace-order scheduling.
3. Port inductive and quotient checking to Nbe so type_checker.ml is the elaborator's checker only.
4. A decoder that avoids Compact.locate's record per object, and environments as frames so lookup is not a list walk.
5. Unsafe and partial constants are still skipped. slean checks them.

No jobs active. Alpha unchanged.

## 2026-12-13 · Evaluation kernel

lib/nbe.ml is a new kernel that evaluates terms to hash-consed values instead of substituting, after slean's nbe kernel. lib/store.ml flattens the environment into off-heap 32-bit arrays. See ARCHITECTURE.md under The evaluation kernel for the design and the measurement table. Kernel.run sends definitions, theorems, opaque constants and axioms to it. Inductive blocks and quotients still use type_checker.ml. LEANOX_KERNEL=subst restores the old path. LEANOX_SLOWEST=N prints the N slowest declarations.

It accepts all 59,979 declarations of Init and all 175,539 of Lean.olean with zero errors, on one and ten domains locally. An earlier build of it (before the 32-bit arrays) did the same on Morrobay on 1 and 16 domains. Release runtest passes locally with it. Lean.olean on one domain went from 117.7s to 36.4s total here, and on ten domains from 23.2s to 13.4s. Init on one domain: 62.4s to 15.7s.

slean-kcheck built locally (cargo build --release -p slean-kcheck in _ref/slean; the full slean binary fails to link here). It checks Init in 3.0s on one thread and 0.48s on eight, plus 0.6s to load. So we are still about 3.5x slower in the kernel on one domain and far slower to load. The user's goal is parity.

Next, in order of expected gain:
1. Decode .olean straight into the store, in parallel, with no Term.t graph. The old load is 5s for Init on one domain and Store.of_env adds about 2s, sequentially. This needs inductive and quotient checking ported to Nbe first, or a way to give type_checker.ml only the declarations an inductive block needs.
2. Walk the Pi chain of a function type in infer for a whole application spine instead of a closure per argument (slean DEC-6).
3. Derived rules for hot matchers and casesOn (slean nbe/derive.rs), and its relevant-argument masks in conversion.
4. Not yet done from Lean's rules: the same-head argument comparison is not remembered as a failure separately, and eagerReduce is not special-cased.
5. The oracle tests (eval_command.py --oracle, ir_eval.py) and the Morrobay run have not been repeated on the final tree of this commit.

lib/term.ml also changed: scratch terms are interned in an open-addressing array instead of Hashtbl (substitution kernel 57s to 50s on Init), and Term.recycle exists but is unused. No jobs active. Alpha unchanged.

## 2026-12-13 · Scalar layout in the bridge, and the slean speed gap

abaa59a makes the #eval bridge build and read constructor objects in Lean's layout: usize fields, then scalars by decreasing size, enumerations in the smallest word. Types with computed fields (Name, Expr) go through their compiled _override constructors, and proofs in results become fresh locals. Runtest and both oracle tests passed on both Macs. The Morrobay batch probe now accepts 12 of 452 slean fixtures (was 5) and "unsupported or stuck result" fell from 74 to 60. Eight of the twelve were diffed against standard Lean locally and are identical. Not yet diffed: derived_expr_repr, derived_module_setup_json, derived_repr_containers, name_hash_set_filter.

The user's goal now adds: kernel performance on par with slean. A published chart (Apple M4, direct .olean checking, alpha.1) has slean at 5.4s/3.0s for Init on 1/8 threads against our 67s/32.5s, and 12.7s/8.7s for Lean against our 132s/58s. Measured here at a2c7790 on this Mac: Init 62s on one domain, 13s on ten; Lean 118s on one, 23s on ten. A sample of the one-domain Init run puts about half the time in the GC and in Hashtbl growth for the scratch interning table. LEANOX_SLOWEST=N on check prints the N slowest declarations; Init has no dominant ones (top 30 are 15%), so the cost is spread across everything.

In progress, uncommitted: lib/term.ml interns scratch terms in an open-addressing array (Init one domain 57s → 50s kernel) and has Term.recycle to reuse one arena per worker, not yet used. Next: read how slean's kernel gets its speed, reuse arenas and memo tables across declarations, and cut allocation in rewrite and the memo tables. No jobs active. Alpha unchanged.

## 2026-12-13 · Compiled code in native #eval

Native #eval now falls back to compiled library code when kernel reduction sticks. lib/ir_bridge.ml converts closed terms of first-order data to runtime values and back, passes functions as closures that reduce in the kernel, and carries values without a kernel form as handles. Format results print through the compiled Format.pretty, and undisplayable values are retried through repr and toString. See ARCHITECTURE.md under Compiled code in native #eval. Proof checkers never get the hook. The Nat-only Ir_nat prototype, its tool and test are removed.

elab/derived_from_ir.lean, blocked at line 17 since the start of this work, prints the same 30 lines as Lean 4.36.0. The installed-library batch probe on Morrobay with 16 domains gave 447 diagnostics and five accepts in 384s. All five print exactly what standard Lean prints: elab/derived_dec_eq_ord, elab/derived_eliminators, elab/derived_from_ir, env/finish_line_constants and meta/monad_simp_have. Release runtest, test/ir_eval.py and test/eval_command.py --oracle passed on both Macs before the prototype was removed, and runtest and both oracle tests passed locally afterwards.

Instance resolution no longer sees through a type synonym written with def. This fixed Repr Nat resolving to the instance for Lean.SubExpr.Pos. It is an approximation: decode reducibilityCore from imports and use real reducibility instead.

Open in the bridge: constructors with packed scalar fields, handles for results of ordinary definitions, modules whose IR is stored in the .olean, and linking only the modules a call needs instead of the whole import closure (about 1.1s for import Lean). The proper design is still to lower the #eval term to IR and run it whole. Next triage the 447 probe diagnostics by first blocker now that evaluation reaches further. No slean timing comparison yet. No jobs active. Alpha unchanged.

## 2026-12-13 · General IR evaluator matching standard Lean

lib/ir_eval.ml, ir_value.ml and ir_runtime.ml run decoded Lean IR with constructors, scalar fields, closures, join points, references, thunks, floats and byte arrays. test/ir_eval.py passed on both Macs. It compares 48 calls into test/data/ir/Probe.lean with standard Lean byte for byte on one and eight domains. Release runtest, ir_nat_test and the census also passed on both. See ARCHITECTURE.md under Running Lean IR for the design, commands and timings.

A machine resolves each function once and runs tail calls in constant stack. Arrays are persistent with in-place update on linear use. Strings and byte arrays still copy. Externs without an OxCaml definition fall back to Lean code exported under the same C symbol. The census reports 353 externs covered natively or by family, 66 by exported Lean code and 610 open. Family coverage is by name prefix, so an unimplemented operation in a covered family fails when called.

Lean.JsonNumber.lt runs correctly in the evaluator, but native #eval does not use it yet, so derived_from_ir.lean still stops at line 17. Next lower the #eval term to IR, run it in a machine and print through the compiled Repr or ToString instance, as Lean does. Then work down the open extern list: pointer identity, Lean.Expr and Level operations from our own kernel, Task and Promise on domains, IO. Persistent strings are the next data structure. No comparison with slean's interpreter has been measured. No jobs active. Alpha unchanged.

## 2026-12-13 · IR in native #eval and a decoder for the whole library

d724c39 lets native #eval run partial functions with Nat arguments and result from the IR companion of the compiled import that declares them. Only the renderer's checker carries the hook. Kernel and proof checkers never set it, and a theorem using rfl on such a call is still rejected. Ir_nat now requires a matching safe declaration in the defining module. test/eval_command.py --oracle matched standard Lean on a Lake-built module and covers budget exhaustion and a non-Nat signature.

The follow-up commit adds lib/ir.ml, a strict decoder for all of Lean 4.36 IR, and tools/ir_census.exe. All 2,588 installed companions decode with 419,741 function bodies. The only functions called without a body are the 1,029 extern declarations. See ARCHITECTURE.md. Ir_nat is now a client of Ir.

Release runtest passed on both Macs. Lean.olean replayed on Morrobay at d724c39 with 16 domains (175,539 declarations, zero errors, four axioms, 23.9s). derived_from_ir.lean still stops at line 17. It now gets past countDigits.loop and sticks in JsonNumber.normalize, whose for loop has no kernel reduction (Classical.propDecidable).

Next build a general IR evaluator on Ir with objects, closures, join points and boxed scalars, then the externs in census order. Evaluate #eval by compiling the term and running it, as Lean does, instead of reducing in the kernel. Run domains from the start with immutable decoded modules. Compare design and speed with slean's slean-ir and slean-compiler-ir crates.

Morrobay (ssh morrobay, x86_64) now has Lean 4.36.0 and Yojson in the 5.4.0+ox switch. Put /usr/local/bin and ~/.elan/bin on PATH there. Stage trees under ~/.cache/leanox-ZLz3dWw9. No jobs active. Alpha unchanged.

## 2026-12-13 · Executable IR for scalar Nat functions

0b41de5 passed release runtest and test/ir_nat_test.exe with the installed Lean prefix. Both countDigits and countDigits.loop ran directly from Basic.ir at 27 boundary inputs each. Fuel exhaustion checked. See ARCHITECTURE.md for the command. This is a standalone prototype for trusted scalar functions only. Next bind companions to their defining modules and validate erased Nat call conventions before integrating with #eval. Never enable IR during proof checking. derived_from_ir.lean still blocked at line 17. No jobs active. Alpha unchanged.

## 2026-12-13 · Stuck evaluation diagnostics

The unchanged derived_from_ir fixture reached the private partial Lean.JsonNumber.countDigits.loop when comparing numeric request IDs. The new #eval diagnostic lists up to four opaque constants or axioms observed during reduction. Release runtest and eval_command.py --oracle passed. The fixture remains unsupported. Next investigate loading executable Lean IR for partial workers outside kernel reduction. Do not use logical fallback bodies for runtime externs. No jobs remain. Alpha unchanged.

## 2026-12-13 · Derived comparisons

2823d10 passed release runtest and test/eval_command.py --oracle on one and four domains. The unchanged elab/derived_dec_eq_ord.lean accepted on four domains with installed Lean imports (179375 declarations, four axioms). All 17 lines matched standard Lean exactly. See README. No full batch rerun after this change. elab/derived_from_ir.lean now stops on line 17 comparing numeric JsonRpc.RequestID values. Next trace the stuck computation and continue with Repr. No active jobs. Published alpha unchanged.

## 2026-12-13 · Both known Verso false accepts corrected

fd3c4f0 passed release runtest and test/verso.py with --oracle. Inline lean roles participate in dependency scheduling and are checked even after incremental reuse. First error positions match Lean 4.36.0 at 12:36 and 8:36 for the two unchanged doc file map fixtures. Full Verso parsing, multiple errors and general term spans remain open.

Default probe 452 diagnostics. Installed-library batch 451 diagnostics, one acceptance (meta/monad_simp_have.lean). Only the two Verso first lines changed from the preceding batch. Diagnostic counts do not establish correctness. Next focus on actual Repr rendering and expected-type propagation in MetaM. No jobs remain. Published alpha unchanged.

## 2026-12-13 · Batch probe with installed Lean imports

ef7c879 passed release runtest and test/probe_batch.py against the release batch and main executables. The probe revalidated paths and exact bytes and reused imports 141 times across 452 slean files. Before and after caching the first binary view following Init, all statuses and first diagnostics agreed. Median time on reuse was 0.906s and 0.720s in overlapping runs, unsuitable for a speedup claim.

With -I pointing to the Lean 4.36.0 library, 449 diagnostics and three accepts. Standard Lean accepted meta/monad_simp_have.lean independently. Both Verso files remain false accepts. The original no-import baseline is separate. See README for commands. Next tackle unsupported result rendering and expected-type propagation in MetaM. All jobs ended. Alpha unchanged.

## 2026-12-13 · Anonymous examples and trivial

564211b passed release runtest and test/eval_command.py --oracle with the release executable. One and four domains produced the same export as an empty file for ten valid examples. False proofs and public signatures using a private type failed. Standard Lean imported the generated ModExamples module and its module tables contained no temporary example names.

The default probe still reports 450 diagnostics and two Verso reference rejections. The 29 fixtures previously reporting errors at example reached further diagnostics, including five missing Lean imports. Prioritize shared imported environments, tactic syntax and MetaM. No jobs remain. Alpha unchanged.

## 2026-12-13 · Native pure #eval and slean output

e9a49f9 passed dune runtest --profile release and python3 test/eval_command.py _build/default/bin/main.exe --oracle. The entry module emits ordered results after checking. Temporary declarations are checked in their dependency layer and discarded. The data renderer uses whnf and host word size for the evaluation of USize. No kernel change. General Repr, IO, MetaM and nested formatting remain incomplete.

sh tools/check_big_nat.sh matched all stdout bytes on the unchanged compiler/big_nat_literals.lean from the pinned slean checkout on one and four domains. This uses a generated expanded Init environment with 1582 declarations including fixture code and two axioms. Keep it distinct from the default probe.

The unchanged default probe with --oracle still gives 450 diagnostics and two reference rejections. 139 of the original 257 #eval first blockers now report missing Lean. Supplying -I "$(lean --print-prefix)/lib/lean" for meta/whnf_nat_value.lean got past import and show syntax, then reported an expected type is required at line 8. Next prioritize imported environment reuse across probes, metaprogram elaboration, diagnostic matching and further external Arena suites. No jobs active. Alpha unchanged.

## 2026-12-13 · Cedar passes at default fuel

8739c58 cleared all four failures by comparing arithmetic arguments early and exposing matching heads through definition and let reduction. No new primitive or budget change. Standard Lean and the binary checker accepted the balancedResidue regression in test/data/Imported.lean. Before reducing outer lets in the comparison, this regression exhausted fuel.

Release tests and test/olean.sh passed. All 272 prior Arena cases passed plus the pinned Cedar export. Cedar.olean passed with 151772 declarations and 13 axioms. Lean.olean passed with 175539 declarations and four axioms. Both used four domains. README has the Cedar commands. Runs overlapped, so do not use their timings as speedups.

Next work includes #eval and diagnostic comparisons from the slean probe, then larger external suites. All local runs ended. Alpha unchanged.

## 2026-12-13 · Cedar and slean baseline

95a8d4c added tools/probe_slean.py (see README). Both modes saw 450 diagnostics in 452 files. The oracle rejected both native accepts for errors inside Verso docs. Prioritize real #eval support and diagnostic comparisons. The 223 small Arena cases passed with the default budget and with the new explicit --fuel 5000000 option.

Built Cedar at 326d93c24490c90607a3e257318e9c6a049c8116 with Lean 4.36.0 in cedar-lean via lake build +Cedar:olean and lake env leanexport Cedar. The full Arena cedar export failed at default fuel. Both formats at 5M steps per declaration and four domains reported 151772 declarations, 13 axioms and four exhausted budgets, identical to the default binary failures. These are computeBodyValueD_of_extracts, parseDuration?_eq_duration?_of_wf, BitVec.sdiv_pos_lt_INT64_MAX and its _proof_1_10. No Cedar pass. Next isolate these declarations and trace reduction before tuning fuel. A short sample showed stack scanning and term construction. Reproduce with python3 tools/arena.py _ref/arena _build/default/bin/main.exe --suite cedar -j 4 after placing the export in _ref/arena/_build/tests/cedar.ndjson. All runs ended. Alpha unchanged.

## 2026-12-13 · Native proof collection complete

1c5853e passed release tests and make -j 2 native-proofs JOBS=4. All 42 source files elaborated natively and standard Lean accepted every result. There were 33 environments without axioms, three with one, four with two and two with three. The ListLookup environment includes propext, Quot.sound and Classical.choice. Its proof source is unchanged. The native parser accepts Lean resource options as syntax without applying them to LeanOx fuel.

This is the repository proof collection only. Next audit the remaining port against slean and expand external Arena checks, starting with a pinned dependency closure. No jobs remain active. The alpha tag is unchanged.

## 2026-12-13 · Native finite decision proof

32dcb99 passed release tests and make native-ordering native-function-square native-finite JOBS=4. Standard Lean accepted the native FiniteDecision.lean proof with 822 declarations, Quot.sound and propext, and Logic.lean with 1,218 declarations and no axioms. Project tests cover private helper isolation between legacy files at one and four workers. The native frontend handles 41/42 proof files.

ListLookup.lean still needs scoped numeric options. Probing a temporary copy without those options against Init.olean exposed a second gap in inferring the untyped h inside a Fin constructor. Preserve the actual proof source. No jobs remain active. The alpha tag is unchanged.

## 2026-12-13 · Native function squaring

46cc413 passed release tests and make native-function-square JOBS=4. Standard Lean accepted the native proof with 118 declarations and propext. It also accepted the extended Induction.lean examples with 1,217 declarations and zero axioms. The native frontend handles 40/42 proof files. Use the Init.olean roots in the Makefile for named recursor metadata.

The initial failure came from parsing generalizing as a function argument. Explicit induction generalization and one-sided equality placeholders in change are now supported. Next investigate scoped numeric options in ListLookup and private visibility in FiniteDecision. No jobs remain active. The alpha tag is unchanged.

## 2026-12-13 · Native ordering proof

bed14ed passed release tests and make native-ordering JOBS=4. Standard Lean accepted the generated proofs for Ordering.lean (1,298 declarations including propext) and Logic.lean (1,213 declarations without axioms). Decidable case tactics now use falseTrueCases for named and anonymous goals. Duplicate alternatives are rejected. The native frontend handles 39/42 proof files.

The other three reduction files first failed at the named Nat.rec application in FunctionSquare, numeric scoped options in ListLookup and non-module private visibility in FiniteDecision. The six external Arena projects require separate builds. Only small, core and performance exports were present locally. No jobs remain active. The alpha tag is unchanged.

## 2026-12-13 · Performance suite complete

68cf481 passed release tests, make -j 2 prove-reductions JOBS=4, 226 alpha exports, all [46 performance exports](BENCHMARKS.md#finite-decisions) and the 175,539-declaration Lean.olean closure. All 43 earlier performance verdicts were preserved. The three finite magma exports now pass. A modified seven-element countermodel was rejected. No jobs remain active. The alpha tag is unchanged.

Next audit wider Arena coverage and the remaining frontend port against slean. Check available exports and machine resources before starting large external libraries. The four reduction proof files still need native elaboration support. Their standard Lean exports replay successfully.

## 2026-12-13 · Field certificates

2bad666 passed release tests, make -j 2 prove-reductions JOBS=4, 226 alpha exports and the 175,539-declaration Lean.olean closure. [Performance coverage](BENCHMARKS.md#ordering-and-field-certificates) reached 43/46. All 20 field certificates passed. A modified first certificate was rejected. No jobs remain active. The alpha tag is unchanged.

Only magma-list-pair-n7, magma-list-pair-n21 and magma-string-pair-n9 exhaust the default budget. Investigate repeated finite decisions. Keep the actual instance dictionaries in the reduction path, especially for custom DecidablePred and Ord instances. The two list pair sources use zero multiplication, which can remain stuck on a symbolic right operand.

## 2026-12-13 · All performance negatives rejected

f110401 passed release tests, make -j 2 prove-reductions JOBS=4, 226 alpha exports and the 175,539-declaration Lean.olean closure. [Performance coverage](BENCHMARKS.md#boolean-guards-and-list-updates) reached 42/46. All eight expected rejections now give rejections. Four expected accepts exhaust the unchanged step budget. No jobs remain active. The alpha tag is unchanged.

Next investigate grind-field-kernel-cancel and the three magma pair examples. The field case generates 20 certificates. For quicker profiling, the first ends at export line 43128 (cancelInv_0). The preliminary profile points to Mon.mul.go, Bool decisions and Nat comparisons. Test the full export before claiming a verdict.

## 2026-12-13 · Finite and optional indexing

e401208 passed release tests, make -j 2 prove-reductions JOBS=4, 226 alpha exports and the 175,539-declaration Lean.olean closure. [Performance coverage](BENCHMARKS.md#finite-and-optional-indexing) reached 40/46. All earlier verdicts were preserved. Six cases still exhaust the default budget. The published alpha is unchanged. No jobs remain active.

The 80-digit lookup proof now replays. The full magma-string-pair-n9 still needs faster finite enumeration, as do both magma-list-pair cases. The other pending cases are grind-field-kernel-cancel, ite-taken-branch-bad and loop-unfolded-once-bad. Profile the last two under the new checker before choosing the next reduction.

## 2026-12-13 · Squared translations

04008e2 passed release tests, make -j 2 prove-reductions JOBS=4, all 226 alpha exports and the 175,539-declaration Lean.olean closure. [Performance coverage](BENCHMARKS.md#squared-translations) reached 39/46 with two new rejections. Seven cases exhaust the default budget. No jobs remain active.

The magma-list-pair-n7 profile spent 500,000 steps after about 7,805 calls to Fin equality. It enumerates five variables over Fin 7. The n21 source has four variables over Fin 21. Both implement a constant operation through Nat.mul 0 x.val, which needs care because a symbolic right operand can block reduction. Investigate sharing repeated decisions and keep negative tests separate. The alpha tag is unchanged.

## 2026-12-13 · Indexed list lookups

3c4fe2e passed release tests, make prove-list-lookup, the 226 alpha Arena exports and the 175,539-declaration Lean.olean closure. The [performance suite](BENCHMARKS.md#indexed-list-lookups) reached 37/46. Nine cases exhausted the unchanged step budget. No jobs remain active.

Next profile the finite quantifier enumeration in magma-list-pair-n7 and n21. These use a constant operation despite their names. The string case uses List.get and List.concat. Track the five pending negative cases separately. The alpha tag is unchanged.

## 2026-12-13 · Shared arithmetic expressions

ab40c7e passed release tests, make prove-kernel with standard Lean replay, 226 alpha Arena exports and the 175,539-declaration Lean.olean closure. The [performance suite](BENCHMARKS.md#shared-natural-number-offsets) reached 35/46. All 33 previous verdicts were preserved. Eleven cases still exhausted the step budget. No jobs remain active.

Next investigate the magma countermodels and the remaining rejection cases. Keep checking negative verdicts separately from timeouts and budget exhaustion. The alpha tag is unchanged.

## 2026-12-13 · Branch selection during conversion

439f247 passed release tests, the 175,539-declaration Lean.olean closure and all 226 alpha Arena cases. The [extended suite](BENCHMARKS.md#comparing-branches-before-evaluation) improved from 29 to 33 out of 46 without losing any prior verdict. No jobs are active. Thirteen performance cases remain unresolved. Check the literal arithmetic fallback and negative companions next. Watch shared-subterm, args-before-unfold and Char.ofOrdinal_ordinal when changing speculative evaluation. Eager reduction of arbitrary recursor majors regressed library replay during development.

## 2026-12-13 · Delayed substitution

Use 253520f including the follow-up to 739c6a6. Delayed substitution now keeps distinct caches per binder scope and returns to ordinary inference for dependent operands and at the end of a binder chain. The intermediate version passed Std but exhausted the step budget on fueled-chain. The corrected version passed that case repeatedly, all 226 alpha Arena exports, release tests and the 175,539-declaration Lean.olean closure. Tests include sibling scopes, dependent operands and a bound on scratch allocations. See [measurements](BENCHMARKS.md#delayed-substitution-under-binders).

The 46-case Arena performance run at 925242f gave 29 expected verdicts and 17 exhausted budgets. The repeat at 253520f matched the same 29 verdicts and exhausted the same 17 budgets. No jobs remain active. Next investigate speculative congruence on discarded arguments and reduction of conditionals in conversion.

## 2026-12-13 · Nested beta reduction

Commit 925242f batches consecutive lambda applications. See [the measurements](BENCHMARKS.md#nested-beta-reduction) and [ladderBeta](proofs/OpenSubstitution.lean). Both kernels checked the model without axioms. Release tests passed, including rejection of a lambda body that would type-check only after substituting a specific input. The optimized checker passed all 226 alpha Arena exports and the Lean.olean closure with 175,539 declarations and four axioms. The published alpha remains unchanged.

All 46 Arena performance exports are built locally. A separate run of `python3 tools/arena.py _ref/arena CHECKER --suite perf -j 4` started at this checkpoint. Inspect its results before repeating. The app-lam fixture exercises alternating applications and lambdas under a constant head, which the beta optimization does not cover.

## 2026-12-13 · Parallel checker alpha

The [GitHub prerelease](https://github.com/querygraph/leanox/releases/tag/v0.1.0-alpha.1) is public. Both Macs downloaded all six assets anonymously and compared them byte for byte with the staged artifacts. Both architectures passed the isolated installation test on the downloaded packages. A clean public clone at the tag reproduced the named source archive exactly and passed the demo check. Preserve the published tag and assets for reproducibility.

The tagged commit is [416378e](https://github.com/querygraph/leanox/commit/416378eb7663a906c92644ca3324fee990d8b7a0). See the [release notes](release/0.1.0-alpha.1.md) for the archive hashes and [the announcement](blog/leanox.md) for the project goals and an executable rejection example.

Both macOS packages passed isolated installation checks. Run `release/check-install.sh _build/preview` on each architecture with the matching source, checksum and binary files present. The Apple Silicon source archive passed `make build test oracle` and the kernel, scheduler and array proof targets. Both kernels accepted the models. Correspondence with the executable remains open.

The distributed source compatibility run at b7881f6 passed 147 selected modules, 1,446 signatures, 714 structural body comparisons and 23 body comparisons by conversion. Subsequent commit 54fc96b added inference for implicit fields in record literals and passed the targeted regressions. Rerun the full selection after further frontend changes.

Next priorities include broader Kernel Arena coverage, Mathlib replay, and native frontend support for well-founded recursion and arithmetic tactics. Keep release measurements tied to their tested commits.
