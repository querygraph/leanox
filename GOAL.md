# The active goal

Implement the whole of Lean in OxCaml as LeanOx, with the most beautiful,
DRY, parallel-native architecture. Its kernel, the independent checker of
Lean's declarations, is the product: a beautiful Lean on OxCaml, and among
the top of the [Lean Kernel Arena](https://arena.lean-lang.org) (goal of
2026-12-27). The earlier aim, faster than slean on many threads, is met:
on the Arena's Mathlib slean takes 44.5 s and LeanOx 18.3 s.

This file is kept current. When the goal, the status or the next milestone
changes, update it in the same commit. The sections up to "Decisions of 2026-12-30"
are the present: where LeanOx stands, what the last review found, the
targets and what comes next. Everything from "The kernel is the product" on
is the record of how it got here.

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

## Where LeanOx stands (2026-12-30)

On the Arena's board, read on 2026-12-30 at 21:16 PST, with LeanOx at
7beb6b6:

- Every verdict is right: 503 correct, and 12 where either answer counts.
- All of Mathlib takes 484.4 G instructions, 18.26 s with 8 threads and
  7.0 GB. Of 36 checkers that is 23rd by instructions, which is the board's
  order, 12th by time and 26th by memory.
- LeanOx is the only entry of the OCaml family that passes Mathlib.
- Loading takes 8.67 s of the 18.26 and checking 9.33. The run uses 95.9 s
  of processor time, so 5.25 of 8 threads are busy on average, and about
  2.6 while loading (an estimate: the kernel keeps all 8 busy).

| Mathlib on the board | instructions | time | memory |
| --- | ---: | ---: | ---: |
| lojok, first by instructions | 64.0 G | 24.4 s | 7.3 GB |
| Diesis | 83.2 G | 13.3 s | 9.6 GB |
| PluPlu, first by time | 155.7 G | 5.1 s | 3.9 GB |
| sieve | 156.6 G | 11.1 s | 3.3 GB |
| Orleans | 165.0 G | 6.0 s | 5.4 GB |
| BLean, tenth by instructions and fifth by time | 210.0 G | 9.6 s | 4.3 GB |
| corn | 291.2 G | 5.7 s | 0.7 GB |
| gruszka, tenth by time | 385.0 G | 12.0 s | 2.4 GB |
| LeanOx | 484.4 G | 18.3 s | 7.0 GB |

The board sums instructions over all threads. The five checkers with the
fewest take 13 to 65 s, and three of them run on one thread. The group that
is both frugal and fast is PluPlu, sieve, Orleans and BLean.

Pull request 677 to the Arena proposes c86fbdc since 2026-12-30, 21:57
PST: every worker fetches a file's blocks. It passed the full check
([HANDOFF](HANDOFF.md)), and with 8 processors it takes 0.93 to 0.94 of
3a9e566's time on Mathlib, loading in 7.6 s where that took 9.2
([FASTER](FASTER.md)).

## Review of 2026-12-30

The whole project was read again: the documents, the kernel, the reader,
the scheduler, the saved instruction profiles, and four of the leading
checkers whose licences allow it (PluPlu, Orleans, lojok and Diesis). The
measurements are in [FASTER](FASTER.md), "Review: where a check of Mathlib
spends its instructions".

**The leaders use LeanOx's kernel design.** All four evaluate terms to
values that are kept once, remember a term's value by the values it reads,
leave an argument unevaluated when no later type mentions it, and name an
opened binder by its type. None of them does a different kind of work, and
the counts of steps agree within a small factor. They differ in two places:

1. **Reading.** A line costs them 100 to 250 instructions, all told, and
   LeanOx about 1,000. Their readers have no coordinating thread, put
   nothing on a heap, and write each term once, finished. LeanOx's reader
   passes constants, names and declarations to one thread as objects and
   decodes them a second time, asks a shared table about every term's
   first copy, and resolves constants afterwards by their spelling.
2. **The cost of a step.** On the same input LeanOx works out as many
   values as PluPlu and asks its tables two and a half times as often. A
   question about an open term costs about 180 instructions here, whether
   for its value or its type. The leaders' kernels also rest on
   machine-level layout, vector instructions and builds guided by a
   profile, which is the part that carries over least.

**Where the instructions go.** The first 2 GB of Mathlib on one worker,
137.0 G: reading 25%, the kernel 62% (of that: evaluation 58%, inference
22%, conversion and reduction 15%, universe levels 5%), the collector 6%.
Nothing stands out inside the kernel: the largest function is the lookup
of an open term's value, 11% of everything.

**What OxCaml can check for us, tried on 5.4.0+ox in small files:**

- `Domain.Safe.spawn` refuses a worker that writes a counter of its parent
  or reads a plain Bigarray. A frozen table crosses to the workers by one
  declared assertion, and immutable arrays and atomics cross with none. So
  the rule "the store is frozen, a worker owns its tables", which code
  review enforces today, can be the compiler's.
- `[@zero_alloc]` is checked by this compiler. The documents say that the
  evaluator's hot path does not allocate. It still does in places (the
  universe levels of a constant, a few closures).
- An array of unboxed 32-bit integers compiles to as many instructions as
  the Bigarray under `Ints` (14 a round in the lookup's loops either way).
  That is no lever, and it is closed with the three found earlier: raw
  pointers, untagged integers and vector hashing.

**What is not beautiful yet.** `nbe.ml` is 2,586 lines in which values,
terms, levels, level lists, substitutions and stack positions are all
`int`. There are two readers of an export, and the fast one has a
coordinator. Parallel safety is a convention. This file had become a log.

## Targets

1. **Right, always.** Every Arena verdict, every Mathlib declaration, and
   agreement with stock Lean on the random tests, at every step.
2. **Instructions on Mathlib:** 420 G or less with the new reader, then
   350 G or less with the kernel steps. On today's board those are 20th
   and 17th.
3. **Time with 8 threads:** 13 s or less with the new reader, then 9.5 s
   or less with the kernel steps and checking while the file arrives. On
   today's board those are 11th and 5th.
4. **Memory:** 5 GB or less.
5. **Beauty that a reader can check:** no kernel file over 1,000 lines;
   values, terms, levels and frames are distinct types; the hot path is
   `[@zero_alloc]`; the kernel's parallel code compiles under
   `Domain.Safe.spawn`; one fast reader, with the exact reader behind it.

The top ten by instructions begins at 210 G. That needs a kernel 2.2 times
cheaper than today's, and this review found no change of design of that
size: each candidate below is worth 3 to 8% by its bound. The leaders
reached their counts through hundreds of small machine-level steps, which
[AGENTS](AGENTS.md) rules out here. So on this board LeanOx can be among
the first by time and in the middle by instructions. If a measurement
below shows more, the targets move.

## Next steps, in order

Proposed on 2026-12-30 and agreed the same day; step 1 is in work. Each
step ends with the full check of [HANDOFF](HANDOFF.md), the instruction
count of the 2 GB piece on one worker, and paired rounds on Mathlib with
8 processors.
Where a step takes an idea from another checker, [NOTICE](NOTICE) names
it when the step lands.

**1. One reader, on every worker.** The largest sure gain: reading is a
quarter of all instructions, most of the loading time and 2 GB of memory.

- Every kind of line is finished by the worker that reads it. Terms as
  now. Names and levels go to flat tables at their export ids. A constant
  is complete at once: it holds its name's id and its levels. Declarations
  go to flat records by block.
- No coordinating thread and no join per batch. Workers claim blocks. That
  ids are dense, and the number of each declaration, follow from sums over
  the blocks. A constant finds its declaration through a table by name id
  that the declarations fill, and no longer by its spelling. For that a
  name must be written once: a second id for the same name sends the file
  to the exact reader.
- Nothing is allocated on OCaml's heap for a line, and nothing is decoded
  twice.
- A term first asks the newest of its parts for its first copy, through a
  link to the last term made of that part, and only then the shared table.
  Today every term tries 5.4 places of a 2 GB table, each with a locked
  instruction. The first copy stays the first in the file.
- The fast reader refuses nothing. Whatever it does not know, or would
  store differently from the exact reader, sends the file there, as today.

Gate: the store equals today's word for word on the Arena's tests, on
Mathlib for Lean 4.37 and 4.38 and on Lean's own libraries, and every
refusal stays. Expected: 484 G to about 420 G, loading 8.7 s to 3 or 4 s,
7.0 GB to about 5 GB. Stop and rethink if the piece's reading does not
fall below 20 G (it is about 34 G now).

**2. A kernel that reads as it works.** No instruction changes.

- Values, terms, levels, level lists, substitutions and frames become
  distinct private integer types, each with the module that owns its table.
- `nbe.ml` becomes six modules: values and their tables; frames and the
  caches keyed by them; evaluation; reduction with conversion; inference;
  and the worker's life. The three in the middle are its three recursive
  groups today.

Gate: the piece's instruction count within 0.2%, and the same time on
Mathlib. This makes every later kernel step a change to one module.

**3. Fewer and cheaper questions in the kernel.** One counting build
first, a day's work, then the candidates in the order of what it shows. A
candidate is built only if it is worth 4% of the piece or more and adds no
argument about soundness that is not written down beside the code.

- *A frame has an identity.* A frame gets a number when it is made, and a
  term's value and type are first looked up by term and frame number, two
  words, before the lookup by the values it reads. The count to take: how
  many of the piece's 124 M lookups of open terms are asked in the frame
  that stored the answer. By estimate it pays from one in nine.
- *One entry for a term's value and its type,* and the checked type kept
  on the value, so that an argument whose value is at hand is not asked
  for its type. Tried in part on 2026-12-29 for 1.6%; the count to take is
  how many questions the whole of it removes. It needs a written rule for a
  value that does not show all of its term.
- *The order of the light declarations.* Sorted by the types of their
  first binders, neighbours share more. One counted run on one worker
  decides.
- *Keys read as a window.* Three in four lookups read only the last eight
  slots of their frame. Four 64-bit reads replace the loop. Bounded at
  about 4%, so it comes last and only if the first candidate leaves enough
  lookups by value.
- *A new value interned beside its newest part,* not in one large table.
  For time more than for instructions; count the probes first.

**4. No allocation, by the compiler's word.** `[@zero_alloc]` on
evaluation, conversion and inference, and the allocations it finds
removed. Count the collector's stops of all domains on Mathlib first: the
collector is 6% of the instructions, and with 8 domains each small
collection stops them all.

**5. Parallel code that the compiler checks.** `Parallel` takes portable
closures and starts its domains with `Domain.Safe.spawn`. The frozen store
crosses by one assertion where it is frozen. The reader's shared rows are
written through one small module that states its rule: a row is written
once by one domain and read by others only after its seal. First for the
kernel's path, then for the rest.

**6. Checking while the file arrives.** Once reading is cheap, a worker's
loop chooses between the next block and declarations whose terms are
sealed. Worth about 2 s of the time and nothing in instructions.

Not planned, and why:

- *A fast kernel that only accepts, in front of an exact one,* as in
  PluPlu, Orleans and lojok. It lets tables forget and the hot path give
  up, and saves little by itself: the exact table of closed applications
  is 0.6% of the instructions here. One kernel that decides both ways is
  what LeanOx is.
- *Recursors compared and not generated.* Bounded at 2 to 3% of Mathlib,
  for new rules where a mistake would be unsound.
- *Larger sessions and caches.* They trade time and memory for
  instructions; the present sizes were chosen on 2026-12-29.
- *bee-lean and lean-meat.* Their licence is MIT with a "No Claude"
  clause, which every derived work must carry. Nothing here draws on
  them, and they stay unread (decided 2026-12-30).

## Decisions of 2026-12-30

The owner's, given the same evening:

1. The steps go ahead in the order above. Step 1 has begun.
2. Time with 8 threads leads when it and the instruction count disagree.
   Only the sizes of sessions and caches set them against each other
   today.
3. bee-lean and lean-meat stay unread.

Still open, and not before step 2 is done: does the frozen native front
end leave `main`, as the strategy of 2026-12-14 says it will? The kernel,
its reader and its scheduler would then be a library of their own that
can be read without the rest.

## The kernel is the product (decided 2026-12-20)

LeanOx's own kernel, the independent checker of Lean's declarations, is
the product, and speed work goes there. Running Lean's front end on the
LeanOx runtime stays as it is: correct (all of Mathlib matches stock),
the proof of interoperation, and no longer the target of speed work.

Why (FASTER.md, 2026-12-20): the front end on LeanOx runs at 3.1-3.7x
stock, the gap spread over the whole runtime with no lever over 3%;
reference counts would bring it to about 2-2.5x and passing slean
(1.7-2.4x faster than stock, 1.7.0) would also need a new code
generator, rebuilding both runtime and compiler. The kernel is LeanOx's
own code, its best ratio (2-3x stock per thread before tuning), and its
work parallelizes across declarations over the frozen shared store,
where elaboration is mostly sequential.

Milestone: the fastest checker of Lean's libraries on many threads,
measured with `make bench-references` against slean's and gruszka's
checkers on the same inputs (an installed module or an NDJSON export),
from `Lean` up to Mathlib. First measurement (2026-12-20): on the
`Lean` closure at 8 workers LeanOx takes 2.58 s to slean-kcheck's
3.46 s (1.34x faster); declaration counts differ
(224,592 vs 216,012) because LeanOx counts constructors and
recursors separately (FASTER). At one worker: 13.94 s to 18.33 s
(1.31x); both scale about 5.4x to eight workers. All of
Mathlib at 8 workers, three rounds: 19.5 s to slean's 27.5 s by
minimum (1.41x; 1.26-1.34x by median), with 1.22x slean's instructions
(from 1.93x before eval_at kept a proof's sharing), and by footprint 1.3x slean's memory
(3.2 GB to 2.5 GB, from 4.5 GB before the load stopped doubling its
buffers; the resident sets compared earlier counted mapped files). On the `Lean` closure at 1407d8f: 2.26 s to slean's 3.14 s (1.39x).
On the same closure as a lean4export export, every checker reading the
same input (FASTER, 2026-12-20): LeanOx 3.83 s, slean 1.30 s, gruszka
1.30 s. The .olean leads are in loading; with every term in memory
slean's kernel is 1.3-1.6x faster than LeanOx's, and LeanOx's NDJSON
reader is 12x slower. All of Mathlib as an export: LeanOx 30.1 s,
slean 12.0 s, gruszka 12.1 s (LeanOx reads 16.1 s, checks 13.7 s; slean
1.1 s and 10.9 s). The one-pass reader (2026-12-21) brought the Mathlib export to 26.0 s
(load 12.0 s) and 5.4 GB; with workers writing and sealing terms in
place and the coordinator overlapped, to about 20.6 s (load 6.6-7.0 s;
slean 12.0 s, its kernel 10.9 s against LeanOx's 13.7-14.0 s). With a
batch's leftover seals beside the next batch (2026-12-21): 18.1 s
(load 5.75 s, kernel 12.3 s). Installed Mathlib again at 8 workers,
three rounds, slean at 1f374073a (after its 1.7): LeanOx 17.3 s to
slean's 26.0 s by minimum (1.50x), 3.2 GB to 2.4 GB, 947B to 787B
instructions.

Now (2026-12-23): agreement with stock is tested, not assumed. `make
kernel-fuzz` must show no difference but the documented ones before a
release. The first check of a library no longer waits for the cache
(Mathlib 27.4 s to 20.7 s), and `--trust-dependencies` checks a project's
own library alone (0.93 s over Mathlib with a valid cache).

Where it stands (FASTER, 2026-12-21). On installed .olean files, with
stock Lean as the front end, LeanOx is the fastest checker measured.
On the Mathlib export slean at 1f374073a takes 9.7-10.0 s (read 0.9 s,
check 8.8-9.0 s) to LeanOx's 17.8-18.3 s (load 5.75 s, kernel
12.1-12.5 s), 1.85x; ten workers change neither. The bounds say about
15-16 s is reachable: the reader's floor is about 3.5 s (parse 2.0 s)
and the kernel gap (1.37x at eight workers, 1.4x at one) has no single
cause: the two kernels make the same evaluations at the same cost per
call. What is left in the reader is in pieces under 0.5 s each
(coordinator: file reads 0.95, declarations 0.85, names 0.7, constants
0.45 s; a loop for Record's numbers gave 2.5% of the parse). The
milestone is judged on installed .olean files, the native input, with
exports as the like-for-like kernel comparison (2026-12-21). Prepacked:
LeanOx's warm store cache 12.0 s to slean's package pack 14.3-14.7 s.
On Morrobay's 18 cores the kernel scales (Lean export 12.7 -> 1.23 s at
24 workers) and the load does not past eight workers, on either input.
Installed Mathlib on Morrobay (FASTER, 2026-12-21): LeanOx ahead of
slean at every count from 4 to 36 workers, 18.5 s to 23.4 s at 24, its
kernel 1.27-1.39x faster there; its load (7.8-10.8 s) is 44% of the run
at 24 workers. Stock leanchecker replays the Lean closure in 76 s on
one thread; LeanOx takes 13.9 s on one and about 2.3 s on eight.
`lake env leanox check Mathlib` checks a project by module name.
`make install` puts `leanox` on the path; README and BENCHMARKS carry
the usage and the numbers. Measured and closed on 2026-12-21 (FASTER):
the .olean load past eight workers is bound by the OS's page faults
(open and assemble spend ten times their own CPU in the system), and
an evaluator over untagged integers would win under 1%.
The load no longer unmaps beside its parallel work (assembly in runs
of modules, releases on one domain): 16.5 s at 24 workers and 15.5 s
at 36 on that machine (18.5 and 20.1 before; slean 23.4 and 24.1).
Three interleaved rounds there in the evening, medians: 29.1 / 18.2
/ 16.4 / 15.0 s at 8 / 16 / 24 / 36 workers to slean's 37.9 / 25.0 /
22.5 / 20.0 (1.30-1.37x).
On Linux (a 16-CPU VM on that machine, FASTER): 21.7 s to slean's
35.2 at 16 workers, after moving a Linux-only page release out of the
parallel decode.
Lazy universe levels were read again and closed: part of 9%, at the
cost of one id for one meaning.
0.2.0 is released (2026-12-21). On 2026-12-23 slean's current kernel
takes 57 s on the Mathlib export to LeanOx's 20 s at eight workers
(FASTER). 0.3.0 is released (2026-12-23): exactly Lean's recursors,
random tests against stock, the cache written after the verdict and
`--trust-dependencies`. 0.3.1 is released
(2026-12-24), with Linux packages: the cache survives an
edit: only the changed modules and their importers are decoded again, so
a trusted check of a project on Mathlib takes 1.2 s after an edit, not 5.3.
0.3.2 is released (2026-12-24) with Lean 4.38: the kernel checks
4.38.0-rc1's own library (237,565 declarations, 0 errors) and exports by
that Lean's rules, and gives the right verdict on all 483 small tests of
the Lean Kernel Arena, and Mathlib for it (845,099). 0.3.5 is released
(2026-12-29): a gap for files past 2^30 lines. 0.3.4 is released
(2026-12-27): an inductive type that LeanOx wrongly refused. 0.3.3 is released (2026-12-24): deep
recursion refuses a declaration and no longer crashes, and exports from
Lean 4.34 to 4.36 are read. LeanOx is in the arena since
2026-12-25: 502 of 502 scored tests right; Mathlib in 21.6 s, 7th of 27 by
time and 17th by instructions (1,051 G; aitp 238 G). 8 of the 21 s are
reading the export. On the December 27 board at 22:51 UTC,
the same entry was 15th of 33 Mathlib acceptances by elapsed time
and 23rd by instructions.

**Next milestone · [Arena review 1](ASTRA-REVIEW1.md).** The local 0.3.4
build matched all 502 scored answers, but on the BLean book's examples
it accepted 15 files stock Lean 4.37 rejects and reported a different
first failure on 23 more. The legacy conversion repair now agrees on both
books at 1 and 8 workers, including all first failures. Dropped the
application hashing experiment. Disjoint row ranges and fixed-arity
decoding cut median paired instructions 6.9% on Mathlib at eight
workers against the repaired baseline. Elapsed ratios varied from
0.824 to 1.330 on a busy Mac. All 20 slean kernel fixtures at
302d8b49c0 now agree with stock, including the inferred syntax of
dependent lets. Next recover six stock accepts from slean's shapes
generator on large symbolic recursions. Repeat the
[comparison](bench/astra1/reader.txt) on isolated Linux cores
before deciding whether to submit.

**Submitted, 2026-12-28.** Commit 424fe85 is proposed to the Arena (pull
request 653): Mathlib in 714 G instructions against 990 on the Mac. On
x86 Linux checking takes 22.4 s against 27.1, but reading 18.2 against
13.3, so the whole time is the same. It also closes the gap for huge files
and the endless count of `Nat.zero`. Next is the time to read.

**Submitted, 2026-12-27.** Commit 9d00de8 is on the Arena (pull
request 635): 14.6% fewer instructions than 0.3.4 on Mathlib, 5% less time
than 0.3.3 on x86 Linux, all 502 scored files right. The six accepts from
slean's shapes are recovered. Next is the kernel's own work.

## Strategy for the front end (decided 2026-12-14)

LeanOx runs **Lean's own compiled front end** (parser, elaborator,
tactics, compiler, all as the IR in Lean's `.ir` files) on the LeanOx
runtime, with LeanOx's own kernel checking every declaration. The whole of
Lean comes from Lean itself, so coverage is the runtime's job: every
extern implemented once in OxCaml, each checked against Lean by the IR
oracle test. What is ours, and where we aim to win, is the runtime,
the evaluator, the kernel and the parallel scheduling of their work.
The hand-written front end (`leanox native`) stays only while it is the
comparison point; once Lean's front end runs on LeanOx, it goes.

**Native front end frozen (2026-12-16).** Lean's front end on LeanOx now
rebuilds all 2,419 Lean modules and 2,107 Mathlib closure modules with
matching declarations, so the native front end is frozen at its current
coverage (183 replayed stock modules). Keep its suites passing as a
comparison point and test fixture. Fix bugs, but add no new elaboration
coverage. It cannot elaborate Mathlib's tactics and notations without
running Lean code, and every generated helper (`match_N`, equations,
splitters, instance names) would duplicate Lean's elaborator. Coverage
work goes to full Mathlib on Lean's front end. Speed work goes to the
ahead-of-time runtime.

## Native front end experiment (branch `native-frontend`)

The frozen native front end may be resumed by an independent agent when
there are cycles, on the long-lived branch `native-frontend`, in its own
worktree. `main` keeps the freeze. The experiment lives beside the main
path only until the comparison below decides it, then one of them goes.

**Ownership.** Found with `ocamldep` reachability (2026-12-16): 148
modules are reachable from `Native`, and 98 of them are shared with the
kernel, the store and the IR runtime. The agent changes freely only these
42 native-only modules:

Application Auto_bound Class_info Constraints Constructor_helpers
Ctor_elim Decl_name_gen Derive Derive_beq Derive_unary Do_notation
Enum_eq Enum_match Equation Eval_command Field_lookup Field_tactic
Instance_index Ir_bridge Local_rec Loops_prelude Match_pattern Matcher
Nat_table Native No_confusion Prelude Quantifier Ranges_prelude Reads
Scope Simp_index Simple_equation Structural_helpers Structure_fields
Structure_literal Synth_instance Tactic Unify Verso Visibility
Wrap_instance

These eight modules are reached only from `Native` inside `lib`, but
main-path tools use them directly: Emit (ir_aot), Export, Imports
(compare_modules, used by the Mathlib comparison), Lexer, Parser and
Section (check_headers, which builds the Mathlib import graph), Project
(source comparison) and Olean_extensions. The agent may change them only
if `make check-headers` output and `compare_modules` results stay
identical. Every change to the other 98 shared modules lands on `main`
first, with the usual measurements, and reaches the branch by rebase.
Rebase onto `main` at least weekly. Recompute the lists when the module
graph changes.

**Gates on every checkpoint.** `make test`, `test/olean.sh`, the
adversarial exports, `make check-stock` (183 modules, never fewer) and
`make check-facades` (225 modules). No regression on shared paths by
`tools/ab.sh` at one and eight domains.

**Comparison, decided in advance.** The reference is Lean's front end on
LeanOx, whose declarations match stock Lean on all of Lean and on the
Mathlib closure. Report for the same modules:
- coverage: modules whose declarations match exactly, of the 2,419 Lean
  and 9,117 Mathlib modules;
- speed: wall time at one and eight or more domains against Lean's front
  end on LeanOx (interpreted and AOT), stock Lean and slean;
- size: lines of the native-only modules per covered module.

The native front end returns to `main` only as a fast path, falling back
to Lean's front end per module, and only if it matches exactly wherever
it is used and makes the many-domain build of the Lean library at least
1.5x faster end to end than the main path alone at the time. Otherwise
the branch is archived. It cannot run Mathlib's own tactics or notation
without executing Lean code, so a full replacement is not a goal.

## Where we stand (2026-12-17)

**Lean 4.37 (2026-12-17).** LeanOx now targets Lean 4.37.0: olean v4
with the ModuleData constant tries, 4.37's front end externs and runtime
semantics, its kernel's structure eta, and the native writer's
per-module instance and simp summaries. `@oracle` and `@runtest` pass.
**All of Mathlib v4.36.0 on Lean's front end (2026-12-17, dfaeee5).**
Lean's compiled front end, running on the LeanOx runtime with every
declaration checked by the LeanOx kernel, built all 9,117 modules of
Mathlib and its dependencies with output identical to stock Lean: 0
different modules, 612,988 declarations and 400,744 IR declarations
compared; a downstream client matched too. The final kernel audit
rechecked all 9,117 modules: 807,070 declarations, 0 errors, 29.9 s at
16 domains on Morrobay. The run took 9.7 h on 16 processes over three
stages (2,107, then 4,512, then 2,498 modules); the five kernel
failures in between were fixed (2a28951, dfaeee5). slean comparisons
stay on 4.36 until slean moves.
**Mathlib v4.37.0 (2026-12-18).** The first 4.37 run matched 8,693 of
9,211 modules. It exposed missing allocation heartbeats (36dfcf5) and
budgeted equality charges (626d4ee). Two aesop proofs still differ in a
kernel-valid way: Lean's `instantiateMVars` copies by reference count,
and LeanOx cannot see reference counts (ARCHITECTURE.md, Ir_expr_compare).
The run with these fixes (d00ccdc, 2026-12-20) matched 8,731 of 8,793
modules built; the other two hit the host's open-file limit and match
on rerun, and the 60 behind them, built afterwards, match too (2,
58: 3,805 declarations, 4,037 IR declarations), so all 8,793 modules
of Mathlib v4.37.0 match stock. The only IR
differences are the two known ones (a Finset proof, Echelon.Cert), and
LeanOx's kernel checked the 511,259 declarations of the 4,314 modules
it audited with 0 errors. Runs record matching modules as they go, so
they resume (a64224e).


**Kernel: done to the bar.** `leanox check` verifies Lean's `Init`, `Std`
and `Lean` libraries from their `.olean` files (212,552 declarations, 0
errors), with an evaluation kernel over a frozen store shared by all
domains.

**Standalone binary import.** Decoding the 59,979 default declarations
of Init into the native environment takes 1.492 s median on eight
domains, down from 1.609 s. Peak RSS fell from 1,469 to 1,199 MB.
The direct kernel checker uses a separate flat store. Lake startup
showed no reliable change from the decoder's new address keys.

**Store cache and proof blocks.** The first check of a root builds a
store for its closure, keyed by the LeanOx build, format, search path,
resolved imports and file stamps. Later checks map its term arrays and
read proof blocks on demand. The cache is trusted like the inputs.
Format 2 promotes expressions shared by multiple proofs to the frozen
store when constructing the cache. Init's cache fell from 267 to 185 MB,
Lean's from 570 to 431 MB. With caching off or a miss in a read-only
directory, the same decoder leaves proof-only expressions in the source
files and shares them through each worker's session memo. Existing
read-only hits still map directly.

**Parallel checking.** A priority queue selects the 512 largest jobs
in a single pass. Each check owns its workers and gives back their
final chunks. Across all changes since 538ab34, seven interleaved
pairs on the M1 Max at eight workers gave these median totals in
seconds, including loading.

| Library | Warm before | Warm now | Direct before | Direct now |
| --- | ---: | ---: | ---: | ---: |
| Init | 0.686 | 0.651 | 0.916 | 0.905 |
| Std | 1.163 | 1.049 | 1.680 | 1.556 |
| Lean | 1.585 | 1.452 | 2.440 | 2.413 |

The small direct differences on Init and Lean are within normal
variation. Smaller sessions saved memory but slowed Lean. Keep the
existing size pending larger-library profiles. See FASTER.md for the
Rust review through slean 1066636f3 and Gruszka 3e395ad, component
measurements, cold starts and memory. The review through slean
b7da773b9 and Gruszka 3e395ad added `tools/nbe_profile` for profiling
individual proofs. Pair the value counts with `LEANOX_SLOWEST` before
changing session sizes or the evaluator layout.

**Rust comparison refreshed on 2026-12-15.** At eight workers, reading
the installed Lean modules with proofs deferred, LeanOx 281ee2d took
2.315 s median and slean 425d51c3d took 3.340 s. They reported 212,552 and
204,450 declarations respectively. An earlier LeanOx build (79985fc)
took 1.470 s with its mapped store. On the Init export LeanOx took
1.530 s, slean .700 s and Gruszka 3e395ad .580 s on the same NDJSON
file. An earlier Gruszka run took .530 s on prepacked Susz. These are launch-to-exit
wall times from `make bench-references`. See FASTER.md for commands.
The review through slean f639ef078 verified pending
cancellation, missing locals and metadata on loaded constants.
The 77ec0492d review found divergences in heartbeat limits, anonymous
constant lookup and compacted integers larger than 64 KiB. Gruszka
remained at 3e395ad. The next 64 slean commits through f4c93788d
prompted checks of indices before packing, inductive timeouts,
kernel limits and diagnostics. See the kernel coverage notes below.
The next 16 commits through 313a2b657 extended the nested projection
test and turned off region rollback after severe recomputation on
large proofs. Keep sharing within each proof. The next 11 through
d76565a21 added module comparison, faster image hits and in-place
list appends. LeanOx now checks both generated module views. Its
store cache already tries a validated hit before loading the import
graph. The repeated singleton append probe grew linearly through
80,000 elements with versioned arrays. Nine more commits through
d82f94223 prompted tests for local variable identity and DIMACS
output across the 64-bit boundary. Both agree with Lean. The next
eleven through 56015c282 merged frontend crates and enabled more
direct calls. LeanOx already resolves named IR calls once. All twenty
slean kernel fixtures agreed. Gruszka is unchanged.
The next 30 commits through 425d51c3d included 7319dd97f on
abbreviations in lazy delta reduction. With that change a comparison
through 256 equal-height definitions takes eight kernel steps in each
direction, down from 264. The full Lean comparison on eight domains
was near parity. All 232 small export diagnostics and exit codes
agreed. See [FASTER.md](FASTER.md) for the interleaved measurements.
The next four commits through 46b98a4fb included slean's move of
word remainders, powers and decimal conversion to Rust. LeanOx runs
the pinned Lean definitions. The new `crossWidths` oracle agrees with
stock Lean on one and eight domains, including a natural divisor wider
than its dividend. All twenty kernel fixtures still match. Gruszka
remains at 3e395ad.
The next five commits through 4586985d4 prompted two more checks.
The IR oracle exercises the computed hashes of all ten BVExpr
constructors. The source comparison checks an `omega` proof that
uses the same large literal repeatedly and a client that consumes
the proof. This checks terms and behavior. Binary sharing and file
layout may differ between implementations.
The next eight commits through bd489c740 included Rust ports of
channels and cancellation contexts. LeanOx runs the pinned library's
definitions over its task cells. Closing a full buffer, rendezvous
after close and cancelling one branch before its parent agree with
Lean on one and eight domains. The twenty slean fixtures still agree.
Gruszka remains at 3e395ad.
The next 21 slean commits through aae365118 included 6459bbbda on
delaying arithmetic during conversion. In LeanOx, a wrapped addition
over a chain of 256 additions now needs zero extra evaluator values
instead of 257. The checker accepts both orientations of a wrapper
proof under a tight numeral limit and still enforces that limit when
the proof requires evaluating the power. Gruszka stayed at 3e395ad.

Overlapping parsing and ordered resolution first cut the export
time from 6.62 to 5.55 s. Direct packing, typed binder records and
paged id tables then took Init from 5.58 to 4.05 s median on eight
domains and 12.33 to 9.12 s on one. At eight domains, peak memory
fell from 1,801 to 1,391 MB. Workers now split records in reusable
buffers. Against 2794220, eight-domain Init checks went from 4.08 to
3.01 s and Std from 6.97 to 5.32 s. Reading took 1.87 s of
the 3.01 s on Init. All changes together against 4df2dbe reduced
eight-domain Init time from 5.54 to 3.01 s and peak RSS from 1,805
to 1,355 MB in the final five pairs. These series use the internal
checker timer.

**Compact export graph.** Applying slean's integer links to the same
validated reader reduced eight-domain median Init checks from 2.964
to 1.896 s and Std from 5.394 to 3.406 s in five interleaved pairs
against 4bb23d0. Median peak RSS fell from 1,365 to 985 MB and from
2,171 to 1,479 MB respectively. Three one-domain Init pairs went
from 8.739 to 7.405 s. The timer now counts packing in load. On Init
the median load was 1.183 s at eight domains. The ordinary and compact
readers froze byte-identical snapshots. All 232 small exports retained
the same diagnostics and exit codes. `check -` accepts exports over
standard input, including replay with `--oracle`.

**In-place decoding.** Workers now read applications and binders
directly from reusable byte arrays, as in slean. Gruszka uses Susz
expression ids directly. LeanOx verifies the corresponding mapping
while reading and stores exceptional mappings explicitly. Against
a6483cf, six alternating pairs on eight domains cut Init checks from
1.982 to 1.742 s median and Std from 3.698 to 3.248 s. Peak RSS fell
from 991 to 901 MB and from 1,491 to 1,363 MB. On one domain Init
went from 8.003 to 6.905 s in three pairs. The reader and packer
allocated 1.17 GB, down from 2.66 GB. Eight-domain Init load alone
still took .993 s in that series.

**Reuse across batches.** Alternating two sets of decoded blocks
reduced median eight-domain Init load from 1.038 to .890 s, and
from .985 to .839 s with the starting order reversed. Median Std
checks went from 3.243 to 2.935 s and peak RSS from 1,351 to 1,259 MB.
The validated stores were byte-identical. Init still spends about
.38 s packing the graph. A readiness probe based on slean's bulk
builder found that 84.6% of Init terms and 82.5% of Std terms could
compute child summaries in the first pass. Preserve the exact
reachable postorder and diagnostics in any parallel implementation.
See FASTER.md for the workloads and counts.
The open-term inference cache now returns the environment and type
together, saving 128 KiB per worker. Neither application-prefix trial
showed a dependable time saving.

**Kernel review.** Both checkers now enforce the same visibility
rules inside inductive blocks, even after inference on a later line.
The store also accepts partial definitions whose `all` metadata names
inductive types, as in Mathlib's `compile_inductive`. Reproduced on
Lean 4.36.0 with a generated module. Full Mathlib remains unverified.
The store now agrees with Lean and the export checker on both
`nested-redex-aux` and `vanishing-occurrence`. Constructor syntax drives
the choice of recursor check. A generated Lean module also tests both
cases through the installed module loader. Broader nested inductive
coverage still needs differential testing.

Earlier kernel comparisons, before the store cache and evaluator changes:

| Kernel, seconds | 1 thread | 8 threads | 16 threads |
| --- | --- | --- | --- |
| Lean, M1 Max: LeanOx / slean | 10.94 / 9.20 | 2.51 / 2.89 | |
| Lean, M1 Max, 2026-12-15 (lazy proofs; best of 2, loaded machine): LeanOx / slean | 11.18 / 8.96 | 2.61 / 2.92 | |
| Init, M1 Max, 2026-12-15: LeanOx / slean | 5.54 / 3.88 | 1.06 / 1.22 | |
| Lean, Xeon 18-core: LeanOx / slean | 13.19 / 11.52 | 3.81 / 3.68 | 2.93 / 3.02 |
| Std, Xeon 18-core: LeanOx / slean | 9.80 / 8.22 | 2.52 / 2.61 | 1.80 / 2.24 |

In those runs, about 1.2x slean on one thread; ahead at eight threads on the M1 Max and
at sixteen on the Xeon. Gruszka (a Rust kernel, measured 2026-12-14 on the M1
Max, `FASTER.md`) is about 2x faster than our kernel on one and on eight
workers (Lean: 5.39 s / 1.01 s against our 10.1 s / 2.44 s), with a tenth
of the memory: it is the bar the kernel now aims at. Charts: `bench/compare.png`, data
`bench/morrobay.json`. The December 15 profile after the evaluator changes and before format 2
puts Init at 4.35 s against Gruszka's 3.05 s on one worker. Profile cache
misses by instruction before changing the evaluator layout again.

**Native source coverage.** The native parser handles implicit section
variables with types inferred from later binders, and focused `show`
goals. The installed source scan now parses 489 of 2,419 modules.
The main installed build suite includes 183 modules across Init (62),
Std (50) and Lean (71). Lean.Elab.Tactic.Grind.Anchor now replays and
matches its complete public signature. Dot notation recognizes receivers
behind abbreviations such as Syntax.HexNum. The Anchor body still differs
in let annotations and conditional control flow.

Init.Control.Lawful.MonadLift.Basic matches all 16 public signatures,
ten definition bodies and four name registrations in each view. The
receiver can supply the input family to a nested application before
the element type is known. Eligible propositions now eliminate opaque
proofs via projections, as in Lean's `casesOn`.

Init.Control.Reader replays seven source declarations. Three signatures
match directly and four after universe normalization. ReaderT.orElse,
ReaderT.failure and ReaderM match the reference bodies. Six name
registrations match in each view. The generated match_1 and _proof_1
helpers for instMonadAttachReaderTOfMonad remain missing.

The two Std empty iterator lemma modules replay together. All 16 source
signatures match, one after universe normalization. The non-monadic
module matches the complete public manifest. The monadic file still
lacks 12 generated match equations and splitters. The bodies of
Std.IterM.step_empty and Std.Iter.toIterM_empty match exactly.

Record injectivity and SizeOf generation bring
in Std.Data.DHashMap.RawDef and Lean.Meta.Tactic.Grind.Order.OrderM.
Together with Lean.Elab.MatchAltView, all 79 public signatures matched
stock Lean, three after universe normalization. All three OrderM.Context
size bodies matched exactly. Dependent-field injectivity remains open.

Both raw tree map iterator modules and
Std.Data.Iterators.Lemmas.Consumers.Monadic.Set match stock Lean on
27 signatures, including two after universe normalization. All eleven
generated simple equation proofs match the reference bodies exactly.
Direct folds over non-indexed families now generate below steps,
one-step unfolding and a separate partial runtime function. All 35
signatures across Std.Data.Internal.List.Defs and the AC and linear
arithmetic ToExpr modules matched, including 15 after universe
normalization. Indexed families and general recursive equation
theorems remain open.

LeanOx builds the unmodified Init.Data.Ord.Vector source and stock Lean replays all 22
declarations. All signatures and ten name registrations agree on one
and eight domains. This covers comparison instances, append, map
and flatMap proofs. The parser counts 23 commands, including the
section variable command. Twenty-eight modules compare their entire public interfaces
against stock Lean, including 12 exact conversion bodies in
Init.Data.Float.Model.Unpacked.Operations.OfNat.

The module writer exports unsafe constructor tag implementations without
exposing them to proof checking. Seventeen bodies in the main suite match
stock Lean exactly.

Nonrecursive, nonindexed inductives now share SizeOf generation with
records. Stock Lean imports and uses the generated parameterized
instance on a fixture built with one and eight domains.

Derived enum equality now compares constructor tags and proves the
inverse lookup correct. Dense matches in instance fields generate
universe-polymorphic helpers. Std.Http.Data.Method and Version pass
complete interface checks (150 and 41 declarations respectively).
The inverse, its theorem, the equality instance, the ToString matcher
and the ToString instance match Lean's bodies exactly in both modules.
The two auxiliary equality proofs are kernel checked and compared by
signature.

Lean.Meta.Tactic.Grind.Order.Util passes all 15 signatures. Both
decision instances for Weight and the reflection proof match the
reference bodies exactly. This covers direct Decidable constructor
wrapping in inferInstanceAs. General class wrapping remains open.
Instance priorities now survive local lookup and export. Init.Data.LawfulHashable
and Std.WP.EPostSlot match all 26 public signatures, four after universe
normalization. Init.Data.Zero matches four conversion bodies and eight
recursive signatures including runtime counterparts. The two match_1
wrappers remain open. Deferring quantified dictionaries until their
inputs are known unlocks Init.Data.Format.Instances. Nine public
signatures agree, one after universe normalization. Five bodies match
exactly including String.toFormat. The product matcher remains open.

Imported inherited record literals and updates pass a stock-built diamond
fixture with nine matching signatures, a matching constructor body and
a rejected conflicting assignment. This does not yet parse source
`extends`. Int and UInt order packages now pass all 66 public
signatures and all six instance registrations in both views. Main instance
bodies still differ. SInt replays all 55 private declarations at the standard fuel
budget. Both import lists, all private signatures, five private instance
registrations and the empty public interface agree. BitVec stops at
`no_index`. General tactic defaults remain open.

A focused build of eight 40-constructor enums deriving DecidableEq on
Capitola took 0.35 s median on eight domains, down from 1.00 s at
c8d3c5b. Median peak RSS fell from 510 to 269 MB. Four interleaved
pairs with the cache off include module emission. This measures the
enum workload only.

A separate native suite rebuilt 225 import modules (89 Init, 74 Std,
62 Lean) and checked both import lists, empty constant tables and name
registrations against stock Lean. Run it with
`make check-facades JOBS=6 STOCK_WORKERS=3 STOCK_BATCH=20`.
Together the suites cover 408 distinct files using installed dependencies.
This adds no declaration elaboration coverage.

Of the 2,011 remaining files, 1,930 fail parsing and 80 parse with
declarations. Lean.Elab.ConfigEval.MetaInstances parses with zero
declarations because the parser absorbs a custom command into an open
directive. It fails during namespace resolution.
These counts measure files, not remaining engineering time. The native
front end is frozen at this coverage (see Strategy).

Inline Verso terms now see parameters of
the documented signature. The installed `Init.Data.Iterators.Consumers.Total`
source builds and Lean replays its 12 declarations, including
`Iter.ensureTermination` with dot notation in its documentation.

**Shared verified modules.** [Vermod](https://github.com/querygraph/vermod)
owns the [design](vermod/DESIGN.md), requests, sources and tests.
[The OCaml adapter](VERIFIED-MODULES.md) imports a pinned snapshot.
All three requests generate libraries. Against Vermod `ddaa2a7`,
`make compare-vermod` matched six semantic reports and 20 Quota and
Access observations with Rust. Next add shared Scheduler observations
and check partition boundaries in both hosts.

**Linking checked definitions into OxCaml.** `compile --emit-module`
derives a typed OCaml interface from selected Lean definitions.
`make verified-scheduler` checks the partition proofs, generates the
functions from the same file and links them into a parallel array sum.
The proof covers range membership. Translation and execution are trusted.
`make verified-modules` also links a record and variant policy with optional tickets and a
quota function into an OCaml library. Named proofs cover access decisions
for both roles and both lock states. The OCaml client tests the same
cases with zero and large tickets. An unconditional bound on the returned
Nat permits a checked machine-int interface. The policy library also
accepts and returns finite recursive rule trees. Theorems cover each
constructor and the effect of adding a required editor. Review proof
strength separately. Monomorphic mutual inductives now share a family
of types and codecs. The alternating step example proves the effect of
two steps and runs through depth 100 in OCaml. Type parameters now
work for records, variants and uniform mutual families at concrete
entry types. Shared conversions are created at module initialization.
Public functions can quantify over data types. Per-call tags preserve
the types and identities of opaque OCaml payloads. Nondependent
functions cross in either direction. Generic tests cover curried
callbacks, reentrant calls and closures retained after a major GC.
Dependent callbacks, indexed families, value parameters and
higher-kinded parameters remain open at this boundary.

**Coverage: the main gap.**
- With the pinned toolchain, 873 runtime externs are implemented natively
  or by family and 66 by exported Lean code. Of 90 still open, Lean's own
  front end reaches one (`tools/ir_reach`), `Lean.Dynlib.Symbol.runAsInit`.
  Unix library loading and symbol lookup work. With explicit
  `--plugin-ir LIB SYMBOL MODULE` bindings, the runner can initialize
  plugins from matching Lean IR, including nested and concurrent loads.
  Native-only initializers and arbitrary native externs still need an
  ABI bridge. The default census keeps this conditional call open.
  The two Windows time zone calls reproduce Lean's errors on Unix.
  Windows itself is untested.
- Four `Lean.Compiler.FFI` externs use the pinned toolchain's raw flags.
  Lean code handles root substitution and the static or shared choice.
  A C smoke test linked both ways and ran with static linking on macOS.
  Of the remaining 90 externs, 82 are in `Lean.LLVM`.
- The [shell entry](tools/Run.lean) executes trusted Lean source through
  `Lean.shellMain`. The runtime loads `main` from the resulting environment.
  `LeanOx.shell` uses Lean's option processor for frontend flags,
  output files, dependency queries, configuration and `--run`. Grouped
  short options, `--features`, `--print-prefix`, `--print-libdir`,
  `--load-dynlib` and `--plugin` now work.
  Stock comparisons include explicit and nested plugin initialization,
  error propagation and rejection of missing IR bindings on LeanOx.
  Process limits, server options and full CLI parity remain open.
- Twenty-five synchronous Unix operations in `Std.Internal.UV.System` cover
  process identity and priority, time, resource usage, working directories,
  executable paths, environment, host and account lookups, CPU inventory
  and memory. Environment changes reach `IO.getEnv`, `osEnviron` and
  children that inherit the environment. Both process title operations,
  five hardware calls and `Std.Net.interfaceAddresses` use libuv from
  the Lean toolchain. Without that archive 98 externs remain open.
- Unix `Std.Internal.UV.Loop.configure` supports idle time accounting
  and masking SIGPROF while polling. `Loop.alive` counts active handles
  and outstanding requests through dispatch. No UV externs remain
  unresolved on this Mac with the pinned toolchain. Collection controls
  the lifetime of abandoned handles, so release timing can differ from Lean.
- A shared queue handles forward and reverse DNS and asynchronous
  random bytes. The oracle exercises local IPv4 and IPv6 addresses,
  malformed requests and the UInt64 request size limit. International
  domain names and nonlocal lookups still need comparison.
- Timers support the full UInt64 millisecond range. Repeating timers
  skip unobserved ticks without waking the loop. Scheduling domains own
  indexed heaps. The event domain merges due alarms in deadline order.
  See FASTER.md for one- and eight-domain measurements.
- Only observed, pending promises without native owners need drop
  detection. TCP and UDP share cancellation. Stock Lean probes cover
  overlapping TCP reads, reuse and retained versus dropped promises.
- All 15 UDP socket externs resolve. Local IPv4 and IPv6 probes compare
  delivery, packet boundaries, truncation, cancellation, port reuse and
  socket options. IPv4 multicast membership is exercised on loopback.
  Multicast delivery and cross-platform behavior still need testing.
- The runtime now covers all 47 CaDiCaL externs. The IR oracle checks
  incremental solving, cancellation from another domain and reuse.
  Lean imports a LeanOx-built module that uses `bv_decide +uf` to prove
  congruence over bit vectors. The checker still works without the SAT
  library. That build has 13 reachable open externs.
- The kernel bridge now answers `Kernel.check` (used by `grind` through
  `checkWithKernel`), `Kernel.whnf` and `Kernel.isDefEq`. The IR oracle
  compares dependent binders, local contexts and expression metadata
  with Lean. A second Rust review through slean fe9fbfbba identified
  the metadata gap. The front-end fixture checks and reduces a
  polymorphic call under a local declaration.
- Timer callbacks now check the active alarm key before changing a
  promise or scheduling another tick. A deterministic test covers
  callbacks queued before reset, cancellation and stop.
- Each IR call now wakes its blocking caller on the first worker
  exception, including when it waits on a different promise. The
  slean unsafe negative-literal fixture exposed this hang. LeanOx
  reports an invalid conversion and exits. This is a deliberate
  difference from the upstream reference behavior. Ordinary Lean IO
  errors remain values. The IR oracle checks failure isolation on
  one and eight domains.
- Suspended IR jobs resume directly on their original worker. The
  pool wakes that worker alone and tracks queued and running jobs
  together. The task test checks domain identity and the kernel
  budget through sixteen barriers. The IR oracle evaluates a batch of
  21 task trees of depth eight with eight callers.
- An atomic task cell publishes the result and takes its callbacks
  in one operation. An exclusive lock needs only one pending retry
  until a waiter retests it. With eight callers and seven pool workers,
  median execution fell from 1.308 to .572 s for repeated contention
  and from 1.377 to 1.177 s for mixed tasks. The paired nested tree
  timings were even. See [FASTER.md](FASTER.md) for allocation,
  memory and the slower designs we dropped.
- The IR resolver schedules simultaneous jump assignments once. Swaps
  handle cycles without per-jump arrays. Median eight-domain execution
  of HashMap.Basic fell from 4.464 to 4.294 s. The eight-domain map
  benchmark was even. See FASTER.md for memory and whole-process times.
- The IR linker reads the public module once and shares one index
  for ownership and lazy decoding across machines. Eight-domain
  linking fell from .543 to .411 s median, one-domain linking from
  1.267 to .982 s. HashMap.Basic including startup went from 5.775
  to 5.530 s in six alternating pairs. Full uncached Lean checks
  remained near parity. See [FASTER.md](FASTER.md).
- The frozen declaration index now holds direct nullable references
  to the entries. Six alternating pairs reduced eight-domain median
  link time from .411 to .306 s. Init.System.Promise improved from
  1.81 to 1.71 s overall. HashMap.Basic remained even.
- Done: module initializers (also on demand, `runModInitCore`), `.olean`
  reading in place, `importModules` (same 212,552 constants as Lean),
  dropped promises, the kernel bridge for axioms, definitions, theorems,
  opaque constants, `init_quot`, and inductive types (mutual and nested) with their
  recursors and `casesOn` (equal to Lean's, binder names included, in
  the oracle test), and `evalConst`. `runFrontend` elaborates a file with
  inductive types (nested too), structures, classes and instances,
  `deriving`, pattern matching, well-founded and mutual recursion,
  macros and notation, `cases`, `induction`, `simp`, `decide`, `omega`
  and `#eval`, output equal to Lean's (8 s for the 100-line test fixture,
  against under 1 s in Lean, of which 1.1 s is linking and initializing
  and 0.7 s one full collection that finds the promises Lean's
  elaborator drops). It writes
  `.olean` files that Lean imports and uses (`#eval`, theorems, axioms
  as with Lean's own file).
- Fixed-width words now use native 64-bit arithmetic across all ten
  types. Word-to-float conversions agree with Lean at the precision
  boundaries. Direct primitive calls take operands from the frame and
  share their implementations with calls through closures. Together
  these changes cut median time to elaborate `Std.Data.HashMap.Basic`
  from 7.88 to 6.85 s including startup, with imports already built.
  See `FASTER.md` for the one- and eight-domain measurements.
- Interpreted functions and joins now use contiguous parameter slots.
  A resolved call fills a fresh frame directly. On the current runtime
  this reduced minor allocations by 11.1 million words for 100,000
  map updates. The eight-domain HashMap.Basic median fell from 4.971
  to 4.919 s excluding startup. The main benefit is a simpler layout
  shared by ordinary and tail calls. Tests check swaps and arity errors.
- [Ir_code](lib/ir_code.ml) resolves instructions and frame slots.
  The evaluator passes the frame directly through an OxCaml loop and
  reads fields into their final constructor slots. HashMap.Basic fell
  from 4.915 to 4.568 s median with eight domains, or 5.980 to 5.630 s
  including startup. The 255-field case uses a separate raw suffix
  because OxCaml's mixed-block prefix holds at most 254 fields. The
  interpreter and `ir_aot --values` both ran the boundary case. See
  [FASTER.md](FASTER.md) for the one- and eight-domain comparison.
- Small `Int` values now use Lean's unsigned 32-bit scalar pattern.
  Larger signed integers keep their heap representation, including
  across compacted regions. The oracle exchanges integer arrays between
  Lean and LeanOx in both directions.
- Earlier profile of the IR evaluator on front-end work: importing `Lean` takes
  4.9 s of evaluation (96 million steps, one domain), against about 1 s
  in Lean. The evaluator is the speed target once coverage is there.
  Elaboration runs on about 1.4 cores; the critical path is interpretation
  (21.5 million calls for the fixture). Frames by lexical depth made it
  12% faster with 40% less memory. Earlier experiments avoiding frame
  allocation altogether (1%) and passing runtime-call arguments
  unstripped (0%) were dropped. The rest is spread over dispatching each step (~27%),
  the collector (~20%) and C calls in the runtime (~15%), with scalars
  as Zarith integers. Closing a 7x gap to compiled Lean takes a
  structural change, not tuning. Bound: interpretation (dispatch, frames,
  argument lists and the C calls they make) is at most 46% of the time,
  so compiling the IR ahead of time over today's values gains at most
  1.8x. Closing the gap needs both: values as plain OxCaml data (objects
  as blocks, scalars unboxed, no Zarith for fixed-width integers) and the
  IR compiled ahead of time to OxCaml, as Lean compiles it to C.
- **The runtime redesign (started).** Measured with a prototype
  (`tools/ir_aot`, `tools/aot/`): a front-end-like workload (names built,
  hashed and compared, a hash map, a name map; 112 Lean functions, 63
  runtime functions) compiled to OxCaml over plain values runs in 0.30 s
  against 4.6 s interpreted and 0.15 s in native Lean: 15x faster than
  the interpreter, within 2x of Lean. Values: an immediate for a scalar,
  an empty constructor or a small Nat (a Nat is a Z.t); a constructor is
  a block tagged with Lean's constructor index, object fields first and
  the scalar area after them as unboxed words (an OxCaml mixed block,
  allocated inline through a variant per shape); UInt64 and USize are
  `int64_u`. Open design points before it replaces the interpreter:
  functional arrays without reference counts (the prototype updates in
  place), object identity for `ptrAddrUnsafe`, values read in place from
  `.olean` regions, telling arrays, closures and thunks apart for
  `CompactedRegion.save`, the interpreter over the same values (for code
  the front end defines), and the compile time of all of Lean's IR.

## Next milestone toward Beta

**Speed, now that coverage holds (2026-12-17).** All of Mathlib v4.36.0
matches stock Lean on Lean's front end on LeanOx, and v4.37.0 matches
apart from two proofs that depend on reference counts. Speed work leads
(FASTER.md, 2026-12-18 and 19): compiled code covers the 4,000 hottest
functions, keeps machine words unboxed and reads arrays and divides
immediates directly; strings built by appending grow in place; the
newest array version is read without a lock and older versions get
their own copies; UInt64/USize cross compiled calls unboxed; scalar
fields, compacted reads and identity tables no longer go through C or
box their words; constant lookups are cached lock-free as in Lean
4.37; constructors are allocated by generated OxCaml variants; and a
constructor's block tag is its index plus one, so one header test tells
it from a host value. Init.Data.Array.Lemmas at 8 domains went from
43.5 s to about 10 s (stock Lean: 2.2 s); DTreeMap Balancing takes
about 15 s (stock 3.5 s), HashMap.Basic 2.0 s (stock 0.25 s). Over
eleven modules at 8 threads the runner takes 2.9–4.8 times stock's
time (7.2 on the smallest), 5–9 times the instructions and 4–6 times
the memory (2026-12-20, 519ece5; FASTER.md). The AOT selection is saturated (1-3% of
time left interpreted). Per thread LeanOx executes about 7.6 times
stock's instructions (6.1 times its cycles), spread over every compiled
function rather than in one place. On 2026-12-20 field, tag and scalar
reads went to one header read each, and wide words, small-word
conversions and ptrAddrUnsafe stopped boxing, and field and array
access lost OxCaml's float-array test: since 86bc582, cycles -11.4% on
Array.Lemmas, -9.4% on Balancing and -5.6% on HashMap.Basic on one
domain (tools/ab-front.sh, which
resolves 0.2% where 8-domain runs vary 7%). Next: the remaining
per-operation costs in generated code, the collector (about 20% of busy
time, tracking promoted volume), and startup (an empty module takes 0.7 s at 8
domains against stock's 0.2 s; one process compiling many modules would
pay it once).

**Start-up and one-process builds (2026-12-20).** Start-up is 45% of
compile time for typical Lean modules (0.7-0.9 s each at 8 domains).
`aot_run --compile-many` links once and compiles modules in turn: 20
modules 37.5 -> 23.3 s, matching stock. tools/build_many.py drives a
few such runners over a module DAG: 27 Std.Data.Iterators modules
8.6 -> 3.7-5.0 s, 20 HashMap modules -15%, Std without lemma files
(402 modules) 267.5 -> 197.5 s, and the whole Lean package (1,301
modules) 984.8 -> 690.1 s on the Mac (4 x 2), all matching stock. A
runner frees each module's imports and kernel caches (b46dcf4,
8d8dac8); its live heap stays near 400-500 MB, and the driver restarts
runners every 32 modules (about 4% faster than never). Against stock
Lean over the same DAG (build_many --stock), Std's 402 modules take
178 s to stock's 37 s (4.8x) and the Lean package's 1,301 take 655 s
to stock's 168 s (3.9x), on the Mac at 4 x 2; at 8 x 1, the best
split for both, 471 s to 137 s (3.4x). Frozen images, on by default
(FROZEN-IMAGES.md), take the Lean package to 448 s at 8 x 1 (3.3x
stock; 3.1-3.4x in interleaved runs on a loaded Mac, 2026-12-20).
Scaling inside a module matches stock's (1.3-1.7x from 1 to 8 threads
for both), so the remaining gap is per thread. The leak is fixed; parallel
modules sharing one frozen program are bounded near 2% of time (FASTER,
2026-12-20) and not pursued for speed. Morrobay is skipped (user,
2026-12-20); estimates in FASTER put LeanOx at 3.3-3.7x stock on
the Mac, and slean 1.7.0 reports 1.7-2.4x faster than stock, so LeanOx
is about 6-8x behind slean. The kernel is now the product (above).

**Native ports of whole subsystems (approved 2026-12-19).** Profiles
over eleven modules (FASTER.md, 2026-12-20) put no compiled function
above about 2% of time, but whole subsystems far above it: the Meta
core (isDefEq, whnf, inferType: 25-45% of lemma files), simp with its
DiscrTree (up to 36%) and LCNF (two thirds of definition-heavy files).
Inside the Meta core about half the time is generated code and 40% the
value runtime. The plan is slean's hybrid: generated code for all of
Lean, and a 1:1 hand port in OxCaml of the hot subsystems, behind the
same interface:

- One OxCaml module per Lean file (`lib/meta/`), functions in Lean's
  order under Lean's names, over Lean values, so ported and generated
  code call each other freely and share Meta's state.
- Field offsets come from Lean's own constructor layouts
  (`ctorLayoutExt` in the `.olean` files) at generation time, never
  written by hand.
- The generator calls a ported function directly in place of its
  generated body; a port reaches unported Lean by name.
- A differential mode runs the generated and the ported function on the
  same arguments and state and reports any difference in result,
  Meta/Core state or heartbeats. Mathlib against stock decides.
- Order: inferType, whnf, isDefEq (with LevelDefEq and the Basic
  helpers they use), then simp and DiscrTree, then LCNF. Each port is
  kept only for a measured win (tools/ab-front.sh).

**Coverage (history).** Coverage came first; speed work waited for it.
Mathlib v4.36.0 has 8,713 reachable Mathlib sources plus 404 dependency
modules. All 52,497 import edges matched at one and eight workers. A fresh
Mathlib.Init build with package options matched 3,798 declarations and
18,417 IR declarations across 93 modules. Stock Lean imported the
rebuilt widget registry and checked a client using a tactic analysis
option, `lemma` and `Type*`. The staged comparison through Mathlib.Data.Int.Basic
matched all 185 modules (96 Mathlib and 89 dependencies), including
9,510 logical and 37,950 IR declarations. This required handling unsafe
recursion below a type parameter in Batteries.Data.MLList.Basic. A stock
client imported both Nat and Int roots and proved integer commutativity.
The MathlibInt example also matched both proof terms on the interpreter
and checked compiler, including an axiom-free proof about casting a sum.
Uncached eight-domain checks accepted 145,445 and 148,029 declarations
respectively.

All 964 distinct modules in the closures of Mathlib.Data.Real.Basic,
Mathlib.Basic.Complex.Basic and the 404 external dependencies matched
69,868 logical and 118,851 IR declarations. Stock Lean imported all six
maximal roots on both sides. Eight domains accepted 244,248 declarations
uncached. The MathlibComplex client exercised complex multiplication
and real polynomial normalization with ring. Both proofs matched and
the uncached checker accepted its 239,037 declarations including imports.

The expanded closure adds category theory, primes, topology, finite
types, determinants, polynomials and complex analysis. All 2,107 modules
(1,703 Mathlib and 404 dependencies) matched on 187,255 logical and
172,827 IR declarations. The final run verified the 2,100 previously
compared pairs before building seven more. Uncached kernel checking
through nine maximal roots accepted 362,121 declarations on eight
domains with four axioms. This uses the Lean frontend running on
LeanOx and is separate from native source elaboration.

The expansion hit an intermittent CamlinternalLazy.Undefined in
Mathlib.Data.Fin.Tuple.NatAntidiagonal. A four-domain test reproduced
the exception when several tasks forced one thunk. The synchronized
runtime passed that test and three isolated comparisons of the module,
each matching 65 logical and 27 IR declarations. The old runner also
succeeded on a retry, so the specific failing call remains unconfirmed.

The Mathlib driver now accepts an explicit prior
comparison with `EXTEND` and a separate `MATHLIB_OUT`. Full Mathlib remains open.

Lake startup now reads public attributes directly. Linking LakeMain
allocates 54.83 million words on one domain, down from 71.09 million.
The 2,578 modules have identical import, export and initializer lists
at one and eight domains. Use `tools/bench_lake.py --incremental` to
track no-op builds, setup and one-edit rebuilds against stock Lake.
The package compiler in this measurement is still stock Lean. A probe
with exact prior knowledge of the 42,161 referenced function names
spent 63 ms decoding on eight domains and 347 ms initializing, versus
394 ms for ordinary initialization. Frames account for 16.13 million
words during LakeMain initialization. With immutable closure captures
and single initialization of young frame slots, eight-domain closure
execution fell from 269 to 241 ms. Total Lake startup remains noisy.
Of the 3.25 million direct primitives, ByteArray.size and get account
for 612,937 calls. ByteArray.push occurs only 115 times. Persistent
prefixes reduced the eight-domain 24k byte construction median from
195 to 4 ms with unchanged outputs. The search loop inside Lean.Data.Trie.upsert
accounted for all 306,353 ByteArray.get calls and 45% of the direct
primitive calls. The loop was already in the 246-function AOT selection.
On eight domains it alone saved 17 ms median for LakeMain startup.
The full selection saved 60 ms in a separate comparison.

Keep the many-domain checker fast while expanding Lean's own front end.
Compare runtime results on one and eight domains with Lean 4.36.0.
The isolated d6c6830 build matched all 2,419 modules in the Lean
closure and all 212,738 declarations, including proofs. Library jobs
took 8,353 seconds including pauses for other measurements. The rebuilt
compiler matched all ten examples (288 declarations). The 19 stock clients
and all 43 uncached root checks passed on eight domains.

The frozen d6c6830 runner rebuilt all 2,419 modules in 8,278 s
in `_build/bootstrap-lean-stage2` using compiler IR from the first
stage. All 212,738 declarations including proofs matched stock Lean.
The 392,837 decoded IR declarations agree between both generations
and the stock build. All 288 example declarations matched. All 19
stock clients passed, as did all 43 uncached root checks on eight domains.

`make bootstrap-shell JOBS=8 STAGE1=_build/bootstrap-lean-stage2`
rebuilt Run.lean on the second stage. The new shell then compiled
itself. Both generations matched all 74 logical and 161 IR declarations.
The second shell compiled LeanRoot.lean directly. Both declarations
matched, stock clients agreed and all three uncached checks passed.
The initial Front module is gone. The OxCaml runner now calls the
selected compiler's exported shell functions directly. The second-stage
compiler produced both shells and the LeanRoot client with executable
lookup disabled for the three LeanOx launches. Generated shells live
outside the compiler tree. Use `make ir-shell IR_LIB=_build/bootstrap-lean-stage2/ours`
to keep a shell. The pinned toolchain still provides paths, the initial
library seed, reference compilations and comparison clients.
The parallel OxCaml scanner now plans both source builds and compiler
verification. All 2,591 source headers matched Lean's dependency JSON
at one and eight workers. Median graph discovery fell from 796 ms with
stock Lean to 175 ms on one worker and 154 ms on eight.
The full library rebuild above predates the direct entry. Rebuilding
Init.Prelude with the second-stage compiler and empty source imports
matched all 2,352 logical and 1,232 IR declarations. A stock client
agreed and the uncached kernel check passed. Compilation in this
concurrent smoke run took 51 s versus 1.3 s for stock Lean.

The native OxCaml source frontend remains a separate coverage target.
The comparison through Lake and LakeMain adds 165 sources for a total
of 2,584. All 224,183 declarations and the ten examples (288 declarations)
matched. Stock clients and all 45 uncached root checks passed on four
domains. That run started before import isolation.
`make bootstrap-toolchain JOBS=8 EXTEND=_build/bootstrap-lake` adds
seven modules and checks the entire installed inventory (2,591 names).
The combined run from the compared Lake tree with the frozen 6f01d2a
driver matched all 224,237 declarations. Its ten examples matched all
288 declarations. All 21 stock clients including replay by LeanChecker
passed. The 50 distinct roots passed uncached on four domains. The
manifest names exactly match the installed Lean 4.36.0 inventory.
This staged run reused 2,584 modules compiled before import isolation.
The isolated extension in `_build/bootstrap-toolchain-isolated-3d7121d`
verified and reused the 2,419-module library. It matched the other
172 modules with the new queue on two workers. The full comparison
matched all 224,237 declarations, and all 288 example declarations
matched. All 21 stock clients and 50 distinct uncached root checks
passed. Its manifest matches the full installed inventory. This is an
extension of the isolated first stage. The second stage is separate.

The isolated toolchain matched all 420,936 decoded IR declarations
in 2,591 modules. The 2,588 companions supply 420,772 declarations.
LeanChecker, LeanExport and Leanc contribute 90, 16 and 58 embedded
entries respectively. Explicit roots and imports can use either format.
The interpreter and checked AOT runner passed the new
`@test/ir-embedded` cases on both the installed and rebuilt libraries.
They exported Nat.add, replayed it, rejected a corrupted definition,
replayed Init.Prelude both ways and printed Leanc flags. The malformed
primitive diagnostic still differs from stock Lean.

The static scan now measures the same root closure as execution.
Leanc reaches no open externs. LeanExport reaches Dynlib.Symbol.runAsInit.
LeanChecker also reaches runInitAttrs, implemented outside its imports.
Larger replays exposed a shared mapping lifetime bug. Each importer
now holds a reference through free. Distinct mapped files with the same
key also retain independent identities across saves. The interpreter
matched all ten verbose Std.Data.HashMap replay lines and exit status.
Before these fixes, fresh Lean.Data.Trie replay matched stock output
but took 74.24 s and 1.85 GB against 29.09 s and 378 MB in one run.
A fresh replay profile led to an unboxed pair key for the substitution
checker. On the 2,420-declaration array export, median kernel time
fell 7% on one worker and 11% on eight. End-to-end fresh replay of
Init.Data.List.Basic retired 0.8% fewer instructions. Next measure
the unsigned word conversion cost seen in the same profile.
Keep IR disabled during proof checking.

Updated slean to d549cbb5d and rebuilt slean-kcheck. Gruszka remained
at cba7bc4. slean d4d25c87c wakes the Lake monitor when jobs finish.
Measure the idle share of no-op builds before considering a change.
LeanOx runs upstream Lake IR and must preserve the semantics of IO.sleep.

Updated and rebuilt slean-kcheck at 488e74392 and Gruszka at
757d777. The assignment probe follows slean 41b831fb4, where a
specialization hashing a metavariable ID by its name broke Mathlib.
The binder check follows Gruszka ad6a342 and exercises the export
reader, term header and kernel on both sides of the 16, 25, 32,
62 and 64-bit boundaries. Exit status and diagnostic must agree.
The shell comparison now checks cumulative frontend profiling
through --profile on a theorem with an overloaded numeral.

Rebuilt slean-kcheck at c6dc5e614. Gruszka stayed at bdaa3bd.
The slean changes in 6869cda34 and 7cdf989b0 remove the fallback
to compiled IR for their standard library. The tool drivers now run
import initializers from Rust (312e830fc). LeanOx walks the actual
imports. Both the linker and plugin tests stop at the first failed
initializer. Inspired by a903538bf, the IR suite evaluates wide
bitvector expressions and Boolean formulas with Std on one and
eight domains. Both outputs match stock Lean. The two frontends
agreed on all twenty slean kernel fixtures at c6dc5e614.

On fast_kernel_own_terms, adding both theorems to the kernel
took about 20 ms during a 28.5 s run. The empty control took 2 s.
The IR runtime now gathers arguments while allocating fresh frames.
On eight domains the median for two 250-element lists fell from
5.570 to 5.304 s and HashMap.Basic from 3.977 to 3.781 s.
The full two 1,500-element statements matched stock Lean.

Lean.profileit now measures nested actions and displays cumulative
times. The two 1,500-element theorems took 26.794 s on eight domains.
Typeclass inference accounted for 13 s of worker time and elaboration
12 s. Parsing took 280 ms and serialization 201 ms. Worker times can
overlap. Both theorem bodies matched stock Lean.

All 24,004 requests in that run were OfNat. Stock Lean reports
one cache hit. LeanOx reproduced all 24,004 cache trace lines in
order on eight domains. A printed metavariable can stand for different
assignments, so keep Lean's dependency-aware cache intact.
The interpreter now remembers the first saturated named closure
target at each site. On eight domains the median for a repeated closure
fell from .143 to .133 s and for three rotating targets from .105
to .100 s. See FASTER.md for the alternating-target experiments.

Sampling put instruction and expression dispatch first. A separate
diagnostic counted 358.8 million bindings in 594.6 million steps
during typeclass inference. Inlining expression dispatch at bindings
reduced median instructions by 4.3% for the 250-element pair on
eight domains. Frontend timing differences were within normal noise.

Of 175.89 million bindings in the list benchmark, the next branch
read 28.69 million and an immediate return read 8.73 million.
Forwarding those results cost more than storing them. Optional
frame indices also gave no consistent win. Keep the current layout.
The allocator now shares the exhaustive operand test with jumps.

The two 250-element lists and Std.Data.HashMap.Basic shared 246 of
their top 500 functions by interpreted steps. `make ir-frontend`
compiles just these functions to OxCaml. Sharing primitive resolution
with the interpreter cut median execution time by 25% and 15%
respectively on eight domains in the original prototype.
On the held-out Lean.Elab.Tactic.Decide, execution fell 17% and
all 29 declarations matched.

The opt-in runner now checks selected bodies and callee interfaces
before initialization. Both engines share step accounting. The checked
runner retired 17% fewer instructions on Lean.Elab.Tactic.Induction
and matched all 235 declarations. Source builds accept `AOT=1`.
The 20-module Std collections test matched 3,183 declarations and
4,142 IR declarations. With two processes the checked frontend took
125 s vs 149 s interpreted, with sampled peak group RSS 3.80 vs
4.04 GiB in one pair. Consecutive runner builds reused all compiled
units in 0.84 s after the 63 s first build. Keep the interpreter
as the default while the cold cost dominates short builds.

The top ten uncompiled functions shared by Balancing and Operations
covered 7.2% and 5.8% of steps but at most 0.12% on three other inputs.
Kept the 246-function selection. Direct primitives for text, bytes,
object tags and expression metadata reduced compiled allocations by
8.7% on Balancing and 8.8% on the list pair. See FASTER.md.

On Balancing, 91.2% of expression comparisons finished without
descending into children. Creating a visited table only on descent
cut allocated words by 1.5% on the compiled frontend. Compare
structural and alpha equality, both orders, shared terms, binders
and metadata against Lean in Probe.Equality. Forced hash collisions
and a 50,000-application spine are covered by ir_expr_test.

On Balancing, replacement had 16.55 million distinct node/depth
visits across 513,892 calls. Rebuilding directly from child values
and starting with smaller growing tables saved 135–158 million words.
Both assignment passes now share the application walk. See FASTER.md.

Rebuilt slean-kcheck at 8e9981c08. Gruszka stayed at 757d777.
Adapted slean 6caca434d's postponed code generation comparison.
`--root` selects a program by its IR import closure, separating
LakeMain and LeanIR even when both define `main`. Init startup on
eight domains fell from 0.36 to 0.04 s median. See FASTER.md for
the one-domain comparison and kernel regression checks.

`@test/lake-codegen` runs LakeMain, LeanOx.shell and LeanIR on
LeanOx after stock Lean seeds Run.lean. Both sample modules matched
stock logical declarations, decoded IR, setup JSON and C. A stock
client returned 84. Reuse, stale refusal and selective regeneration
passed on installed IR and on the isolated rebuilt toolchain with
the compiled runner. The shell now accepts frontend options after
file operands. Both shell generations matched again on stage two.

Checked selections now follow executable roots. LeanIR no longer needs
an extra Lean root for the compiled runner. Eight-domain startup fell
from 470 to 301 ms median and peak RSS from 697 to 333 MB. Both
installed and rebuilt postponed code generation passed again.

The Balancing sample showed limited cost in the replacement cache.
Across four frontend probes 67–72% of primitive operands are immediate.
Inlining only that check lowered eight-domain median list proof times
from 5.072 to 4.985 s interpreted and 3.921 to 3.814 s compiled.
See FASTER.md for the map repeat and allocation measurements.

A mapped constructor now supplies its scalar span and field count in
one checked layout. The interpreter and both emitters reject offset
overflow before execution. Compiled Balancing matched all 356 stock
declarations with about 4% fewer allocated words in both comparisons.
Peak RSS and elapsed time varied.

Updated slean-kcheck to a7f889c39 and gruszka to c2d1ea5. Following
slean's session memory work, measured eight-domain Lean worker buffers.
Two resets out of 218 followed sessions above twice the usual size.
Returning oversized value buffers at reset did not reduce peak RSS
on either Init or Lean. Kept the existing reset path. See FASTER.md.

Unix signals now share one process handler per number. Concurrent waits,
cancellation, buffered arrivals, collection and restoration of the host
disposition have dedicated tests. A custom host handler stays in
place and the first wait returns EBUSY.

Stock comparisons cover the lifetime of repeating timers,
TCP listeners, UDP reads, signal subscriptions and asynchronous requests.
The event loop switches to poll when a descriptor exceeds the select
range. A 4,096-call TCP run completed on eight domains. The new
[alarm queues](lib/ir_alarms.ml) keep concurrent timer resets local to
their original heap. See FASTER.md for contention and allocation data.

Rebuilt slean-kcheck at 7f4617ebb. Gruszka remained at c2d1ea5.
Next review slean's deferred frontend initialization and setup-file and
one-edit Lake timings (8f1a46ae7 and ebe63613a) against the LeanOx driver.

Rebuilt slean-kcheck at 998d71204. Gruszka stayed at bdaa3bd.
Adapted the cache and URL map checks from 99e3a73ee and 17f998c3d.
Stock Lake and LeanOx can each restore an earlier dependency version
from the other's cache. The kernel change at 998d71204 bases retry
reservations on observed memory. LeanOx schedules by declaration
weight. Measure peak memory across workers before adding a budget.

Adapted the escaped name and unknown facet cases from slean
9a1ffe6ab (reviewed through 87a233a53). Both the interpreter and
checked frontend matched stock Lake on 12 commands and 24 artifacts
on both the installed library and the isolated LeanOx rebuild.

Rebuilt slean-kcheck at 98fae50df. Gruszka stayed at bdaa3bd.
The slean Lake tests in cb17e01cf and 98fae50df compare against
the stock 4.36 CLI. LakeMain on LeanOx matched all nine commands
and 22 artifacts on the installed and isolated rebuilt trees. The
multiple-provider cases from 41d7b242c exercise the difference
between public imports and import all. Both sides invoke stock
Lean for package compilation. Stock Lake and LakeMain running
on LeanOx each reused a lakefile.olean produced by the other,
then invalidated it after a package rename. With the
new index eight-domain Lake startup takes .901 s median. The same
setup-file command takes 1.009 s with TOML, 4.168 s with a cached
Lean configuration and 4.761 s with a fresh one. Direct primitive
calls now keep mapped constructors in place. Across three more pairs
cached setup fell from 4.102 to 3.944 s and fresh setup from 4.764
to 4.565 s. `make bench-lake-import JOBS=8` measures 1,233 modules
and 124,130 constants. Finalization takes .802 s without extension
initialization and 2.394 s with it. Of 214 profiled callbacks, the
simplifier, parser and instance extensions account for 1.16 s.
The traversal controls took about 11, 104 and 7 ms respectively.
Isolated global insertions on the same imports put most of the
cost in discrimination trees (428 ms for simp and 253 ms for
instances in a diagnostic run). Profiling both trees exposed repeated
host checks. Classifying blocks from their headers cut median
finalization from 2.369 to 2.228 s in four alternating pairs.
Eight-domain HashMap.Basic compilation went from 4.293 to 4.148 s.
Frames account for 23.4% of allocation with extensions. The largest
increase over core imports came from Array.insertIdx.loop. A single
reversible swap now takes one lock and saves two indices. The
median for eight simultaneous insertion workloads fell from
206 to 170 ms. Import allocation fell from 564.55 to 520.25
million words, with the same initializer order and step count.

Frozen runtime arrays now preserve the original extent when a
shorter version first materializes the shared buffer. A failed
reader releases the lock and leaves the original reader available.

Rebuilt slean-kcheck at 8d06f4ea0. Gruszka stayed at bdaa3bd.
The 891f5ee26 change generates Rust initializers for 52 Init modules
with computed constants. LeanOx already executes these from compiler
IR. The new `ir_reach` follows the runtime's actual init attributes.
Init startup reaches 56 names. Including all its nullary definitions
and captured functions reaches 22,862. Lean startup plus runFrontend
reaches 185,716 names, or 257,858 with all constants. Both frontend
scans find the same one unresolved extern. Startup evaluated 31,966
distinct lazy constants. HashMap.Basic reached 43,537 including
startup, and Induction reached 47,161. After startup, constant work
was .110% and .016% of interpreter steps respectively. Keep lazy
evaluation and prioritize frequently executed functions for AOT. The scan
took 2.805 s median on eight domains versus 7.595 with name matching
and eager decoding (FASTER.md).
Previously reviewed slean through 3f8e6b57c.
The five new slean commits cover Lake and syntax bootstrapping.
The setup-file change in a8ad876e6 preserves a header read from stdin
across delegation. Our shell passes stdin straight to Lean. The prior review
covered slean's recursion and heartbeat errors and Gruszka's cache
sizing (see FASTER.md). Following slean-build's dag.rs,
new bootstrap jobs prioritize the longest remaining chain of imports.
Replaying the 2,419 measured module pairs projects 10.5% less time at
eight workers. A live 12-module comparison saved 5.5% by paired
median. The full-build improvement still needs measurement (FASTER.md).

A separate scheduling question comes from slean 3e5a66683.
Each of our concurrent source jobs can start a full set of domains.
Across four simultaneous compilers, a two-domain cap saved 28% of
instructions and 10% of summed peak RSS but raised median batch time
from 10.47 to 11.79 s under load. Keep the current default. Saving the
link index halved empty startup time but left HashMap compilation flat
(FASTER.md). A shared compiler would also need to amortize initialization.

Reviewed 16 slean commits through e2c976ddb. Gruszka stayed at
3e395ad. Following slean's bceaecf6c bootstrap, a full LeanOx IR
source build can no longer satisfy a missing import from the host.
The empty-tree test rejects Init. The second-stage pilot again matched
all 2,372 declarations with isolated imports. The compiler shim and
initial IR still require the pinned toolchain. The initializer change
in 1ff7a64a6 targets generated initializer chains. Our interpreter
already visits each module once in dependency order. The simp probe
in d4e4785dd highlights the need to preserve fresh names on speculative
failure, even when the resulting theorem still checks.
The regular frontend suite compares proof terms for all fourteen fixtures.
The bootstrap now checks the planned dependencies against the emitted
headers. Planning the full Lean tree took .882 s median, down from
94.380 s on the development Mac during a source build.
Instruction dispatch still leads the Induction profile. Direct case
tables failed to improve frontend time consistently (see FASTER.md).
The binding profile found 78.8 million direct transitions from one
binding to another on Std.Data.HashMap.Basic. A separate binding
loop increased paired time by 2.5% on eight domains. Keep the shared
dispatcher. Direct recursive tail calls allocated 58.4 million words
on this module. Reusing frames slowed eight-domain map updates, so
keep fresh frames. Resolved saturated closures now transfer captured
values and caller operands straight into the callee frame. The closure
loop allocated 29% fewer words on one domain. On eight, the paired
time ratio was .768 over 57 pairs. Direct calls and full HashMap
compilation showed no clear time change (FASTER.md). Simple returns,
forwarding and immediately returned bindings account for only 1.8% of ordinary direct frame allocation.
Peak live slots suggest up to 79.8 million words of packing potential.
Recycling slots after explicit drops saved under 1% of total allocation.
Keep lexical slots. Any further packing needs a lifetime analysis for
implicit last uses across jumps. Investigate the intermittent frontend
stall seen in the first combined build if it recurs.

1. The kernel bridge supports definitions, theorems, axioms, inductive types
   (nested too), casesOn, evalConst, quotients and read-only kernel queries.
   The bridge now checks unsafe and partial definitions, including
   mutual blocks, against Lean's two-phase visibility rules. The
   declaration probe exercises error order, exception payloads, large
   names and isolation between environments. Decoded constants and
   names now belong to each domain. Eight independent chains of
   declarations took .273 s median against .455 s with shared locks.
   See FASTER.md for the memory cost and the frontend control.
   Unsafe inductives now retain field, result and recursor checks.
   Nested mutual declarations follow Lean's family-by-family restoration
   order. The collision in `Lean.Meta.Tactic.Grind.Arith.Cutsat.Types`
   and the smaller `Count.Step` example both match the reference order.
   Errors inside applications, projections, lets and binders carry
   Lean's local context. The bridge respects pending cancellation
   after structural checks. The focused probe matched all 112 output
   lines on one and eight domains. The review through slean 77ec0492d
   added task-local declaration budgets. The bridge now reports the
   deterministic timeout on the large Fibonacci fixture and keeps the
   original type error on the small one. The extended heartbeat case
   also matches on an inductive timeout. The large projection fixture
   prompted a separate export test. Packing could turn field 2^32 into
   field zero. Both loaders now reject indices or loose ranges that
   would overflow their representation. The meter
   uses LeanOx steps and fresh scratch terms, so
   exact cutoffs can differ. Allocation heartbeats now count IR
   allocations (Ir_heartbeat, 2026-12-18). Standalone query limits, cancellation during inference and more precise errors
   in inductive declarations remain open. Both checked entry points
   now honor maxRecDepth. The slean depth case and the 15/16 nested
   application boundary agree. Unfolding a chain of type aliases uses
   one level. The initial implementation consumed depth on each step,
   masking the timeouts in both large Fibonacci checks. Both now agree.
   Optimized reductions may use different depths.
   Rejected constructor signatures now carry the private
   family names and local context. The exception_env case agrees for
   both a plain and a nested declaration. The diagnostics fixture
   still diverges on kernel unfolding reports.
   Kernel numeral limits now use Lean's byte accounting and preflight
   checks for powers and shifts. All twenty selected slean 313a2b657
   fixtures matched, including nine expected failures and nat_size
   under `LEAN_NAT_MAX_SIZE=16`. The separate LeanOx allocation
   budget remains in force.
   Anonymous runtime constants now round-trip separately from names
   with an empty or NUL-containing string component. The signed GMP
   region tests exchange integers through 2,097,153 bits with Lean
   in both directions, including three wrapped size fields. An
   invalid limb count extending past the region is rejected.
   Whole-module checks, named checks and exports now reject a
   negative integer in a Nat field through one compacted decoder.
   LeanOx still rejects replacement of an existing constant via
   `addDeclWithoutChecking`, which the pinned kernel permits.
2. ~~Lean's `importModules` on the runtime.~~ Done.
3. Lean's `runFrontend` elaborating a file that imports `Init`, output
   equal to Lean's (done); `Init.Prelude` itself (done: 28 s against
   Lean's 1.2 s, its `.olean` used by Lean as Lean's own, in the
   front-end test); the chain `Init.Coe`, `Notation`, `Tactics`,
   `SizeOf`, `Core` on LeanOx's own outputs, messages equal to Lean's
   (20–35x Lean's time: 2.8/61/44/4.1/28 s against 0.1/1.9/1.4/0.1/1.2 s);
   then all of `Init`, in parallel, producing `.olean` files Lean
   accepts. `test/init_build.py` builds modules on LeanOx in dependency
   order on many processes against `lean -o`: the 45 modules up to
   `Init.Data.{List,Nat,Array}.Basic` are all equal to Lean's, 309 s on 6
   processes. Speed now gates coverage: all of `Init` at this rate is
   about an hour on every core. **All of `Init` (668 modules) builds on
   LeanOx with messages equal to Lean's, 3299 s on 8 processes** (after
   one kernel-bridge fix: names the kernel introduces).
   `make std-collections JOBS=4` rebuilt the 20 `Std` modules through
   `Std.Data.HashSet.Basic` and `Std.Data.TreeSet.Basic` on the pinned
   installed `Init`. All messages matched. Stock Lean imported each
   build and printed the same results for a set client. LeanOx checked
   the two generated roots with zero errors.
   `make std-lemmas JOBS=4` extended that build to 47 modules through
   both sets' `Lemmas` on the installed `Init`. All 47 matched in
   1,052 s. The stock Lean proof client agreed on both builds and the
   independent checker accepted both roots. `make slean-kernel` matched
   all ten slean f639ef078 fixtures, including four rejected files.
   The complete set roots on installed `Init` now agree across 157
   modules, reusing those 47 and building 110 more. The stock client
   verified the iterator proofs, slices and equivalence decisions.
   The independent checker accepted 74,694 declarations for HashSet
   and 55,610 for TreeSet, with overlapping imports. `make std-sets`
   runs the whole test from source.
   The joint source build with `Init` matched Lean on all 825 modules
   after one retry of a stalled `Init.Data.Array.FinRange` process.
   The stock set client agreed on both builds. With caches disabled
   the independent checker accepted all three generated roots,
   including 66,150 declarations for `Init`. Congruence on recursor
   applications avoided unfolding a million-step computation in the
   generated commutative ring proofs. See FASTER.md for the trace.
   The next 57 modules through `Std.Data` matched in 251 s with
   eight build processes, bringing the combined comparison to 882.
   Stock Lean agreed on both the set and data clients. The standalone
   checker accepted all 92,454 declarations reachable from the new
   root with no cache. `make bootstrap-data` runs the complete build.
   All 285 additional modules through `Std` matched in 1,046 s with
   eight build processes. The combined 1,167 comprise 668 `Init`
   and 499 `Std` modules. This was a staged comparison using 4df2dbe
   for the first 825 and 21fa522 for the remaining 342. Stock Lean
   agreed on all three clients, including the bit-vector proof,
   calendar and network tests. The eight-domain uncached checker
   accepted all five generated roots. The `Std` closure alone had
   111,901 declarations and zero errors. `make bootstrap-std`
   reproduces the full test from source.
   The first extension into `Lean` exposed missing induction
   hypotheses in `PrefixTreeNode` and `Json`. Applying a substituted
   function to a key can expose a recursive field in a dependent map.
   The builder now shares head beta reduction with metavariable
   instantiation. The independent kernel still checks exact recursors.
   Rebuilt all 42 additional modules through `Lean.Data.Json` and
   `Lean.Environment` with the fix. All matched in 238 s on eight
   processes, bringing the staged total to 1,209. The four clients
   agreed under stock Lean. The seven generated roots passed uncached
   checks at eight domains, including 54,598 declarations for JSON
   and 56,075 for the environment. Their imports overlap.
   `make bootstrap-environment JOBS=8` runs the full comparison.
   The next 212 modules through `Lean.Data` matched in 1,029 s with
   eight processes at 4bb23d0. This brings the staged total to 1,421.
   All five clients agreed, including a JSON-RPC response carrying
   an LSP position. The eight overlapping generated roots passed
   uncached checks at eight domains. `Lean.Data` alone reached
   99,059 declarations. `make bootstrap-lean-data JOBS=8` rebuilds
   the comparison from source. Long modules still dominate elapsed
   time. `Lean.Elab.DocString` took 114.2 s against 4.4 s for Lean.
   Four more modules through `Lean.Parser` matched in 37 s. Across
   both source trees all 1,425 modules agreed on public and full
   declarations including proofs. The full views contained 153,657
   declarations. Six clients agreed, including parser round trips
   and invalid input. The nine generated roots passed uncached
   checks on eight domains. The parser root reaches 88,969 declarations.
   Run `make bootstrap-parser JOBS=8` to reproduce from source.
   Extending those trees through `Lean.Elab.Command` at a6483cf
   matched all 90 additional modules in 533 s on eight processes.
   All 1,515 public and full module pairs agreed, covering 159,420
   full declarations. Seven clients agreed and all ten generated
   roots passed uncached checks on eight domains. The command root
   reaches 98,870 declarations. `make bootstrap-command JOBS=8`
   rebuilds the full comparison.
   At the same revision another 13 modules through `Lean.Elab.Frontend`
   matched in 84 s on eight processes. All 1,528 module pairs agreed
   on both views, covering 160,961 full declarations. Eight clients
   agreed, including removal of a declaration and recovery from a
   type error across edits. All eleven generated roots passed uncached
   checks on eight domains. The frontend root reaches 146,094
   declarations. Rebuild with `make bootstrap-frontend JOBS=8`.
   At 04a14bc, another 46 modules through `Lean.Elab.BuiltinCommand`
   and `Lean.Elab.Tactic.Simp` matched in 202 s on eight processes.
   Both views agreed across 1,574 modules and 164,430 full declarations.
   Nine clients agreed and all thirteen generated roots passed uncached
   checks on eight domains. Rebuild with `make bootstrap-simp JOBS=8`.
   At d406c1f, 21 more modules through `Lean.Elab.Tactic.Omega`
   matched in 336 s on eight processes. Both views agreed on all 1,595
   modules and 166,555 full declarations. All fourteen generated
   library roots passed uncached checks on eight domains. The tenth
   client also compares the proof terms generated by `omega` on both
   frontends. Rebuild with `make bootstrap-omega JOBS=8`.
   At e65f35f, another 101 modules through `Lean.Elab.Declaration`
   matched in 436 s on eight processes. The staged comparison checked
   both views of all 1,696 modules and 172,908 full declarations.
   All fifteen generated library roots passed uncached checks on
   eight domains. Both compiled examples agreed on 68 declarations
   and passed the same checks. Stock Lean checked the generated mutual
   recursors and rewrote with the imported theorem about leaf counts.
   Rebuild with `make bootstrap-declaration JOBS=8`.
   At f442bc5, all 17 further modules through `Lean.Elab.Structure`
   and `Lean.Elab.Deriving` matched in 116 s on eight processes.
   Both views of 1,713 modules agreed on 173,553 full declarations.
   All seventeen library roots and three examples passed uncached
   checks on eight domains. Stock Lean used the generated equality,
   ordering, hash and JSON instances of an inherited structure.
   Rebuild with `make bootstrap-deriving JOBS=8`.
   At e97b399, all 15 new modules for parallel elaboration and tactics
   matched in 115 s on eight processes. Both views of 1,728 modules
   agreed on 174,452 full declarations. The 25 library roots and four
   examples passed uncached checks on eight domains. The examples
   agreed on 197 declarations. The new one tests isolated metavariable
   assignments and ordered results in the presence of a failed job.
   Rebuild with `make bootstrap-tactics JOBS=8`.
   Extending the staged build through `Lean.Elab.Tactic.BVDecide`
   added 196 modules. One ordering difference in a nested mutual
   declaration led to 888ecfc. Rebuilt that module and its 24
   dependents on both sides. Both views of 1,924 modules agreed on
   188,236 full declarations. All 26 library roots and five examples
   passed uncached checks on eight domains. The examples agreed on
   256 declarations and all 13 stock Lean clients matched. The two
   bit-vector proofs depend on native verification axioms on both
   builds. Rebuild with `make bootstrap-bvdecide JOBS=8`.
   At f0cae08 another 90 modules through `Lean.Elab.Tactic.Grind`
   matched in 501 s on eight processes. The staged comparison checked
   8,651 direct imports and 192,040 full declarations across 2,014
   module pairs. The six compiled examples agreed on 262 declarations.
   All 14 stock Lean clients matched and all 33 generated roots passed
   uncached kernel checks on eight domains. The new example tests
   quantified rules, congruence, integer constraints and polynomial
   normalization. Rebuild with `make bootstrap-grind JOBS=8`.
   With the new linker at 213c20f, recompiled all six examples
   against those trees including the larger arithmetic fixture.
   All 265 declarations and 15 stock clients agreed. Uncached
   eight-domain checks passed again on all 33 generated roots.
   At 2597df1 extended the compared trees through `Lean.Elab.Tactic`.
   The 164 new modules matched in 415 s on eight processes. Across
   2,178 module pairs all 9,455 direct imports and 197,671 full
   declarations matched. The seven examples matched on 273 declarations.
   Stock Lean ran 16 clients and the uncached eight-domain checker
   accepted all 35 roots. The new cache example's three theorems
   use no axioms. Run `make bootstrap-all-tactics JOBS=8` for a fresh
   comparison or add `EXTEND=_build/bootstrap-grind` to reuse the
   recorded Grind stage.
   At 303a2f4 extended the staged builds through `Lean.Elab`. All
   54 additional modules matched in 385 s on eight processes during
   the release tests. Across 2,232 module pairs, 9,700 direct imports
   and 200,593 full declarations agreed. The new example uses
   `proofs/Scheduler.lean` directly, the same source Dune compiles
   into the example's OxCaml bindings. The eight examples agreed
   on 285 declarations. All 17 stock clients matched. All 37 roots
   passed uncached checks on eight domains. Run
   `make bootstrap-elab JOBS=8 EXTEND=_build/bootstrap-all-tactics`
   to repeat this stage, or omit `EXTEND` for a fresh build.
   The next nine modules through `Lean.Meta` matched in 72 s on
   eight processes. All 9,789 direct imports and 201,241 full
   declarations matched across 2,241 module pairs. The nine examples
   agreed on 286 declarations. All 18 stock clients and all 39
   uncached eight-domain root checks passed. Repeat with
   `make bootstrap-meta JOBS=8 EXTEND=_build/bootstrap-elab`.
   The extension to `Lean.Compiler`, `Lean.Server` and `Lean` built the
   last 178 modules in 436 s on eight processes. All 10,523 imports
   and 212,738 declarations agreed across the 2,419 module pairs.
   After a runner replacement interrupted a SAT example, a fixed copy
   repeated the library comparison from its saved manifest. All ten
   examples matched on 288 declarations. All 19 clients passed on
   both trees and all 43 uncached eight-domain root checks passed.
   The driver now switches to the newly compared IR for examples.
   All 288 declarations still matched. IO.appPath now survives runner
   replacement after startup. Repeat with
   `make bootstrap-lean JOBS=8 EXTEND=_build/bootstrap-meta`.
4. The runtime redesign, in this order:
   1. `Lean_obj`: the value representation of the AOT prototype as the
      one runtime library (immediates and Z.t Nats; constructors as
      mixed blocks tagged with Lean's constructor index; strings;
      version arrays locked by one compare-and-set, 30% over unsound
      in-place updates; closures, thunks, references, tasks), with the
      generic view `CompactedRegion.save` and sharing need.
   2. The interpreter and the runtime functions over `Lean_obj` (for code
      the front end defines at run time), replacing `Ir_value`. Phase A
      done (no module outside `ir_value.ml` depends on the representation);
      phase B done: `Ir_value.value` is a `Lean_obj.t` (kind
      `value non_float`; floats are host values, since an OxCaml float
      in a value array makes it a flat float array). Interpreted bench
      4.85 -> 4.28 s, compiled over `Ir_value` 3.65 -> 3.20 s, front-end
      test at parity (50 s both, interleaved). Its two decisions: (a) identity for `ptrAddrUnsafe` is one trailing raw
      word in every constructor block, 0 until first asked and then
      claimed by compare-and-set (a C stub on the raw word), as the
      `id` field of today's records; Lean's own header is 8 bytes, so
      memory stays at parity; (b) region objects stay `Packed` host
      values read through the accessors until step 4 freezes regions in
      OCaml's format; until then compiled code reads fields through
      `Ir_value`, not directly. This is
      where the speed is. The same compiled bench: interpreted 4.8 s;
      compiled over `Ir_value` 3.5 s (1.36x); compiled over OxCaml values
      0.36 s (13x). The whole front end compiled over `Ir_value`
      (`ir_aot --values`, registered with `Ir_eval`) passes the front-end
      test in 41.5 s against 46 s interpreted. Removing interpretation
      is worth about 1.3x; the representation about 10x.
   3. Lean's own modules compiled ahead of time into the binary by
      `tools/ir_aot`; the interpreter only for code defined at run time.
      Measured on the front end (`runFrontend`, 11,660 functions, 16 MB
      of OxCaml): as one file, -O3 had not finished after 40 minutes at
      16 GB; as units (Lean modules, merged where exports make them call
      each other: 235 units, the largest 5.6 MB) it compiles in 85 s,
      4.7 GB.
   4. Frozen regions: each `.olean` converted once into OCaml's own
      object format (out-of-heap blocks with `NOT_MARKABLE` headers,
      tested: they survive full collections and compaction, and mixed
      layouts read back), mapped and used in place by every domain,
      never scanned; frozen arrays copy on update.
   5. `CompactedRegion.save` writing Lean's format from `Lean_obj`.
