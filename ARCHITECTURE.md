# Implementation notes

## The checker in one page

`leanox check` is the product. It reads Lean's declarations and checks
every one with LeanOx's own kernel, on every core.

- **Input.** An export in lean4export's NDJSON format, or the `.olean`
  files of installed modules. Both become the same store.
- **The store** ([Store](lib/store.ml)). Terms, universe levels, level
  lists and constants are indices into flat arrays of 32-bit words outside
  OCaml's heap. A term is seven words: its kind and the range of its loose
  variables, three operands, the set of loose variables it reads, and its
  first copy, the first term that differs from it only in the numbers of
  its loose variables. Once loaded, the store is not written again. Every
  domain reads it without locks, and the collector never traces it.
- **The readers.** Workers parse blocks of an export and write each term
  at its export id, in one pass ([Export_store](lib/export_store.ml)). A
  second, exact reader ([Reader](lib/reader.ml)) takes any file the fast
  one does not understand, and it alone refuses a file. Installed modules
  are decoded in parallel and assembled (see Binary import).
- **The kernel** ([Nbe](lib/nbe.ml)). It evaluates where Lean's kernel
  substitutes. A value is a row of eight words in a table that one worker
  owns. Each value is kept once, so equal values have equal numbers, and
  what is known about a value (its weak head normal forms, its type, its
  unfolding) sits in its row. The loose variables of a term are a frame, a
  run of the worker's stack. The value and the type of an open term are
  remembered by its first copy and the values it reads. An argument is
  evaluated only if a later type mentions it, so most of a proof is checked
  and never evaluated. The substitution checker
  ([Type_checker](lib/type_checker.ml)) rebuilds the recursors of an
  inductive block for comparison and checks quotients and primitives.
- **The scheduler** ([Kernel_schedule](lib/kernel_schedule.ml),
  [Parallel](lib/parallel.ml)). The 512 largest declarations go first, one
  at a time. The rest stay in file order, one contiguous share per worker,
  so that a worker's tables serve its neighbours. A worker that runs out
  helps the others.
- **What domains share.** The frozen store and a few atomic counters. All
  that a worker learns is its own, for a session of 2^21 values, and then
  it starts afresh.
- **Why it can be believed.** The rules are those of Lean's
  `type_checker.cpp`, for each supported release. Agreement with stock
  Lean is tested on random declarations (`make kernel-fuzz`), on the Lean
  Kernel Arena's tests, and on Lean's own libraries and Mathlib.

The sections below describe each part as it is built.
[GOAL](GOAL.md) has the status and the plan, [FASTER](FASTER.md) the
measurements, [HANDOFF](HANDOFF.md) the checks.

## Planned design (2026-12-30; none of it is built)

[GOAL](GOAL.md) gives the order, the bounds and the gates. This section
says what would change in the design, so that it can be judged before any
of it is written.

**One reader, on every worker.** Today's fast reader has a coordinator.
Workers place terms, but names, levels, constants and declarations go to
one thread as records and are decoded again there, batch by batch, and
constants are resolved afterwards by their spelling. In the planned reader
the worker that reads a line finishes it:

| Line | What the reading worker writes | What needs order |
| --- | --- | --- |
| term | its row at its export id, sealed by its last word, as now | its parts are sealed first: lists of waiting terms, as now |
| name | parent and component at its id, in a flat table | the parent's id is lower; a name written twice sends the file to the exact reader |
| level | kind and operands at its id | the operands' ids are lower |
| constant | its row, with its name's id and its level list | nothing; the declaration is found later |
| declaration | a flat record in its block: name, parameter names, type, value, kind | its number, a sum over the blocks before it |

Level lists are kept once in a shared table. A table from a name's id to
its declaration is filled by the declarations with compare-and-set, so a
second declaration of a name is seen where it happens. When the blocks are
all read, the declarations are numbered by sums over the blocks, and each
block rewrites its constants from name ids to declarations. That ids are
dense follows from each block's first and last ids. No thread coordinates
and no batch joins: a worker claims the next block until none is left.
Nothing is allocated on OCaml's heap for a line. A declaration's name
becomes a string once, when its record is made. The fast reader refuses
nothing: whatever it does not know, or would store differently from the
exact reader, sends the file there.

A term's first copy is asked of its newest part first, which keeps a link
to the last term made of it, and only then of the shared table. The first
copy stays the first in the file, so the store is the same word for word,
and that equality is the test.

**Numbers with types.** A value, a term, a level, a level list, a
substitution and a frame are all `int` today. Each becomes a private
integer type in the module that owns its table (`type t = private int`),
at no cost in the compiled code. `Nbe` becomes six modules along the lines
it already has: values and their tables; frames and the caches keyed by
them; evaluation; reduction with conversion; inference; and the worker's
life. Evaluation, reduction with conversion, and inference are its three
recursive groups now, in that order, and each needs only the ones before.

**A frame with an identity** (if the count supports it). A frame is a run
of the stack and has no name: a term's value in it is found by hashing and
comparing the values the term reads, about 180 instructions. A frame would
get a number when it is made, from a counter that is never reused within a
session, and `Frame.t` could be had only from the function that assigns
it. A small table by term and frame number, two words, is then asked
first. It finds what was asked in this very frame. The lookup by values
stays behind it and finds what other frames left. One entry holds a
term's value and its type.

**No allocation and no shared writes, by the compiler's word.** The hot
path carries `[@zero_alloc]`, which this compiler checks. `Parallel` takes
portable closures and starts domains with `Domain.Safe.spawn`, which
refuses a closure that could write its parent's state or read a plain
Bigarray. The frozen store is a type that crosses domains by one assertion
at the place where it is frozen. The rows that the reader's workers share
are written through one small module with one rule: a row is written once,
by one domain, and read by others only after its seal. Tried on 5.4.0+ox
in small files ([FASTER](FASTER.md)).

**One loop per worker.** When reading is cheap, a worker chooses between
the next block of the file and declarations whose terms are all sealed.
Checking then starts while the file arrives. What depends on the whole
file (dense ids, names declared once) is asked at the end, before any
verdict is given.

## Lineage

The design follows slean's separate term store, checker, build scheduling and reference oracle. Leanox uses the mathematical content of the export as its interchange format. It currently has no Lean C ABI.

| slean area | Leanox implementation | Status |
| --- | --- | --- |
| slean-term | `lib/term.ml`, `lib/level.ml` | Shared expression DAG, universe substitution, closed instantiation and abstraction |
| slean-export, slean-ndjson | `lib/record.ml`, `lib/record_stream.ml`, `lib/reader.ml`, `lib/export_store.ml`, `lib/export_names.ml`, `lib/export.ml`, `lib/emit.ml` | Format 3.x reader, sparse references, typed applications and binders and parallel 3.1 writer |
| slean-olean | `lib/compact.ml`, `lib/olean_decode.ml`, `lib/olean.ml`, `lib/olean_extensions.ml`, `lib/imports.ml` | Read compacted module parts, decode kernel declarations and order their dependencies |
| slean-olean, slean-term | `lib/compact_write.ml`, `lib/lean_hash.ml`, `lib/olean_encode.ml`, `lib/olean_write.ml` | Encode ordinary and multipart binary modules and validate the staged output |
| slean-kernel (nbe) | `lib/nbe.ml`, `lib/store.ml`, `lib/ints.ml`, `lib/int_table.ml`, `lib/memo_cache.ml` | Evaluation kernel for definitions, theorems, opaque constants and axioms. See The evaluation kernel |
| slean-kernel (tc) | `lib/type_checker.ml`, `lib/kernel.ml`, `lib/inductive.ml`, `lib/recursor.ml`, `lib/quotient.ml`, `lib/primitive.ml`, `lib/natural.ml` | Substitution checker for inductive blocks, quotients and the elaborator; parallel declaration scheduling; reconstruction of eliminators |
| slean-parser, slean-elab | `lib/lexer.mll`, `lib/parser.ml`, `lib/scope.ml`, `lib/section.ml`, `lib/application.ml`, `lib/native.ml` | Bidirectional elaboration, universe constraints, binder inference, class search, projections and inductive groups |
| slean-elab | `lib/decl_name_gen.ml`, `lib/auto_bound.ml` | Generate names from elaborated signatures and infer omitted binder types and universes |
| slean-tactic | `lib/derive.ml`, `lib/derive_beq.ml`, `lib/derive_unary.ml` | Derive defaults, equality tests and laws, printers and hash functions |
| slean-elab-do | `lib/parser.ml`, `lib/do_notation.ml` | Ordered actions, nested lifts, binding patterns and early returns |
| slean-meta | `lib/constraints.ml`, `lib/class_info.ml`, `lib/synth_instance.ml` | First-order constraints, class outputs, prerequisite ordering and backtracking |
| slean-meta-match, slean-tactic | `lib/matcher.ml`, `lib/match_pattern.ml`, `lib/unify.ml`, `lib/tactic.ml`, `lib/simp_index.ml` | Pattern compilation, structural recursion, case analysis, induction, indexed simplification and equality transport |
| slean-frontend | `bin/frontend.ml`, `bridge/Frontend.lean` | Reference bootstrap via Lean's frontend and exporter |
| slean-build | `lib/parallel.ml`, `lib/project.ml`, `lib/native.ml`, `lib/reads.ml`, `lib/incremental.ml` | Source import graph, parallel declaration layers and in-process incremental checking |
| slean-compiler, slean-compiler-ir | `lib/lower.ml`, `lib/specialize.ml`, `lib/codegen.ml`, `bin/compiler.ml` | Erasure, direct applications, recursor specialization and parallel OxCaml object compilation |
| slean-ir | `lib/lean_ir.ml`, `lib/lean_abi.ml`, `lib/lean_layout.ml`, `lib/lean_ir_encode.ml` | Generate interpreter code, read boxed function signatures and encode Lean compiler metadata |
| slean-rt | `runtime/runtime.ml`, `runtime/pretty.ml`, `lib/hash64.ml`, `runtime/driver.ml`, `runtime/bindings.ml` | Shared data, closures, arithmetic, formatting and hashing with a JSON driver or typed OCaml bindings |
| slean-oracle | `test/dune`, `proofs/` | Reference source checking and independent replay |

## Parallelism

1. Native lexing identifies commands. Parsing uses a bounded set of domains. A syntactic dependency walk assigns each command a rank above every earlier declaration it references. Shadowed names can impose unnecessary ordering. Each layer elaborates against an immutable environment, then the coordinator publishes the new declarations. Each command has a disjoint sequence of term ids. The checker still enforces source visibility.
2. [Record_stream](lib/record_stream.mli) reads exports from channels,
   strings and files. For a stream the coordinator alternates two sets of
   up to 64 buffers, each targeting 64 KiB and finishing the last record
   even on a short read. Of a file every worker fetches blocks itself
   (`Record_stream.file`): block `k` holds the lines that start in the
   `k`th 64 KiB of the file, read with `pread`, and the next batch is
   fetched as further tasks of the batch being decoded.
   Workers treat the bytes as read-only until the batch joins.
   [Record](lib/record.ml) parses canonical applications and binders
   in place. `Record.next` returns their numbers unboxed, so the
   records that make up over 95% of a file allocate nothing. Short fixed literals use two overlapping native reads,
   both inside the live block and together covering every byte.
   A number of up to eight digits is one word of the block, checked
   and converted at once. The grammar cannot consume a newline. Each
   closing brace must end the record. On the store path
   `Record.application` comes first: it compares a line with the one way
   an application with the next id is written, and leaves all other
   lines to `next`. Other records go through `plain`,
   which reads JSON as the exporter writes it, and whatever that leaves
   (escapes, spaces, large numbers) through the general JSON parser,
   given the entire line. The tests require equal results from both. Workers retain no borrowed slices into reused buffers.
   On the graph path [Reader](lib/reader.ml) resolves the previous batch in file order
   while workers decode the current one. Two sets of growable arrays
   alternate roles. Each worker fills an exclusive slot. The coordinator
   clears each array after delivering its records, retaining its capacity.
   The sets swap only when both passes finish. A single worker still
   flushes the previous set before the swap. Only this coordinator writes
   the term arena and [id tables](lib/export_ids.ml). For integer
   links the table records how many consecutive ids map to their
   successor. It verifies each mapping on insertion. After the first
   exception, explicit pages hold the rest of the dense range. The
   same pages hold all dense ids for other value types. Sparse ids
   use hash tables and metadata wrappers share the underlying
   expression. The first error is reported in source order. Dune uses
   the same reader for the bundled prelude and primitive reference.
   `check -` reads the same channel format from standard input.
   With `--oracle`, both readers open one temporary copy of the
   stream. `Frontend.temp` removes it even if either reader rejects it.
   The direct file path lets workers place terms in the store during
   decoding, as described under **One pass** below.
3. [Kernel_schedule](lib/kernel_schedule.ml) puts up to 512 heavy
   declarations first by estimated size. Workers claim these singly.
   The remaining declarations stay in order in contiguous shares.
   `Parallel.init_near_indexed` uses compare-and-set to claim up to 64
   neighbours, shrinking the claim near the end of a share. Each worker
   takes its own share first, then helps with the others. The calling
   domain participates. After the join, the inverse permutation restores
   source order for diagnostics.
4. The writer batches 64 declaration groups at a time. Mutual groups remain intact. Each batch has independent interning tables and a disjoint arithmetic progression of ids. The coordinator flushes results in order, retaining at most twice the requested domain count of completed batches at once. This trades some sharing across batches for deterministic parallel encoding.
5. [Parallel](lib/parallel.ml) uses `Domain.spawn` because callbacks use
   libraries without OxCaml portability annotations. Concurrent writes
   require disjoint ownership or synchronization. A kernel worker owns
   its reduction caches and scratch arenas across declarations until
   its session resets. This convention still requires code review.

[Parallel.init](lib/parallel.ml) allocates a single result array. For a nonempty input of length `n` and grain `g > 0`, workers claim chunk numbers below `1 + (n - 1) / g`. Chunk `k` starts at `g * k` and writes `min g (n - g * k)` consecutive slots. Claiming a number before multiplying by the grain keeps the arithmetic within range even for very large grains. After every worker finishes the batch, the caller reads the slots in order, propagating the earliest exception. This avoids per-chunk result lists and quotient and remainder operations in the output loop.

`Parallel.with_pool` reuses workers across batches of one operation. Source discovery uses its pool for parallel parsing when only one file is ready. When several files are ready, each worker parses one file sequentially. Binary discovery, decoding export lines, elaborating dependent layers, finding executable dependencies and writing export batches each have their own scope. A single coordinator grows the pool on demand and assigns a callback to each participating worker under a mutex. Workers sleep on individual conditions between batches. The coordinator waits for all participating workers before reading the result slots. On return or exception it signals shutdown and joins every worker. Generated executables use the same code for successive batches of JSON calls. They release idle workers before processing a short final batch that can use its spare domains for array operations.

[Scheduler.lean](proofs/Scheduler.lean) proves that the assigned intervals cover every live slot, contain no out-of-range slot and cannot overlap for distinct chunk numbers. The model uses natural numbers and assumes unique atomic claims and completed workers. The proof covers the fixed-grain range arithmetic of `Parallel.init`. The shrinking claims of `init_near_indexed` are outside that model. The runtime's atomic operations, joins and the correspondence between Lean and machine operations remain trusted. The [compiled test](test/compiled_test.ml) checks the same input ranges in both implementations, including the largest array length without allocating such an array.

## The evaluation kernel

`leanox check` verifies definitions, theorems, opaque constants and axioms with [Nbe](lib/nbe.ml), a checker that evaluates instead of substituting. The design follows slean's evaluation kernel. The typing and conversion rules follow Lean's `type_checker.cpp`. The 4.37 distinctions found in [Review 1](ASTRA-REVIEW1.md) are tested in [conversion37](test/conversion37.sh). Inductive types, constructors and recursors go through it as well. The substitution checker in `type_checker.ml` handles quotient
signatures and reconstructs recursor shapes when evaluation could erase
syntax. The elaborator also uses this checker. For exports,
`LEANOX_KERNEL=subst` selects it throughout.

**Conversion before 4.38.** A recursor can eliminate a proof into
data and inspect whether the proof is already a constructor. Leave
projections intact until reduction asks for the field. Compare matching
projections before forcing both structures. For an early congruence test
on a safe definition or recursor, only identical arguments or structurally
matching lambda closures suffice. For partial and unsafe heads, first
try bounded argument comparison. Otherwise even equal recursive calls
can unfold forever. In the ordinary delta loop regular
definitions can compare arguments before unfolding. Abbreviations unfold
first. Compare proof arguments too, since checking against one expected
proposition does not ensure the two inferred propositions compare equal.

**Two views of an export.** The child link in `Term.shape` and the
expression in `Env.declaration` are type parameters. Elaboration needs
`Term.t` links and binder annotations. A normal NDJSON check uses
[Export_store](lib/export_store.ml) with dense integer links. The graph
path, used for stdin and irregular files, stages applications and binders
in unboxed entries in fixed-size pages. Other nodes retain their original
payloads. Regular exports can skip this staging step.

For ordinary checks, `Kernel.run_graph` passes the export's store
to `Kernel.run_store`, the same entry point used for installed modules.
A worker reconstructs original syntax through a private [Store_bridge](lib/store_bridge.ml)
when needed for recursor reconstruction, quotients and pinned primitives.
`LEANOX_STORE=1` affects the separate `Kernel.run` entry point that
starts from an environment. The [equivalence test](test/export_store_test.ml)
compares the environment and graph loaders word by word. For the direct
file loader it compares declaration names, parameters, lines and verdicts.

**One pass.** For regular files, workers write terms at their export
ids. The reader checks that the ids are consecutive in file order and
children precede their parents. This path needs no intermediate graph.
Constant and projection names are patched once all declarations are
known. A term's latest line is then found only where it can matter: a
term is written before whatever uses it, so only the terms between the
first one that names a constant and that constant's declaration can
name something not yet declared (`Export_store.latest_lines`; on
Mathlib 0.6% of the terms). A term that cannot be written
before a declaration reaches it (an out-of-range operand) hands the
file back to the graph reader below, so an invalid term no declaration
reaches still never fails a file. `LEANOX_DIRECT=0` forces the graph.

Before dispatch [Export_store.partition](lib/export_store.ml)
reads the first expression id in each block with the same grammar
as the workers. Scanning the boundaries backwards gives each block
an exclusive upper limit. Starts must increase and stay past the
preceding batch. The last block may write up to the store capacity.
Each write has to match the next consecutive id inside that range.
The join checks exact counts and continuity before any later batch
uses those ids. Irregular input takes the ordinary graph path.

[Record_stream.pipeline](lib/record_stream.ml) overlaps three tasks.
Workers place expressions and seal a composite's header when all
its children are sealed. They validate every child even if the first
is unsealed. A term's last word is published after its others, so a
worker sees whether a child is sealed, also one that another worker
has just written. At the end of its block it returns to the terms it
had to put off. The names of a block, a prefix and a part each, go in a
table outside the heap ([Export_names](lib/export_names.ml)), which the
coordinator adds to the file's; a name is spelled when it is first asked
for. The coordinator consumes levels,
constants and declarations of the previous batch in file order, and
one domain seals what is still left of that batch, on Mathlib one term
in 25. Because workers look into each other's blocks, the coordinator
first writes to every page of the batch: on Linux a page first touched
by a read costs far more. The kernel sees the store only after final
sealing, resolution and visibility checks.

**Frozen terms.** [Store_pack](lib/store_pack.ml) visits the terms
reachable from declarations, children first. It writes them directly
into the store's reserved arrays. A temporary array maps each positive
arena id through the environment's high-water mark to its packed id
plus one. Zero means unseen. Scratch and outlying ids go in a separate
table. Neither the traversal order nor sharing depends on source ids
being consecutive.

The [store](lib/store.ml) uses seven 32-bit words per term off the heap.
They hold a head (kind, universe flag and loose variable range), three
operands, the term's first copy and, in two words, a support mask for
loose variables. The mask is exact below variable 60; one more bit stands
for all others. The store also knows which definitions are projection
functions and which are instances (`shapes_of`), so that the evaluator can
take one field without evaluating the rest. [Store_node](lib/store_node.ml)
computes these fields from the children for exports and `.olean` files.
It returns an unboxed record so each destination can write the words
directly. In-memory terms reuse their existing loose range and universe
flag. Both formats share the rule for computing the last declaration
line a term depends on. Both loaders validate projection indices and
bound variable ranges before conversion to signed 32-bit words.
The range takes the bits above the six flags and kind bits. Its
maximum occurs at a bound variable, so checking just those leaves
suffices. Visibility is one integer comparison. Every
domain reads the frozen terms without synchronization and the collector
never scans them.

**Proofs stay in their files.** Proofs account for 78% of terms on Init
and 57% on Lean. A theorem points to a module and a root object.
[Olean_expr.Make](lib/olean_expr.ml) reads the object layout once for
three targets. [Olean_segment](lib/olean_segment.ml) builds frozen terms,
[Olean_walk](lib/olean_walk.ml) collects proof dependencies and
[Olean_proofs](lib/olean_proofs.ml) decodes private terms on demand.

The walk memoizes each object's set of references to declarations of its
own module. Imports precede their users. The kernel checks visibility
again on every declaration, so a missing edge can only cause rejection.
The walk records resolved names and stops at terms the segment already
owns. The loader chooses how to share the rest according to the
lifetime of the result.

- `On_demand` keeps proof-only objects in their files. Within one
  worker session the object memo shares them across proofs. Direct
  checking never has to prepare independently relocatable blocks.
- `Independent_blocks` records the first proof in the segment's object
  table. A second distinct proof promotes the subtree to the frozen
  store, following Gruszka's pack. Every remaining expression belongs
  to exactly one proof. Cache construction freezes 2.28 million terms
  on Init and 8.37 million on Lean, compared with 1.60 and 7.20 million
  during direct checking.

Modules with proofs stay mapped. The loader drops their resident pages
after the walk and the last reader drops them again after decoding.
`Compact.drop` uses `MADV_DONTNEED` on Linux and remaps the file at the
same addresses on macOS.

**The worker's arena.** Frozen terms occupy the start of a reserved
array with space for 2^31 − 1 term ids. Workers claim chunks of 2^16
ids above them from a free list or an atomic counter. Each arena
numbers levels, lists, literals and universe names after the store's.
For a file-backed proof it allocates pages of the object memo on
demand, seeding each page with the loader's resolved names and terms.

`Nbe.reset` returns the chunks and forgets the session's tables.
The last session returns its chunks at the end of the check. A table
that survives a reset must never retain an arena id. For example,
`arena_wides` lives for one session and `masks` stores only argument
masks.

**Values.** A term is never rebuilt. `eval` takes a term, a frame holding the values of its variables, and a universe substitution, to a weak-head value. A binder becomes a closure (term, the values it reads, substitution), so beta reduction lays out a frame and universe instantiation rides on the closure. Values, levels and level lists are hash-consed in arrays owned by one worker: equal computations are one value and structural equality is an integer comparison. An application is its head and a run of arguments in a shared spine pool, hashed as a whole. The weak-head reduct, the full reduct and the type of a value are stored in three words beside it, so a lookup is an array read.

**What makes it fast.**
1. Workers reuse facts across declarations even when scheduling takes
   them backwards in the order. The kernel checks the visibility of
   whole terms before consulting inference caches. A worker drops its
   session after 2^21 values.
2. Free variables are reused. Going under a binder of the same type again yields the same variable unless that one is still in scope, so what was learnt about the body the first time still applies.
3. An argument that the function's codomain does not mention is never evaluated. The support mask of the codomain decides. Most arguments of a proof are proofs, which no type mentions, so most of a proof term is checked without being evaluated.
4. A closure keeps exactly the values its term reads. The store's support mask is exact below variable 60; for a term that reads beyond, `wide_support` finds the rest once, and [Far_reads](lib/far_reads.ml) lists those variables. Exact reads matter: an upper bound would tell apart closures that differ only in variables they never read. `LEANOX_TRACE=1` prints the heads of every comparison that misses the cache, for diffing against slean.
5. An application spine is evaluated, checked and typed in one pass over the Pi chain of its head's type, with the arguments on the worker's stack as the codomain's frame and no closure per argument.
6. The type of a lambda is a `vpit` value: its codomain at an argument is the type of the body there. Checking a lambda never builds a codomain term.
7. Applying a function to several arguments pushes them through a run of lambdas without creating the closures in between, from a per-worker argument stack. The hot path does not allocate on the OCaml heap.
8. A frame is a run of the worker's stack, so a variable is one read and going under a binder is one write. Nothing about a frame is interned. A function with no free variables uses its arguments in place as its frame.
9. Applying an application to more arguments hashes and compares the joined spine where its two parts already are, and copies it only for a new value. An application of more than 256 arguments keeps its last block of them and a link to the application of those before, so a function given n arguments one at a time costs n, not n², in time and in the pool.
10. Results of `eval` and `infer` on open terms go through direct-mapped [Frame_cache](lib/frame_cache.ml)s keyed by the term's first copy and up to 13 values it reads, all compared on a hit; closed terms use [Memo_cache](lib/memo_cache.ml). Both forget on collision. Conversion results are kept exactly ([Int_table](lib/int_table.ml)).
11. An export writes an open term again for each depth it stands at. While reading, all domains share one lock-free table ([Copies](lib/copies.ml)) that finds each term's first copy, the same term once each variable is numbered by its place among those read. A term's slot is near the place of its latest part, so terms that stand together are found together. Caches use the first copy, so what is learnt at one depth holds at all. In `.olean` input every term is still its own first copy.

**Order of checking.** Workers take declarations in any order, so one may compute with another that has not been checked yet, or that will be refused. What it then accepts counts for nothing: one error refuses the file. Two things are needed for that. The bad declaration must be refused by its own check, whatever a worker remembers, which is why `Nbe.closed` tests lines and loose variables first. And using it must do no harm meanwhile: `Nbe.eval_root` is the one way to evaluate a declaration's own term and refuses a loose variable, which would be read from outside the frame, and `Store.bounded` limits what a block says of its size.

**Numbers that fit.** Terms, values and places are kept in 32 bits. Each is bounded where it is made: `Store.numbered`, `Store.line_word`, `Ints.grow`. `tools/small-limits.sh` builds with far smaller limits, to try the code that refuses.

**Tables with an owner.** The runtime collects faster for every Bigarray byte it allocates. The tables a worker grows are in use until its run ends, so `Ints.make_owned` allocates them without that count. An outgrown hash table is freed at once, and `Nbe.give_back` frees a worker's growing tables when the run has its results.

**Trust.** Native arithmetic on literals is used only after `Primitive.check` has compared the definitions with the pinned ones, as before. Universe parameters are validated when a term is checked, and a cached check of a term that mentions universes is reused only by declarations with the same parameter list. Evaluation is only applied to terms that have been checked, and every beta step, unfolding and conversion draws from the declaration's step budget.

[Kernel_nat](lib/kernel_nat.ml) applies Lean's `LEAN_NAT_MAX_SIZE`
to kernel literals and arithmetic. The size is in bytes, rounded
up to a whole 64-bit limb, with at least one limb per numeral.
Power and left shift check the exponent or shift count and estimate
the size before allocating. The default selects the existing
arithmetic operations for ordinary literals, successors, sums,
differences and products when their own allocation bound suffices.
Both kernel evaluators share the primitive registry. The runtime
and generated code use [Natural](lib/natural.ml) directly and keep
their existing allocation bound.

**Loading.** [Olean_store.load](lib/olean_store.ml) numbers constant
names, gives each module to one domain and lays the resulting segments
end to end in parallel. The loader never builds a heap graph of terms.
Each domain lays one run of neighbouring modules, the runs equal in
terms, and the segments' pages are given back on one domain afterwards:
the store is one mapping, and first touches of small neighbouring
pieces from many domains, or an unmap beside them, wait in the OS.
The tables by constant (`ops`, `cases`, `matchers`, `shapes`) are made
on all domains, here and after an export is read (`Store.continue`).
[Olean_order](lib/olean_order.ml) resolves duplicates by Lean's
`subsumesInfo` rule, groups blocks and puts dependencies first. Where
two realized theorems subsume each other, the first wins so that its
proof's dependencies are relative to the right module. Members of an
inductive or mutual block share one line in this order.

The substitution checker checks quotient signatures through
[Store_bridge](lib/store_bridge.ml), which materializes only declarations
looked up via `Env.fallback`. Explicit roots, `--oracle` and
`LEANOX_KERNEL=subst` use the original loader.

**The store cache.** [Store_cache.load](lib/store_cache.ml) opens a
cache per root and search path. A hit needs only read access. On a miss
the check decodes the files directly, proofs on demand, and waits for
nothing else. After its verdict it starts `leanox cache --background` in
a session of its own ([Cache_io](lib/cache_io.ml) `detach`), at low
priority and on half the cores. That process decodes the files again
with proofs as relocatable blocks, writes a temporary file, renames it
into place and validates it. A lock in the directory admits one writer
at a time, and `write.log` there keeps what the last one said.
`leanox cache FILE` does the same in the foreground, for a CI job or a
container that ends with its command. Set
`LEANOX_CACHE=off` to disable caching or name a directory to override
`$XDG_CACHE_HOME/leanox`, `~/Library/Caches/leanox` on macOS or
`~/.cache/leanox` elsewhere.

The term and visibility arrays start on 64 KiB boundaries. Each maps
privately at the start of its address reservation, leaving the space
above it for workers. Marshal stores metadata, the proof index and the
tables by constant. The reader derives only `ops` and `known` anew.

[Proof_block](lib/proof_block.ml) writes the terms of a fresh arena
in allocation order. References point to frozen terms or to earlier
entries in the block. Each term carries its head, operands and
support; its `latest` is computed as it is placed. Workers read a block with `pread` into a reusable buffer.
They reserve its ids in one batch, filling the current chunk before
claiming more. A block needs only the starts of its chunks to relocate
references in one pass. `Store.map_operands` is the common description
of which fields to translate during assembly, writing and reading.

`tools/cache_compare.exe FILE.olean [session]` compares the result to
direct decoding, including ids, every term word, visibility, levels,
lists, names and literals. Sessions of one, 64 and all proofs exercise
different patterns of arena reuse.

*Validity.* The prologue holds a magic, the format version and the identity of the writer (a digest of the format and the LeanOx executable's path, device, inode, size, modification and change times): another build ignores the file. The header holds the root, the search path, every module the closure imported with the file it resolved to, and for every part of every module (`.olean`, `.server`, `.private`) its device, inode, size, modification and change time, taken as soon as the files are open. A run looks for parts that changed and imports that no longer resolve to the same file through the same search path (`Olean.locate_module`, so a module newly shadowing another in an earlier directory is noticed). A write to a file changes its change time, which only root can set back. Then the file itself: its length, the section bounds and alignment, a 63-bit hash of the header and one of the whole body (four lanes of the xxHash64 round, read with `pread` in parallel 16 MiB pieces: 15 ms for the original 570 MB Lean cache), and only then are its bytes unmarshalled; block indices, theorems' blocks and section lengths are checked against each other, and relocation checks every reference of a block against what precedes it. Any failure, a missing, truncated or corrupt file included, makes the run load directly and has the file rebuilt (`test/olean.sh`). A write goes to a temporary file in the same directory, renamed over the old one, so concurrent writers each leave a whole file and readers see an old or a new one, never a mix.

*Trust.* The cache is trusted as the `.olean` files are: its hashes detect damage, not forgery, and whoever can write it can make LeanOx accept anything, since the terms and proofs it holds are what the kernel checks. It lives in the user's own cache directory, as writable by the same people as the user's toolchain; point `LEANOX_CACHE` elsewhere, or turn it off, where that does not hold.

**After an edit.** When a few files have changed, the cache is still
used, and stays as it is. [Store_update](lib/store_update.ml) keeps every
module whose file and imports, all the way down, are as they were and
that the root still reaches. `Olean_store.extend` decodes the rest after
the mapped terms, with the code that loads a whole closure onto an empty
store. Constants are only added: a dropped one becomes undeclared and its
number is not used again. Kept declarations keep their lines and come
first in the order; they depend on nothing that was dropped.

What could make a kept module mean something else is ruled out or sends
the run back to a full load:
- Lean realizes the same theorem in several modules, and the store holds
  it once. Modules that share a declaration are kept or decoded together.
  A module that newly declares what a kept one does brings that one in.
- A scan of the kept modules' terms looks for a dropped constant, which
  only a module that names what it does not import can have. Proofs take
  `latest` from the lines of the constants they name as they are placed,
  so a proof that names one fails its check.
- The constants behind literals must all be kept.

If more than an eighth of the files, by size, would be decoded, the run
loads everything and has the cache written again. The full check runs
either way; only decoding is saved. `test/store_update.sh` compares the
verdict with an uncached one after each of a series of edits.

**Trusted dependencies.** The store records the file each constant was
taken from (`files`, `home`). With `--trust-dependencies`,
[Trust](lib/trust.ml) assigns each file to the outermost search directory
above it and checks the root's library alone. Libraries under a common
search directory are one library, and a file it cannot place is checked:
in doubt it checks more, never less. `Kernel.run_store` skips a trusted constant except
for one test: the primitives it computes with natively must still be
Lean's. A theorem realized in two libraries counts as part of the one
whose copy the loader kept, as in a full check.

**Work the kernel skips.** Before unfolding a definition or reducing
a recursor, two applications of the same constant at equal universe
levels and the same arity can agree by congruence. The kernel tries
their arguments within a step budget (`attempt`, `probe_args`). This
lets separately allocated copies of a recursive computation agree
without evaluating it. If the probe fails or runs out of steps, the
kernel remembers the attempt and continues ordinary conversion.
Different branches can give the same result on the selected input.
[The recursor test](test/recursor_test.ml) covers both outcomes.

During lazy delta reduction, each side can remember applications it
unfolded, including abbreviations. If the opposite side reaches that
exact interned value, the two reductions meet. If only the heads
match, the kernel still compares the arguments. The short history is
local to one comparison. Forgetting an entry only loses an opportunity
to stop early. The [delta test](test/delta_test.ml) exercises both
directions and a mismatch with the same head.

For closed terms the kernel recognizes a fully applied Nat
primitive from its head and arity before evaluating its operands.
If only one side has such a head, unfold the other side first when
possible. This can expose the same arithmetic expression on both
sides. Matching applications get the existing bounded argument
comparison. Failure falls through to ordinary arithmetic and delta
reduction. The operation table and numeral limits are unchanged.
[Wrapped.lean](test/data/Wrapped.lean) exercises both directions
and a control proof that requires actual computation.

`relevant` skips arguments unused by a definition and proofs whose
propositions are already compared. A value that is certainly data
needs no type lookup for proof irrelevance (`surely_data`). The kernel
checks a lambda against the required function type, binder by binder,
without building or comparing its own type (`check_lam`). Each value
remembers the unfolding of its head.

**Scheduling.** [Kernel_schedule](lib/kernel_schedule.ml) ranks only
the 512 largest bodies in a bounded priority queue. Earlier positions
win ties. A permutation puts those jobs first and keeps all other jobs
in module order. Its inverse marks selected jobs and restores the
original order for reporting.

[Parallel.init_near_indexed](lib/parallel.ml) gives every domain a
worker index for the duration of this check. Domains take the large
jobs one at a time, then claim up to 64 neighbours at a time from their
own share. When a share runs low, claims shrink. An idle domain helps
with another share using its own evaluator. After the join, the caller
returns the last proof chunks and aggregates optional counters.
Evaluators and bridges are now collectible even in a long-running
process. The scheduler retains no store or worker registry.

**Counters.** `LEANOX_STATS=1` prints loader phases, collector counts and each worker's operation counts summed, in the terms slean's `nbe-stats` feature uses, so the two can be compared count for count. `LEANOX_SLOWEST=N` prints per-declaration times.

[nbe_profile](tools/nbe_profile.ml) takes a module file and selected
theorem, definition or opaque declaration names. Each replay starts a
fresh evaluator session on a worker. It scans the completed session
before that worker resets, grouping applications by head and arity and
projections by structure and field. Results print in name order. It
reports the ten most common groups, total values and fuel consumed.
Normal checking contains no hooks for this scan. Use `leanox check`
for validation of the complete environment.

**Frames and closures.** `var w top i` is the stack cell `top - 1 - i`. A frame holds a value for every variable its term reads; its other cells may hold anything, so nothing may look at them. `closure` copies the values read into the spine pool, in the order of the support mask, and `enter` lays them out again before the body is evaluated. A run of lambdas or lets is walked in one loop. A lambda's type also keeps the type of the body under the whole run when that mentions no free variable, because it is then the same for all arguments. A value and what is known about it (reducts, type, unfolding) are one eight-word record. Two lambdas or two function types are compared by walking both binder chains.

**Stores without barriers.** On ARM, OCaml 5 puts a memory barrier (`dmb ishld`) before every store to a heap word or a mutable record field, and before a store to a word-sized Bigarray cell. A store to a 32-bit cell has none. So what a worker writes at every step (stack pointer, fuel, budget, pool sizes, operation counts, the argument stack) lives in `Ints.t` cells, and the loader decodes into `Ints.t` buffers with one length update per node. `objdump -d _build/default/bin/main.exe | grep -c dmb` by function shows what is left.

**Safety.** A declaration can refer only to declarations at its own
safety level or below, in the order safe, partial, unsafe. The inference
cache key includes that level. Unsafe inductives skip positivity.
For an unsafe or partial definition the kernel checks the type before
making the block visible to the body. Lean's `DefinitionVal.all` is
compiler metadata. A definition participates only if the list includes
it and the other definitions agree on the list, safety and universe
parameters. This lets a partial definition inherit a recursor's list
without including the inductive types in its block.

**Order.** A depth-first walk orders declaration blocks and rejects
cycles between them. The loader computes `latest`, the last line named
by each term, in a forward pass per module. Workers compute the same
information for private proof terms. A literal counts the constants it
stands for. `Nbe.closed` checks each root before inference, including
when a worker has already seen it under a later declaration.

[Block_visibility](lib/block_visibility.ml) gives both checkers the
same rule inside an inductive block. Family headers see earlier lines
only. Constructor signatures may also refer to the families. Recursor
signatures may also refer to constructors. Only the computation rules
may call the block's recursors. For signatures that may name some of
the block, [Store_walk](lib/store_walk.ml) visits just the subtrees
whose `latest` is this line, once per shared term.

**Closures compared as terms.** The same type written at two binder depths evaluates to two closures over different terms and different captured values, which are equal but not identical. Before comparing them binder by binder, `alike` walks the two terms side by side, looking up each free variable among its own captured values, with a bound of 256 nodes; it evaluates nothing. On `goCache_Inv_of_Inv._mutual`, the largest declaration in Lean, this took comparisons from 586k to 204k.

**Recursors.** The first recursor of a block checks the whole family:
[Recursor](lib/recursor.ml) builds the recursors Lean would generate
from the types and constructors, on terms from the worker's
`Store_bridge`, and the declared ones must be those terms, up to binder
names. Conversion is not enough: any proof converts to any other of its
proposition, so a recursor altered in a proof would pass where stock
Lean refuses it. Being the same term includes its universe levels, so
[Level](lib/level.ml) simplifies `max` and `imax` by exactly the rules
of Lean's `mk_max` and `mk_imax` ([Kernel.lean](proofs/Kernel.lean)
proves that they keep the value), and the families of a nested type
are those its constructors mention as written, before any reduction. It also checks universes, large elimination, K and the
recursion and nesting metadata. `Nbe.check_recursor` still checks every
signature and the type of each computation rule applied to its inputs,
and constructor positivity is checked independently.

**Annotations count once.** Terms drop annotations (`mdata`), which no
typing rule sees, but Lean 4.37's rule for large elimination does: in a
proposition with one constructor, a field that is data must appear bare
among the arguments of the constructor's result. Each reader therefore
records which of those arguments stand under an annotation
(`annotated` in [Env](lib/env.ml); [Annotations](lib/annotations.ml)
follows them through an export's ids), and `Recursor.generate` passes
over them. From 4.38 the declaration itself says whether it may
eliminate into every universe. An export made without `--export-mdata`
has lost the annotations: Lean's own checker and LeanOx both refuse
such a type there.

**A proof is not evaluated.** Since Lean 4.37 a recursor's major premise
is reduced only when it is data. A recursion on a theorem would
otherwise compute where the same recursion on a variable is stuck,
though the two proofs, and so the two recursions, are equal. K and
structure eta come first and need no evaluation.

**Inductive types and constructors.** `Nbe.check_inductive` checks an inductive type's telescope and constructor list, and a constructor's parameters against its type's, its fields' positivity (`strictly_positive`, over values: a block member may not occur in a binder's domain or in an argument of a member) and its result. `LEANOX_STORE=1` checks an `.ndjson` export through the flat store as an `.olean` is checked: `make arena-store` runs the Arena suites through this path (223 exports, 0 failures).

**Measurements of the first evaluation kernel** (December 2026, kept as the record of that change; the present numbers are in [FASTER](FASTER.md) and [GOAL](GOAL.md)), on an Apple M1 Max in desktop use, Lean 4.36.0 `.olean` files, wall time of `leanox check` in total, one run each, beside `slean-kcheck check --olean` built from `_ref/slean` on the same machine. The first column is the tree before this work.

| Input | Domains | Substitution kernel, old loader | Evaluation kernel, direct loader | slean-kcheck |
| --- | --: | --: | --: | --: |
| Init (66,150 declarations) | 1 | 62.4s | 5.58s* | 3.62s |
| Init | 8 | 12.9s (10 domains) | 1.09s | 1.16s |
| Std (111,901) | 1 | | 7.64s | 5.77s |
| Std | 8 | | 1.62s | 1.85s |
| Lean (212,552) | 1 | 117.7s | 10.06s | 7.92s |
| Lean | 8 | 23.2s (10 domains) | 2.35s | 2.72s |

\* Desktop noise during that run; direct reruns of the same build take 4.7–4.9s.

The thread count is the checking domains; both load the .olean files on every core. Median of three interleaved runs, from `tools/bench_compare.py` (results and chart in `bench/`). Both check the same set: every constant of every module, unsafe, partial and internal ones included (slean reports 64,714, 109,203 and 204,450 because it counts an inductive block once). The first column checked the 59,979 and 175,539 safe constants reachable from exported ones.

On eight domains LeanOx is ahead of slean on all three; on one it is 1.25–1.4 times slower. Retired instructions on one domain: Lean 99.6G against slean's 76.5G, at about the same instructions per cycle; [FASTER.md](FASTER.md) explains why the remaining gap is memory latency rather than instruction count. Every declaration is accepted and the declaration, axiom and inductive counts agree with the old path. `make arena`: 223 exports, 103 accepted, 90 rejected and 30 where either is allowed, with no failures. Morrobay (x86, 16 domains): Init 1.7s, Std 2.9s, Lean 3.8s, all accepted, release tests pass.

Operation counts for Lean on one domain, ours and slean's: evaluation misses 29M and 28.4M, values 17M and 12.9M, inference misses 8.1M and 7.4M (an open application's type is reused where the environment agrees on the variables it reads, as slean does), comparison misses 4.2M and 2.9M, unfoldings 3.0M and 2.0M. Instructions per second are the same for both. The decisive measurement: slean built with its derived rules off has the same counts as ours within 10 to 15% on Init (unfoldings 1.83M and 1.95M, application evaluations missed 13.3M and 14.6M, values 7.5M and 8.8M, environments 10.2M and 11.5M) and retires 34.5G instructions where we retire about 50G. So the remaining 1.7x on one domain is cost per operation in the generated code, not something a rule would remove; derived rules themselves are worth 4% to slean. Eight independent single-domain processes each slow down 1.39x on this machine, the same as slean's summed time, so that part is hardware.

Tried and not kept: derived rules for hot definitions (slean with them disabled is 2 to 4% slower, for 675 lines), trimming the environment for the inference cache key (38% fewer application misses, more instructions), environments as frames of 32 copied on push (fewer lookups, more copying), larger lossy caches (no change), a larger minor heap or space overhead (no change), one store with equal terms shared across modules (22% fewer terms, 8% fewer kernel operations, 1.5s of sequential work at load; worth redoing in parallel).

## The rules of two Leans

Lean 4.38 changed the kernel's rules, and a file is checked by the rules
of the Lean it comes from. [Edition](lib/edition.ml) names them; an
export's format (3.2 and up is 4.38) or an `.olean` file's header decides,
and the environment and the store carry it. What 4.38 changed:

- An inductive type declares what it may do: be impredicative, reduce by
  K, have projections, eta and large elimination. `Edition.features`
  holds the declaration's word. `Recursor.permissions` checks that it is
  allowed, and nothing derives it. Until 4.37 the shape decides.
- Universe levels are compared completely
  ([Level_canonical](lib/level_canonical.ml), after Lean's
  `Level.Canonical`; tested against brute force).
- A theorem is opaque. A recursor that eliminates only into propositions
  has no rules. A type is unit-like when its fields are, and through
  function types. A partial application of a recursor by K, or on a type
  with eta, is applied to variables and reduced.
- A constructor is checked with the types of its block as axioms. The
  evaluator keeps results between declarations, so it ends its session
  when one could cross that border (`Nbe.start`).
- Byte arrays are literals, and the first field of a string literal is
  one. `ByteArray.size` and `ByteArray.getAsNat!` compute on them, by
  definitions pinned from 4.38's `Init`.
- `Quot` lives in `Sort (max 1 u)`.

In both versions an argument `eagerReduce _ _` is compared computing
numbers and Booleans even under variables (`Nbe.computes`), as Lean does.

Running out of stack is an asynchronous exception in OxCaml, which only
`Sys.with_async_exns` turns into one that a handler sees: the kernel does
so for each declaration (`Kernel.diagnostic`), and refuses it.

Both kernels have both sets of rules. The front end and the `.olean`
writer are 4.37's alone (`Compact.target`). The small tests of the Lean
Kernel Arena run in the test suite (test/arena.py).

## Binary import

[Compact](lib/compact.ml) reads the files of the Lean builds it lists (4.37.0 and 4.38.0-rc1), all of one closure from the same build. Each part is the file mapped read-only (`Unix.map_file`), read only through Compact's bounds-checked readers (`u8`, `u16`, `i32`, `i64`, `word`, `sub`), which the IR runtime uses too; virtual addresses index those mappings. The kernel loader ([Olean_store](lib/olean_store.ml)) unmaps a module's parts (`Compact.release`) as soon as the module is decoded when it has no theorem, and otherwise gives back their resident pages (`Compact.drop`), so touched pages do not accumulate; workers read the proofs from them later. The reader checks the version and commit, region bounds, child order, object sizes and field layouts for accessed data. It reads scalar and arbitrary-precision natural literals. For Lean's module system the public, server and private regions form one image. Later regions can reference earlier ones. The private root supplies full definitions for a non-module client. The kernel reader skips extension payloads, compiler IR and executable closures. Use trusted files. Layout checks do not validate the entire image or bound resource consumption.

The object decoder memoizes names, levels and expressions by address
within each image. `Term.Ids` selects buckets by low bits, and all
addresses are word aligned. Folding the word address into the byte
address with XOR distributes the keys. This is reversible from the
high bits down. Keeping every bit matters because an expression lookup
precedes object validation. A tagged scalar must never alias a cached
expression.

For a standalone full import without metadata, each [Olean](lib/olean.ml)
worker releases its module's mappings after decoding every safe slot.
Subsequent ordering and duplicate checks use the decoded values.
Other slots fail the safety check before any field read. A rooted
traversal can still need undecoded declarations. Metadata callbacks
can still read the whole image, and callers supplying their own graphs
retain ownership. All three keep their mappings.

Lean's `Expr.letE` stores a `nondep` flag for `have` binders. The elaborator's term arena keeps this bit in its interning key and preserves it across substitutions and serialization. Structural comparison for kernel checks ignores it, just as it ignores binder names. The packed proof checker discards the flag and cannot reconstruct it. Module emission uses elaborated terms.

[Olean_decode](lib/olean_decode.ml) reconstructs names, levels, terms and the eight constant kinds. Internal-name filtering inspects original components before rendering escaped identifiers. The decoder erases expression metadata and stores the leading lambda names of `._default` definitions separately from the nameless kernel terms. These names identify the fields a default depends on. For ordinary declarations, the decoder keeps the names and binder kinds from the leading forall expressions. Native applications use them for argument placement. `leanexport` can share alpha-equivalent types with different binder annotations. [Binders.lean](bridge/Binders.lean) reads this information directly from Lean's environment for differential testing and for the bundled prelude.

[Olean](lib/olean.ml) discovers imports from a shared queue: a module's imports start reading as soon as it is parsed, so no domain waits for the slowest file of a level. It then orders modules by deterministic depth-first traversal from the roots. For a full import, each worker decodes a module with private pointer caches and a disjoint sequence of term ids. The coordinator merges the name index and orders declarations by dependencies. With explicit roots, the parallel stage indexes all modules and the coordinator decodes only the terms needed for duplicate resolution and the selected closure. This saves work on small requests while limiting their parallelism. [Closure.lean](proofs/Closure.lean) proves least closure and distribution over unions of roots for a fixed dependency relation. This assumes a correct graph and leaves decoding, edge extraction and traversal order to be verified separately.

Default kernel roots exclude internal and unsafe names. Native imports also select public field defaults, inherited defaults and the flattened constructors of structures with parents. These declarations go through the same kernel checks as other imported roots. Reaching an unsafe or partial declaration fails. Dependencies include literal support, the quotient package and equality, mutual inductives, constructors and nested recursors. The loader groups inductive declarations at one environment position and retains separate positions for the quotient primitives. The ordinary kernel rechecks the resulting environment. The native frontend can use a binary module as a replacement prelude or import it alongside local sources.

[Olean_extensions](lib/olean_extensions.ml) reads eight persistent extensions. It decodes exported name aliases, protected declarations, pattern tags, class names with output argument and universe positions, ordered structure fields and parents, global instance declarations with priorities and synthesis order, compiler inline attributes and simplifier entries. Alias targets must be present in the current view. Unqualified lookups skip protected names. The incremental engine tracks both kinds of lookup, including misses. Each module is decoded on one worker. The reader checks the name of each global instance against its stored constant expression. It skips scoped entries. The reader registers the synthesis order with each candidate. The solver reads parameter annotations from the class type. Each parent records its type name, projection and subobject flag. Field lookup follows these projections recursively. Instance search still lacks the full Lean discrimination tree, default instances and source declarations with `extends`. No Lean callbacks run in this path.

`Lean.Meta.simpExtension` carries global theorems and unfolding directives. Constant proofs can name a generated theorem different from the original user declaration. The decoder preserves the discrimination path, the origin for erasure, the priority, the pre- or post-order phase, the permutation flag and the original direction. The proof already encodes the direction. The reader skips nonconstant proofs, scoped registrations and lists of generated unfolding equations. An equality with a constant head can enter the index even when it came from Lean preprocessing a different proposition.

[Imports](lib/imports.ml) discovers all binary roots together. It assigns shared terms and declarations a single identity and position across the project. The coordinator records the declarations and metadata belonging to each module and merges them into immutable views, suppressing repeated modules in diamonds. Registration follows import order, including boundaries between compiled and local modules. The coordinator caches the first binary import's environment for reuse by clients. For a restricted prelude, a separate view limits visibility to the requested declaration closure. Parallel workers decode ordinary imports in full. Terms in modules reached only through the restricted prelude are decoded on demand for the selected roots and duplicate checks.

### Visibility in source and binary imports

[Module_header](lib/module_header.ml) represents each direct import with its re-export, import-all and meta flags. [Parser.header](lib/parser.ml) consumes just the header and preserves lookahead for the declaration parser. [The header check](tools/check_headers.ml) distributes independent comparisons with the installed public binary roots across domains.

[Visibility](lib/visibility.ml) computes separate implementation and export environments for a module. It follows imports in a deterministic order and resolves repeated paths before inserting declarations. A full path can upgrade an earlier signature-only view. A signature-only path follows re-exports and never gains access to private declarations. Each view uses its own instance and structure metadata. The private name prefix is available through an alias on an import-all path. These restrictions also apply to reused elaboration results. Kernel checking and dependency analysis use the complete definitions.

[Auto_bound](lib/auto_bound.ml) looks for free names in signatures, infers simple constraints from the explicit parameter types of known constants and passes the resulting binders through section generalization. For omitted dependent binders, it can recover a constructor’s type parameters from the declared type of a later argument. For example, the tail in `AssocList.cons k v l` supplies both the domain of `k` and the family applied to `k` for the type of `v`. The frontend can open a temporary telescope to infer the domain of a free variable in an equality. In `xs.min? = some x` the left side determines the result type of `some`. The domain inferred for `x` must be independent of the temporary locals because the implicit binder will precede them. It also collects undeclared universe parameters from signatures. Free names in the proof or term body cannot create new parameters.

## Binary module output

In Lean's GMP format a compacted integer has a 24-byte header and
64-bit limbs. The header's size field holds the low 16 bits of the
total byte count. [Compact](lib/compact.ml) bounds the full capacity
against the mapped region, checks the signed count of used limbs and
verifies the pointer before reading any limbs. [Compact_write](lib/compact_write.ml)
uses the same size calculation. The ordinary constructor size check
is unchanged. The [region test](test/data/ir/Probe/Region.lean)
exchanges wide signed values with stock Lean in both directions.
The type of the field determines whether the sign is legal.
`Compact.nat_field` reads all 63 bits of a scalar or checks the sign
of a heap integer. The full store, named imports and persistent
extensions all use it for natural numbers.

[Olean_write](lib/olean_write.ml) collects local declarations in source order, including generated eliminators, projections and flat constructors. Module names are relative to the source root. Each file retains its direct imports. Each declaration carries the leading binder names available during elaboration, including generalized section parameters and remaining parameters of partial applications. The writer uses the same metadata as callers in other source files. Renaming a binder invalidates cached callers even if the nameless kernel term is unchanged.

A work queue spans all local modules, with a fixed grain of 32 declarations. Each worker encodes objects in child-first order with private caches for names, levels, terms and constructor records. [Olean_encode](lib/olean_encode.ml) reconstructs Lean's cached hashes, depths, universe flags and loose variable ranges. [Compact_write](lib/compact_write.ml) records the locations of pointer fields separately from tagged scalar and raw payload words. A prefix sum assigns each chunk an origin after the 96-byte file header. Workers add that origin to pointer fields in disjoint buffers. The final per-file task writes the chunks in order followed by the name and constant arrays, imports and persistent extensions. This process targets little-endian v2 regions with GMP naturals.

Lean 4.37 imports a module's global instances and simp lemmas only through a summary stored beside their entries (`instanceExtension.moduleSummary`, `simpExtension.moduleSummary`); a module without one contributes none. [Discr_summary](lib/discr_summary.ml) builds the summary's discrimination tree roots as `DiscrTree.moduleRootsOf` does, node for node, and sorts the owned entries as `ImportedDeclKeyedMap.sortOwned` does. The entry and its summary share one encoded key array.

[Recursor](lib/recursor.ml) also constructs `recOn` and `casesOn` as regular definitions for native inductives where supported. Usually `recOn` reorders the arguments of the primitive recursor. Their telescopes retain instance parameters, as do generated constructors and projections. `casesOn` supplies methods that discard induction hypotheses. For a mutual block the other motives can use a unit type. For a nonrecursive proposition with one constructor, no indices and large elimination, every field is a proof. Here `casesOn` applies the minor premise to projections of the major premise, so an opaque proof need not reduce to a constructor. Proof irrelevance identifies the reconstructed proof with the original. In this case `recOn` is an alias for `casesOn`. The kernel checks these definitions. Auxiliary recursor registrations and reducibility metadata allow downstream Lean pattern matching.

[Auxiliary construction](lib/no_confusion.ml) uses the exported environment for public inductives in a module. Private inductives use the file’s full environment. Each incremental cache entry for an inductive records which helpers were available. This catches changes to import visibility even when the declarations visible inside the file stay the same.

With `genCtorIdx` disabled, the parser and scheduler leave the index and related eliminator names available for user definitions. `injection` and `contradiction` can read a user-defined index in a later layer than the family. The scheduler accounts for that implicit dependency using the same suffix lookup as field notation. The compiler still reserves the maximum number of source positions before resolving scopes so term identifiers remain deterministic.

[Constructor eliminators](lib/ctor_elim.ml) reuse each worker’s open recursor telescope. For multiple constructors a balanced `Nat.ble` lookup selects the minor premise type in logarithmic depth. `PULift` puts these types in one universe. Transport along a tag equality selects the appropriate method. The writer registers the auxiliary recursors, sparse cases and `elab_as_elim` tags for downstream Lean clients.

[NoConfusion](lib/no_confusion.ml) compares constructor fields before specializing parameters. It skips proofs, uses `HEq` for fields whose types differ and transports the reflexive case with `Eq.ndrec`. Each transport abstracts only the remaining dependent arguments and equalities. An enum can use `noConfusionEnum` directly. For more than two constructors, the specialized eliminators avoid generating a quadratic matrix of cases when the requisite prelude definitions are available. The writer exports `Lean.noConfusionExt` entries for both the family and per-constructor definitions. Native `injection` builds ordinary applications of those lemmas. The kernel checks every generated definition and proof.

Long applications in [Type_checker](lib/type_checker.ml) instantiate each pending domain from the arguments checked so far. They instantiate the remaining result once at the end, or when the checker must unfold a type to expose another binder. A job-local table retains the last universe specialization of each body, keyed by term identity and checked against both the binder names and actual universes.

A `module` source produces two declaration sets. The public root omits private names and uses axiom-shaped entries for hidden bodies. The server part shares public arrays, and the private part contains full declarations. [Axioms](lib/axioms.ml) propagates actual axiom dependencies over the reverse declaration graph, including cycles. The writer records these dependencies and the original constant kinds so downstream Lean clients can distinguish hidden bodies from genuine assumptions. The interpreter reads code in the `.ir` companion. The `.ir.sig` file is an empty placeholder. Publication uses separate renames for these parts and the public root.

The parser evaluates built-in priority names and arithmetic for instance declarations and simp attributes. Addition and saturating subtraction associate to the left. Intermediate values use arbitrary precision. Only the final value must fit the compact reader. The command carries the priority into both local instance registration and module emission. Readback verifies it alongside synthesis order. The stock test option `--names-instances` compares private and public instance entries as well as name registrations.

The extension writer sorts lookup tables by Lean's `Name.quickLt`. The instance index encodes the class and rigid inductive type heads, using wildcard keys for other arguments. The writer stores the computed order of prerequisites and uses the default priority for source instances. It also records the positions of output parameters and output-only universes, and marks abbreviations reducible. The [client tests](test/module_writer.py) ask Lean for the axiom dependencies of three theorems and the generated `LawfulBEq` tree instance. They also exercise namespace opening, record literals, projections, recursive instance search, overriding an imported instance, named arguments, arbitrary-precision naturals and mixed binary builds.

For simplification the writer stores a path with the head and arity, nested rigid data applications and literals. Implicit parameters, proofs and unknown heads use wildcards. Lean checks the retrieved candidate against the full theorem. The writer leaves the reflexivity optimization flags unset and emits `toUnfold` for definitions without generating equation lists. [Cross-import tests](test/simp.py) check all four combinations of producer and consumer for priority ties, ordered commutativity, a private rule, a locally erased rule and nested keys with both small and large numerals. They also compare the complete output directories on one and eight domains.

[Modules](bin/modules.ml) stages files on the destination filesystem. The binary reader checks the imports and selected registrations per file. Workers independently decode declaration chunks and compare types, bodies, binders and recursor rules with the checked environment. The optional [Lean bridge](bridge/Replay.lean) reconstructs expression and universe caches with Lean constructors, replays the staged declarations against each module's own imports and imports the entry module. The ordinary Lean frontend also checks the source separately. These checks leave equivalence of source elaboration and the full binary format unproved.

Lean resolves a package from a single search root. When rebuilding a module inside an installed package, the oracle links individual binary dependencies into the temporary staging directory. The verifier loads from the pinned toolchain before selecting that directory. It keeps import regions mapped until exit because Lean 4.36 can cache names pointing into those regions. This increases peak memory use for large projects. The writer publishes only the generated files.

## Lean interpreter code

With `build --ir NAME`, [Lean_ir](lib/lean_ir.ml) starts with the selected local definitions. It lowers each dependency frontier in parallel and follows only the local references surviving erasure. Once arities are known, independent jobs generate functions and private helpers. Helper names use counters scoped to the enclosing definition. Each declaration chunk includes the corresponding IR, and the writer collects the helper names in `extraConstNames`.

The backend passes tagged objects, with erased arguments occupying their original positions. Lambdas capture the local variables they use. Partial applications of constructors and borrowing functions use owned wrappers. Natural folds and course-of-values recursion use tail calls. Direct eliminators project the fields requested by the checked rules and skip unused induction hypotheses. More complex rules can use the ordinary lowering pass, which preserves delayed recursive calls under lambdas. This matters for the function field in [InfShape](examples/Equations.lean).

The interpreter constructs `Lean.Name` with Lean’s runtime overrides so that each nonempty name has its cached hash. Case analysis reads the prefix and final component from the object fields. Character operations and comparisons use boxed entry points. Packed character fields in custom records remain unsupported.

The interpreter represents `Array` as a dedicated object, even though the logical constructor stores one list. The layout pass excludes it from single-field unwrapping. Construction calls Init's `Array.mk`. Projection and elimination by `Array.rec` both convert the owned object with `Array.toList` before exposing the list. The [interpreter tests](test/ir.py) run the same client against both producers' modules, including records holding arrays, array patterns and a custom `GetElem` instance.

[Lean_abi](lib/lean_abi.ml) scans imported IR declarations in parallel for compatible parameter and result types and borrowed argument positions. For the bundled prelude the backend uses pinned signatures for supported operations. Lean 4.37 compiles no code for a constant that a `@[csimp]` theorem replaces, so calls go to the replacement read from `Lean.Compiler.CSimp.ext`. Some imported projections have no IR after optimization. Leanox recognizes simple projections from the checked lambda body. [Lean_layout](lib/lean_layout.ml) reconstructs a subset of Lean's monomorphic types and field layouts. It handles unwrapped one-field records, small enumerations, object fields and natural indices. For a type constructor parameter between non-propositional sorts, the parameter is erased and its applications become `lcAny`. Natural number parameters retain their `Nat` type in the monomorphic constructor signature without adding a stored field. For a parameter such as `[Key β]`, the backend can use the type of the single field of a local class applied to type variables. The interpreter tests compare constructor type hashes for `DependentOutputs.ReadKey`, `Methods.Transform` and `Anonymous.Offset` against Lean and check the field representations of the first two. It omits unsupported layouts and rejects local entry signatures that require them. [Lean_ir_encode](lib/lean_ir_encode.ml) writes `Lean.IR.declMapExt`, impure signatures and constructor metadata in the pinned Lean representation (4.37).

A backward pass computes live variables and adds reference operations. It retains a value before a consuming use if another argument borrows it in the same call. A projection result must take a reference before its parent can be released. A cached global also requires a fresh reference on each read. Each branch releases any incoming values it does not need. A separate forward check tracks the reference count for each variable and requires all paths to return with no references outstanding. [Ownership.lean](proofs/Ownership.lean) models linear sequences of borrows and transfers for one variable. Correctness of calling conventions, branch generation, memory management and erasure remains an assumption.

Staging includes reading the function signatures back. With `--oracle`, the bridge also runs Lean's `IR.checkDecls` against each file's imports. [Client tests](test/ir.py) compare standard Lean execution with the same clients using Leanox-built dependencies, exercise both producers of a binary library, check serial and parallel bytes, and check that failed builds preserve the previous output.

## Native project builds

[Project](lib/project.ml) discovers source imports in breadth-first batches, using the domain budget across files or across commands in a single file. A depth-first traversal in import order assigns each module a stable index and detects cycles. Before elaboration, the coordinator reserves positions for all commands, projections and flat constructors. The global command index determines the offset for each arena's term ids.

[Native](lib/native.ml) tracks outstanding imports per module. As soon as the dependencies are complete, a module can reuse the immutable name, record and instance maps of its first import when their implicit preludes agree. It merges only previously unseen modules reachable through its remaining imports in depth-first order. Every ready module contributes one declaration layer to the next parallel batch. Consecutive families with the same ordered list of deriving clauses share a layer if all their dependencies are ready at its start. Each following layer derives one class across the group. The instances have distinct inductive targets. The dependency scan distinguishes dots written by the user from namespace prefixes added during resolution. A bare `Tree` in namespace `B` can refer to `B.Tree` or `Tree`. It does not cause a dependency on a method called `A.Tree`. Dotted calls still track matching methods. A reference to an earlier family in the group starts a new group, and ordinary instance declarations still act as barriers. A module with no declarations can immediately release its dependents. Generated terms undergo a dependency check against the source environment before publication. This also checks constants inserted by syntax such as equality. The final export places binaries first and follows source order within each local module. Long dependency chains and uneven layer sizes can leave workers idle. There is no persistent build cache.

The source scheduler tracks layers for both readers and writers of the simp index. Independent registrations can share a layer. Ordinary `simp` sees all earlier registrations, and subsequent registrations wait for earlier readers. `simp only` has ordinary dependencies on its named rules. It does not need the default index. The coordinator publishes each batch in source order, preserving priority ties.

[Scope](lib/scope.ml) shares name candidates between dependency analysis and elaboration. [Section](lib/section.ml) builds immutable lists of typed locals. Each variable command depends on its predecessor in that scope. Workers extend the enclosing local numbering independently. An inferred universe can occur only in a section variable's type. Workers collect these levels in binder order before adding signature levels and drop unused parameters when closing the declaration. Turning off `autoImplicit` leaves those variables usable without introducing new level names. Definitions collect free locals from both value and type, following dependencies through binder types. Theorems restrict the proof context to the statement's dependencies, explicitly included variables and applicable local instances. Only closed declarations enter the kernel. The oracle suite compares selected section types, binder metadata and universe parameters with standard Lean.

### Inline documentation

With `doc.verso` enabled, [Verso](lib/verso.ml) parses inline Lean
terms for dependency discovery and checks them after the declaration
has been added, including on an incremental cache hit. Each example
gets a fresh checker. It opens the declaration's checked type in
parameter order, instantiating each dependent domain with the preceding
locals. The labels on the signature supply the names. Instance and
function binders keep their elaboration metadata. A local can then
serve as a receiver in ordinary dot notation. A name introduced only
in the body of an explicitly typed definition stays out of scope.

### Name resolution

[Parser.scoped](lib/parser.ml) processes namespace directives in source order before scheduling. Plain opens carry their exclusions. Explicit selections and renames record a source name and its canonical target, so `open Engine renaming Choice → Pick` also resolves `Pick.first`. A renamed name can refer to a protected declaration. An atomic lookup through a plain open skips it. A closer namespace takes priority over the root and its overloads. Nested `in` directives restore the preceding lexical scope after the target command.

Local exports live in a persistent map attached to each command. [Scope.rank](lib/scope.ml) follows the same target names as the elaborator. A use of an exported name waits for its definition. Independent exports introduce no extra scheduling barrier. An earlier declaration cannot pick up a future alias when jobs run out of order. The completed module publishes aliases to importers and serializes them in `Lean.aliasExtension`. The public view includes only targets present in the exported environment. The writer also records protected names in `Lean.protectedExt`, including generated `recOn` definitions.

## Incremental builds

[Incremental](lib/incremental.ml) implements a resident session following the keyed reads design in [slean's incremental plan](https://github.com/vjeux/slean/blob/b88a41db64449c185dfcbd6ad9344b8466340dfc/INCREMENTAL.md). It retains exact source bytes, parsed syntax, elaboration outputs and successful kernel checks. The session fixes the entry point, root, axiom policy and fuel. Changing the bytes of a replacement prelude invalidates the whole snapshot. For binary inputs this includes the ordered roots, search results and bytes of all transitive module parts. On every request the server resolves previous imports and compares the full bytes in parallel. It can skip decoding when they agree. [The cache regression](test/olean_cache.py) edits only the private part of an indirect import and checks that evaluation changes. Every request rediscovers the import graph, checking canonical paths and contents in parallel. An unchanged graph and unchanged bytes permit a full hit. A changed file is lexed and parsed again. Scope resolution, scheduling, duplicate detection, instance publication and axiom checks run again on a changed build.

A command is keyed by source path and declared name, with a command index for `variable`. Reuse requires equal syntax including lexical scope, the same local context and matching environment reads. The syntax comparison ignores the absolute source line. The coordinator relocates the resulting declarations and projections by a common offset. New arenas use disjoint progressions starting above the previous high-water mark for term ids, even after an insertion or deletion changes the stride. The coordinator publishes a new snapshot only after all checks and optional reference validation succeed.

[Reads](lib/reads.ml) records constant lookups and per-head simplifier trees including misses, ordered instance candidates, class membership, record fields and parent metadata. Workers have private tables, and record the external environment at the start of the command. Relative visibility must be unchanged for every recorded binding. The kernel checks a separate read set for each declaration, including dependencies reached by reduction. It also compares membership in the required primitive set. The declaration being checked must retain its exact type and body. Consumers of a theorem can reuse its type when only the proof changes. Ordinary definitions can stop invalidation after re-elaboration when their local expression graphs agree bijectively and all externally shared nodes retain identity.

Each source command interns terms in its own table while allocating positive ids in its assigned stride. A variable group can reuse local numbers on retry, so it allocates directly. When only a theorem proof or its `simp` attribute changes, the worker seeds its table with the previous statement’s own terms. The cache retains their original allocation range across successive edits. This preserves sharing between the statement and proof without interning imported terms. The worker elaborates the statement again. An ordinary `simp` that consulted the changed tree must run again. An explicit `simp only` using that theorem can reuse its proof when the statement is unchanged.

The implementation depends on every environment read inside a cached computation going through the tracked accessors in `lib/env.ml`. Add new kinds of reads there before using them in cached jobs. The [proof](proofs/Incremental.lean) concerns a model with complete read tracking. It cannot prove that every read by the implementation is tracked. [Edit tests](test/incremental_test.ml) compare exports byte for byte with clean builds, check failures against fresh checks and exercise changes to implicit dependencies, namespace misses, inductive metadata, sections, source order, proofs and preludes. Certificates are private to the process. The CLI never reads serialized certificates from users.

## Computational shortcuts

Input terms have positive ids. A declaration's temporary terms have negative ids and are interned by immediate children. Cached loose-variable bounds, maximum local ids and universe flags allow substitution to skip subgraphs. Beta reduction consumes several arguments in one pass. Definitional equality tries to align heads using reducibility hints and projections before reducing both sides. Speculation has a separate limit so that an ignored argument cannot consume the entire budget of a normal check. A memo table records comparisons that finished.

[Pair_memo](lib/pair_memo.ml) stores two integer coordinates directly
in each bucket. Substitution keys by term id and binder depth, since
the same subterm may need different replacements under a lambda.
Conversion keys by the ordered pair of term ids. Each rewrite owns its
table, including a nested rewrite from an open substitution. Equality
results live only for the owning checker. The unboxed key and nullable
result avoid allocating a pair or wrapping a hit. Resizing preserves
every entry, so sharing in the input DAG also bounds the traversal.

## Primitive validation

For a symbolic natural number plus a positive literal, the substitution
checker exposes a single successor and leaves the smaller addition in
its argument. Addition by zero returns the base in weak head normal
form. These are the computation rules of the pinned Nat.add definition.
They avoid forcing an entire chain of successors to inspect the head.

During conversion, the checker can unfold ordinary definitions on
either side to expose a common head. It keeps the binary operations in
`Primitive` intact at this step. In particular, `Nat.Internal.Linear.Expr.denote`
can unfold to `Nat.add` so congruence can compare shared operands before
weak head reduction forces a large symbolic subtraction.

The kernel can unfold a definition on symbolic arguments and run a native operation on literals. A type signature alone cannot establish that those two paths agree. In [altered-add.ndjson](test/data/altered-add.ndjson), `Nat.add` has the usual type but returns the first argument. The literal rule gives `Nat.add 0 1 = 1`. Unfolding on a variable gives `∀ x, Nat.add 0 x = 0`. Substitution then gives `0 = 1`. Both Lean 4.36.0 export replay executables accepted this synthetic stream in local testing. Leanox reports a body mismatch at `Nat.add`. This test concerns a replacement prelude supplied by an export. It does not show that a source file importing standard `Init` can redefine addition.

[Primitive](lib/primitive.ml) identifies reserved operations and runtime data representations present in the input. It follows dependencies of the corresponding **reference** declarations, visiting each shared subterm once. Parallel declaration jobs compare signatures, definition and opaque bodies, and inductive shapes without calling conversion. They ignore binder names, declaration hints and universe parameter spelling. Theorems still require proofs checked against their types. An axiom of
the reference type is accepted under any reference kind: Lean's
elaborator adds a definition or theorem as such an axiom before the
real one (`addAsAxioms`), and the reference declaration is a model of
it, so native arithmetic on the name stays consistent. Recursor reconstruction separately checks the computation rules. This policy is intentionally tied to a particular version of `Init` and can reject equivalent implementations. An auxiliary-definition test replaces `Nat.add._f` with a well-typed constant function while keeping `Nat.add` unchanged.

The reference is generated by `sh tools/primitives.sh > lib/primitives.ndjson`, that of Lean 4.38 as the script says. There is one for each older release from 4.34 whose definitions differ (4.35's are those of 4.36). An export says only its format, which releases share, so it may match any reference, but one of them throughout. Its 941 declarations include `propext` in the bitwise dependency closure. They are comparison data only. They never enter the environment under check or provide missing declarations. The bundled source prelude still has zero axioms. The oracle tests regenerate the reference and check the bytes against the pinned toolchain.

The build compiles the reader and term store into `leanox_core`. [freeze.ml](tools/freeze.ml) reads the two repository snapshots and packs their immutable graphs with OCaml sharing preserved. Only build-generated, embedded bytes ever go to `Marshal.from_string`, and the store and link caches' own tables (`Marshal.from_bytes`, after their hashes and their writer's identity check out). External inputs use the NDJSON or compacted region reader. Native kernel checking still runs on the full input including its prelude.

The arithmetic registry controls both kernel dispatch and generated direct calls. [Natural](lib/natural.ml) is also embedded in the generated program. Its resource budget is 8,000,000 bits; the kernel's own arithmetic ([Kernel_nat](lib/kernel_nat.ml)) has Lean's limit instead, `LEAN_NAT_MAX_SIZE`, 128 MB. Powers use a conservative size estimate and require the exponent to fit an unsigned 32-bit integer. Right shifts and left shifts of zero avoid narrowing huge counts. Budget exhaustion is inconclusive. The native arithmetic implementation and correspondence to the pinned definitions remain trusted.

## Inductive types

For a single family with no result annotation, the native elaborator initially uses `Type` and checks the field types with their dependencies intact. A single constructor with a nonempty list of proof fields and no recursive occurrences can give a proposition. Otherwise the result is at least `Type` and covers the maximum field universe. When that level changes, the elaborator rebuilds both the family and its constructors before recursor generation. [Universes.lean](examples/Universes.lean) checks inferred types against explicit universe bounds. Mutual families with polymorphic results still require annotations.

The reader checks the sets of family names and recursors before publishing the block. Type and constructor checks have separate visibility rules. The primary recursor job opens the constructors, checking field universe bounds and uniform parameters. It tracks higher-order recursive arguments and discovers extra nested families in order, specializing their parameters directly. The type of a nested family may not mention the block, and its container must use itself at its own parameters, which bounds the families even when the container is refused at its own declaration. It builds motives, minor premises, induction hypotheses and computation rules, closing each telescope in a single pass. It compares the resulting signatures, flags and rule terms structurally. Each recursor job also type-checks its rules. This catches a forged rule that type-checks but calls itself on the unchanged major argument.

The native elaborator calls the same generator for `inductive` and `mutual` blocks. Tests compare the types and rule bodies of nine generated eliminators with a Lean 4.36.0 fixture. Lean's own checker independently replays the native exports.

For single-constructor families, projection inference consumes parameters separately from indices. It skips an earlier field if the remainder of the constructor type is independent of that field. A projection from a proposition can return only a proof, and all preceding projections needed to compute its type must also be valid. The tutorial suite checks both the permitted and forbidden cases.

[Derive](lib/derive.ml) generates an auxiliary default value and a dictionary for `deriving Inhabited`. It first looks for a constructor that works without extra assumptions. A second pass offers local dictionaries for type parameters, drops unused dictionaries and binds each remaining one after its parameter in the instance signature. Structure fields with explicit defaults use the same resolver as literals.

The scheduler runs `deriving DecidableEq` after the family it consumes.
For enumerations, [Enum_eq](lib/enum_eq.ml) builds a balanced inverse of
`ctorIdx` using the same [lookup table](lib/nat_table.ml) as constructor
elimination. The final leaf also handles larger indices. Each branch of
`ofNat_ctorIdx` proves the round trip by reflexivity. Equal indices imply
equal values by applying the inverse, and unequal indices rule out equal
values by congruence. The emitted decision compares two natural numbers.
There is one proof branch per constructor and no matrix of constructor
pairs.

For dense enum matches in instance fields, [Enum_match](lib/enum_match.ml)
abstracts the checked split over its motive and one delayed branch per
constructor. The matcher takes a universe parameter and forces each
branch with `Unit.unit` inside `casesOn`. During elaboration a local
placeholder has the specialized type at the use site. Resolution replaces
it with the matcher constant before kernel checking. The parser reserves
names in source order, so retries during inference reuse the same name.

The general decision procedure uses primitive recursion on the left operand and `casesOn` on the right. A constructor tag mismatch yields a contradiction by transporting `True` to `False`. Equal tags require field comparisons, with induction hypotheses supplying recursive decisions. A failed comparison projects a proposed equality to the field that differs. Successful comparisons give a chain of congruence proofs. The writer indexes the instance under `Decidable (Eq T _ _)` after expansion of `DecidableEq T`. During IR generation, the checked `Decidable.isTrue` and `Decidable.isFalse` wrappers become Boolean constants after proof erasure.

[Derive_beq](lib/derive_beq.ml) builds the auxiliary comparison function and its `BEq` dictionary. It recurses over the left operand and inspects the constructor of the right. Different tags return false. The matching branch uses a right-associated `Bool.and` of field comparisons, skips proof fields and uses induction hypotheses for direct recursive fields. For enumerations with at least two constructors, a shared tag function and `Nat.beq` keep the comparison linear in the number of constructors. The soundness proof still considers pairs of constructors.

The next two derivation layers build theorems for the selected dictionary. `ReflBEq` combines field proofs by congruence and transitivity. `LawfulBEq` splits a successful conjunction with `Bool.rec`, rules out mismatched constructors with `Bool.false_ne_true` and rebuilds an equality of constructors from the field equalities. The generated proof uses no propositional extensionality. [BooleanEquality](proofs/BooleanEquality.lean) exercises this construction with two independent universes.

[Derive_unary](lib/derive_unary.ml) builds a recursor with result `Nat → Std.Format` for `Repr` or `UInt64` for `Hashable`. The method binds the family parameters and indices implicitly, followed by the required instances. Each directly recursive field contributes its own induction hypothesis at its own indices. The generated functions and dictionaries pass ordinary type checking. The export keeps the dictionary body visible and hides the auxiliary function body in the public part of a modular file.

The parser retains the binder kinds of constructor fields. The printer includes explicit arguments at application precedence 1024 and prints a placeholder for a proof or explicit type. Records use field labels and calculate indentation in Unicode scalar values. Hashing starts at the constructor index and folds `mixHash` over all fields, including implicit indices. The examples in [Representation.lean](proofs/Representation.lean) prove constructor equations by reduction without evaluating the opaque hash operation.

## Local recursive definitions

[Parser](lib/parser.ml) translates a trailing `where` block to the same syntax as `let rec`, inside the enclosing parameter binders. It collects the nested names before scheduling so that a later command using `f.go` waits for `f`. Each command reserves disjoint declaration positions for its helpers and parent. Helpers from different commands use different term arenas. Edits invalidate the enclosing command and any cached readers of the changed declarations.

[Local_rec](lib/local_rec.ml) orders siblings by their references, accounting for shadowing by parameters, local bindings and patterns. A recursive self-reference must decrease as in the top-level matcher. A direct call in a known result context can supply missing equation parameter types. For an empty list, the type may come from a branch passing its variable to a local function, including through a method that preserves the receiver type. The kernel checks the resulting applications and all branches.

After elaborating a helper, Leanox follows free variables in its value and type, including dependencies in the types of captures. It closes these variables in introduction order, retaining implicit and instance binders. Until elaboration finishes, callers use a fresh local head applied to the captured arguments. Ordinary abstraction therefore also binds occurrences hidden inside sibling calls. Leanox then replaces the temporary heads by constants with the selected universe parameters, checks that no locals escape, and publishes the helpers ahead of their parent. The kernel checks each generated declaration against its own prefix.

A non-exposed public definition in a Lean module has private helpers. The private module part carries the implementations. A normal importer sees only the parent's signature. A helper of an exposed public definition remains visible. [Visibility tests](test/visibility.py) exercise ordinary imports and `import all` with both producers.

For an exposed public data definition or instance, the parser reserves names for nested `by` proofs before elaboration runs in parallel. The elaborator abstracts captured variables and checks the resulting auxiliary theorem. The public interface includes its type. The proof term and any private lemmas it uses stay in the implementation. An `import all` can select safe private declarations without selecting unrelated partial compiler workers. Selecting a partial worker explicitly or needing it as a dependency still fails.

[Wrap_instance](lib/wrap_instance.ml) handles `inferInstanceAs` for
`Decidable` when source and target propositions are definitionally equal.
It opens the selected definition once. If that exposes `Decidable.intro`,
it keeps the Boolean computation, substitutes the target proposition and
uses the nested proof mechanism for the reflection proof in an exposed
instance field. Otherwise it keeps the selected dictionary. The kernel
checks the reconstructed term and each auxiliary theorem. This does
not yet implement general class wrapping, parent reuse or the full
instance transparency policy.

## Equations and tactics

The lexer preserves escaped components in quoted names until elaboration. Raw quotations use the given components directly. Resolved quotations search for globals, recording each lookup for incremental invalidation. Imported unsafe names available for quotation have a separate index. This allows a quotation such as ``` ``lcCast ``` without accepting the unchecked constant as a term. Short all-string names use `Lean.Name.mkStr1` through `mkStr8`. Longer names and numeric components use the ordinary constructors.

Quoted patterns expand into name constructors. String and character patterns split the rows by decidable equality with each distinct literal. Specialization keeps the original order of matching rows, including variable rows. The default case contains only variable rows and must cover the remaining inputs.

A match on a family with several recursor motives uses its checked `casesOn` definition. Leanox applies the major premise before the branch functions, takes their expected types from that partial application and checks each branch. Induction with several motives is still explicit. The [inductive examples](examples/Inductive.lean) cover a pair of mutually defined step types and a nested container.

[Match_pattern](lib/match_pattern.ml) opens the tagged definition’s telescope and infers implicit arguments and universes from the scrutinee type. It reduces the application on fresh locals, then replaces each local by its original pattern exactly once. The ordinary matrix compiler processes the resulting constructor and literal tree. The scheduler includes pattern heads in the dependency graph. Incremental readers record both tag hits and misses. Leanox preserves the `Lean.matchPatternAttr` extension separately for private and public module views.

[ReplayExport](bridge/ReplayExport.lean) is a separate diagnostic for a scheduling issue in Lean 4.36’s export checker. Lean’s `getUsedConstantsAsSet` sees explicit constants in proof terms. The kernel also uses `Char.ofNat` and `String.ofList` when reducing string literals. The diagnostic partitions the supplied declaration map into the transitive closure of those two names and the remaining entries. It replays both groups in a fresh Lean kernel environment and checks the quotient declarations. The [regression test](test/replay_export.py) also requires the kernel to reject a substituted proof.

The match compiler specializes rows of patterns in source order. An all-variable column binds names without splitting. A constructor column creates a branch for each constructor and prepends field patterns to the remaining columns. The return motive abstracts the scrutinee and variable indices. When generalization is enabled, the matcher walks the local telescope in creation order, adding any variable whose type depends on a target or on an earlier addition. This includes fields in later columns of the pattern matrix. Branches receive those variables again with specialized types. Let bindings and instance parameters stay fixed. For structural recursion it also quantifies independent parameters so an accumulator can change. A recursive reference becomes an application of an induction hypothesis. Nested natural patterns can use the `Nat.below` history supplied by `Nat.brecOn`. The compiled declaration has no reference to its own name. Missing and unused alternatives are errors.

[Structural_helpers](lib/structural_helpers.ml) reuses the recursor and its minor premises for a direct fold over a non-indexed inductive family. It opens the constructor fields and induction hypotheses from the recursor telescope. For a function-valued motive, the minor premise ends at the motive application. Inferring the premise from the branch would mistake trailing function parameters for induction hypotheses. The generator strips trailing applications only when each argument is the corresponding lambda variable and is absent from the function. The `_f` step gets each recursive result from the first projection of its entry in the right-associated `below` product. The `_sunfold` step substitutes a call of the original function on the corresponding field. Both go through the kernel. The original definition still computes by its primitive recursor.

[Ctor_runtime](lib/ctor_runtime.ml) derives the unsafe implementation of
a constructor tag from its checked signature. Opening the telescope
preserves the family parameters and indices in the type passed to
`getObjTagNat`. Single-constructor types can be unboxed and runtime
builtins have special layouts, so neither gets this helper. The module
writer records `ctorIdx._impl` as protected and always inline in both
views when the tag is exported. The helper exists only in the serialized
image. It is excluded from logical axiom traversal and from compilation
roots. The safe tag still reduces through `casesOn` or a constant zero.
This implements declaration export only. Runtime dispatch through
Lean's `implemented_by` attribute remains separate.

The module writer makes a runtime counterpart of `_sunfold` by redirecting recursive calls to `_unsafe_rec`. Only the serialized module contains this function. Its full definition has partial safety and the signature of a hidden body has unsafe safety. Readback verifies those tags. A native test checks that the logical environment excludes the runtime name and that evaluating the original, its unfolding and a `Nat.brecOn` application of the generated step gives the same result.

A pattern such as `[x]` before `x :: xs` splits the tail a second time. In later rows the matcher associates the recursive hypothesis with the reconstructed constructor. A dependent result may require generalizing the hypothesis across the split. For a constant result type the original hypothesis works directly. Passing an unused recursive result as an argument would force the compiled program to traverse the entire input, even for a test like `isSmall` on `2^64`.

`induction` exposes the induction hypotheses in the branch telescope. `cases` exposes the constructor fields. `rw` matches an equality against a subterm and builds a transport using `Eq.rec`. All generated terms pass through ordinary kernel checking. For a bare polymorphic rewrite lemma, the matcher infers universes and telescope arguments from a candidate occurrence and verifies the specialized equality before using it.

The `rcases` tactic uses the same match compiler for single-constructor values. It treats names as bindings and groups surplus names into a pattern for the last field. Each `rfl` pattern must identify an equality with an independent variable on one side. The substitution tactic abstracts dependent hypotheses in creation order, binds the equality proof in the motive of `Eq.rec` and reintroduces the hypotheses at their specialized types.

[Equation](lib/equation.ml) exposes the constructor equations of a compiled definition with beta and recursor reduction. The simplifier follows compiled `match_N` and `casesOn` wrappers when a visible constructor selects a branch. It preserves surrounding function heads for later rewrite matching. Before transporting a rewrite it checks whether abstracting the selected subterm would invalidate a dependent argument. When the replacement is definitionally equal, conversion can avoid that transport. Inside a lambda or universal quantifier, the simplifier introduces a fresh local. It lifts rewrites through nondependent contexts with `congrArg`, then closes the proof with `funext` or `forall_congr`. The kernel checks the lifted equality before transport. [Tactic](lib/tactic.ml) uses this operation for a subset of `rw` and `simp`. Rewriting a hypothesis transports its proof forward. Rewriting the target transports the proof of the simplified goal back to the original target. Both paths construct ordinary proof terms. [Kernel.lean](proofs/Kernel.lean) also exercises grouping induction branches, generalizing dependent hypotheses and eliminating nested disjunctions.

The parser records either a positional list of scripts or one script for each new goal. `<;>` and `all_goals` reuse the latter in the context of each proof hole or case. For `cases` and `induction` the matcher supplies specialized hypotheses and constructor fields before the script runs. [Branches.lean](proofs/Branches.lean) checks nested splits, empty inductives and induction with the local induction hypothesis.

`simpa using` transports the supplied proof forward and the goal backward through simplification. `simp_all` repeats simplification of nondependent hypotheses. An explicit reverse rewrite disables its indexed forward rule for that call. Imported simplification attributes can refer to internal theorems. The importer includes these proofs in the checked dependency graph. Rewriting with an equivalence requires `propext` in scope.

[Simp_index](lib/simp_index.ml) stores an immutable discrimination tree for each head. A wildcard consumes one whole argument. Exact edges distinguish nested heads, arities, literals, projections and arrows. Search considers registered arities up to the number of supplied arguments. For a prefix match, the trailing arguments stay in the motive of the equality transport. Search can follow abbreviations while retaining the original term in the proof. Candidates from different paths in a bucket are ordered by priority and registration order. The simplifier tries explicit and built-in rules, then visits indexed pre-rules, arguments, projections on visible constructors and indexed post-rules. It can reject a candidate by its head, arity or literal arguments before trying conversion. A syntactic order orients permutative rules, so commutativity need not oscillate. Search continues past a match that would increase the term. A limit of 256 rewrites bounds a call in addition to the declaration fuel budget.

Partial rewrite applications retain the positions of supplied arguments, including named implicit arguments. A higher-order pattern such as `p x` can determine a predicate by abstracting distinct bound variables in dependency order. The solution must contain no other local from the opened binders. For literal natural number comparisons, the simplifier applies the selected decision procedure and proves the Boolean result by reflexivity before rewriting the proposition.

A stored simplification path can have a different head from the theorem’s left side. For instance, Lean indexes `ne_eq` under `Not` after reducing `Ne`. The importer registers an additional path under the written head. Both paths require the original checked proof. When a parameter is still missing, the matcher can look through abbreviations on either side, such as `List.toArray` and `Array.mk`.

For a conditional equality, the matcher can infer a missing variable from a premise such as `f x = some y` when `f x` reduces to a constructor application. Each premise needs a reflexivity proof or a matching hypothesis. The final theorem application is type-checked. Rewriting uses `Eq.rec` and reversing a rule uses `Eq.symm`. The [simplification proofs](proofs/Simplification.lean) can be replayed without a simplifier.

The parser groups bullet scripts by indentation. `refine` elaborates a skeleton against the target and checks each `?_` with the corresponding script under its local context. `apply` opens the head's telescope, collects constraints from the conclusion and supplied arguments, and turns undetermined explicit arguments into goals. `constructor`, `left` and `right` select a constructor and use the same machinery. `by_cases` uses the current decision procedure. `split` finds a conditional with no loose bound variables and transports each branch using the appropriate `ite` or `dite` equality. `unfold` expands a single definition one layer at a time. Unresolved goals and extra scripts fail. These operations construct ordinary terms without adding trusted kernel rules. The matcher is first-order and does not implement general Lean metavariables or the full tactic language.

## Applications, structures and classes

Unconstrained numerals default to `Nat`. With an expected type, elaboration searches for the corresponding `OfNat` instance. The compiler replaces a closed natural numeral with its raw value only after checking conversion with the selected instance. Prefix negation uses `Neg.neg` and bit-vector literals such as `1#_` use `BitVec.ofNat` with a width inferred from the expected type. Namespace lookup for a dot application can try an intermediate type alias before reducing to its underlying type.

Implicit binders in a section's `variable` command can take their types
from later binders in that command. The same domain reconstruction
handles omitted callback types under arrows. For example, the type
of a pair can fix both inputs of the function applied to its members.
When reconstructing a domain, an index below the current arrow depth
refers to a callback parameter. Such a dependency cannot be represented
by an anonymous arrow and must not be captured by an outer binder.
In a focused proof, `show` uses the same conversion check as `change`.

Application inference and instance lookup share a test for distinct
inductive heads. While inferring an implicit argument from its type,
the solver can rule out a vector where an array is required. It leaves
the argument open for another occurrence, which may supply the vector's
array projection. Reducible aliases and unknown heads remain candidates.
The completed application still goes through ordinary type checking.

Record methods can delegate to a proof about the contents of a wrapper. The elaborator opens implicit method arguments, infers a supplied named callback before matching the goal, and unfolds the wrapper to the callback’s head. This lets the projected operand determine the missing argument. For nondependent implications, `simp` can transport the premise to a proof of the conclusion after rewriting.

A rewrite rule can require a class dictionary that appears only on the right side. [Tactic](lib/tactic.ml) recovers missing carrier types from matched operands and resolves an implicit dictionary when a later instance needs it. The specialized equation must still type-check and match the candidate before transport.

Class recognition follows the result head of an abbreviation through its parameters. Ordinary definitions keep their own status. Explicit type arguments and type ascriptions share a retry path when the surrounding expression supplies a missing index. The elaborator exposes the matching type constructor and uses its hidden arguments to check the original syntax.

An equality proof can require information from both ends of a chain. When synthesis fails, [Application](lib/application.ml) retries with the partially known equality. The receiver constrains the concrete endpoint before the goal supplies the other. The hint does not trigger coercions. No unresolved slot may occur in the proof, and the kernel checks the completed application. A method whose implementation is hidden by a dictionary projection can expose a matching function head without reducing the function itself.

The installed-source driver can request `--all` in [Stock.lean](test/Stock.lean). Stock Lean supplies the public declaration names from its own binary. The driver rejects missing or extra exports, checks all binder kinds and signatures, and can also compare bodies. Conversion uses only the shared imports so a declaration from one side cannot silently stand in for the other.

For theorem exports, [Section](lib/section.ml) orders inferred universes by first use in the open signature before closing over section variables. Explicit universe parameters retain their declared order. Stock signature comparison checks the positions independently of kernel replay.

For a method call on a local variable with a known type constructor, the omitted-binder scan uses the method’s signature. It inserts the receiver at its declared position so callbacks before or after it constrain their input and output universes.

A named argument inside a partially applied callback can determine an omitted binder. When a declaration needs a section variable of inferred sort `Sort u` at `Type v`, [Constraints](lib/constraints.ml) requests a retry with `u = succ v`. [Section](lib/section.ml) reuses the parameter name for the predecessor and rebuilds dependent locals in the declaration’s own arena. Other declarations keep the original sort. Explicit universe parameters stay rigid.

[Auto_bound](lib/auto_bound.ml) shares universe constraints between omitted binder types when the corresponding type constructor arguments share a level. For example, the first argument of `ToStream` can constrain the universe of the iterator in the second. The input and output levels of a parameter such as `m : Type u → Type v` can be constrained separately. An ascription on a definition body can relate existing variables, as in `IterM m α`, where the input universe of `m` is the universe of `α`. It cannot introduce new implicit parameters. An explicit universe list can supply a prefix, as in `ULift.{v} α`. The elaborator also recognizes a maximum of successor levels as a successor. For class projections it follows dependencies through later parameters and the result when inferring which parameters are implicit.

[Quantifier](lib/quantifier.ml) infers an omitted binder domain from uses in applications, type ascriptions and equalities. A trial application asks the regular elaborator for the expected argument type, including the output of a membership instance. The trial shares the declaration’s step budget. It cannot assign later locals to an earlier domain. The normal elaboration pass checks all uses against that domain. Restricted universals introduce an implication and restricted existentials introduce a conjunction.

When the signature scan cannot determine an omitted callback type, it leaves the binder for this same elaboration step. A callback used by `ForIn.forIn` can depend on the element type selected by a local instance. Postpone checking the callback until after instance search so the inferred domain contains no temporary argument slots. An earlier binder such as `init : γ` connects the universe of `γ` to that of the corresponding method parameter.

[Field_lookup](lib/field_lookup.ml) resolves the method and parent projections for both ordinary applications and these trial applications. For a computed receiver such as `(Iter.empty β).fold`, the signature scan also links the producer's result universes to those of the method's receiver when their type constructors agree. The kernel checks the specialized application. In a statement such as `step_empty` the source term `rfl` retains its constant, distinct from the tactic's constructed `Eq.refl` proof.

[Decl_name_gen](lib/decl_name_gen.ml) computes anonymous instance names after elaborating the signature. It walks the result first, then adds `Of` fragments for prerequisites. It considers explicit arguments and implicit type formers, skips proofs and suppresses repeated shapes and enclosing namespaces. A shared index identifies the package that defined each constant. A name can include the current project as a suffix when its constants come from other packages. Capitalization is ASCII only. The algorithm covers a subset of Lean's treatment of projections and syntax.

The scheduler waits for earlier declarations before choosing an anonymous name. It tests each candidate in public and private scopes and records misses for incremental validation. The chosen name is published before later commands can use it. [Anonymous](examples/Anonymous.lean) checks collision handling, method equations, custom numerals and composition.

[Env](lib/env.ml) stores binder kinds for each function argument and its own arguments recursively. An empty list omits an all-explicit suffix. The NDJSON and module readers build this information from children when decoding a Pi, sharing the metadata of repeated subterms. Both writers use the nested information when serializing domains. The elaborator associates it with fresh locals, since two functions can share a kernel type and have different implicit parameters.

A method implementation takes its binder information from the projection after the structure parameters and receiver. For example, in `MonadControl.liftWith`, the first explicit argument is itself a function accepting a polymorphic callback. When the method applies this local function to `fun x => x ctx`, the callback type supplies an implicit type parameter before `x`. For an untyped lambda without an expected domain, the quantifier scan can also recover the domain from a method call such as `x.run r`.

The parser preserves all argument positions on the declaration telescope. Instance binders supply dictionaries while elaborating the declaration type and the value. The native application solver opens the telescope with fresh locals. It places a method receiver at a parameter whose type has the method namespace as its head. For a parameter declared through abbreviations, it unfolds one at a time until that namespace appears. The exposed type determines the order of the parameters for inference. The final application still checks the declared type. It collects universe and implicit-argument constraints from the expected result and argument types, delaying untyped lambdas until other arguments provide input types. A value can determine missing implicit arguments in an ascribed type. For higher-kinded arguments such as `Id`, the solver retries with the input universe learned from later arguments. It can also use a unique local dictionary of the requested class to infer otherwise undetermined arguments. Final application uses the specialized domains. The kernel checks the resulting closed terms.

A type parameter can itself be a dependent family. The solver collects constraints under lambdas and can expose a wrapper when its unfolded head matches the pattern. For an anonymous constructor it can learn hidden parameters from independently inferable fields, then check the fields against the specialized domains. When a concrete type is expected, the solver can insert a single `CoeOut` or `Coe` projection. It only replaces a known projection by the dictionary field after a conversion check. Function telescopes used to infer pending universes are excluded from this coercion step.

When an argument cannot synthesize its own type, a known family in the domain can provide partial context. For example, in `inst.monadLift (pure a)`, the receiver determines the source monad before the element type is known. [Application](lib/application.ml) retries the inner call with that family only after checking it contains no unresolved telescope variables. The inner call infers the element type from `a`. The final application checks both.

The parser separates named values before consuming positional arguments. Auto-bound parameter discovery, normal calls and recursive calls share the name lookup rule. A name in an argument label contributes no dependency, but references in its value participate in scheduling. An explicitly supplied implicit argument takes precedence over inference. An ordinary parameter skipped before a later named argument becomes a fresh local. The solver closes the skipped locals into a lambda after specialization. Parameters with ordinary defaults use Lean's `optParam` in the declaration type and the underlying type in the lambda. Instantiation of each preceding binder specializes later defaults, including references to other defaulted parameters. No kernel rule is needed.

[Structure_literal](lib/structure_literal.ml) elaborates literals and updates. Imported parent metadata distinguishes stored subobjects from projections reconstructed from shared fields. Walk only stored parents for source projections. Use the child's flattened constructor telescope to resolve field types and dependencies. [Structure_fields](lib/structure_fields.ml) resolves each field once, preferring explicit values, then original projections on updates, then declared defaults and finally inherited defaults. Applying the flattened constructor body reconstructs the nested record without a second copy of a diamond ancestor. Use the ordinary constructor when its fields can be supplied directly. This preserves instance binders for parents that Lean synthesizes as a whole.

[Field_tactic](lib/field_tactic.ml) reads a subset of the closed Lean.Syntax quotations attached to autoParam fields. It interprets sequences, extract_lets, infer_instance, exact and first. Exact terms use the native term parser and elaborator. Unsupported syntax fails, and no imported tactic code runs. The resulting term goes through the field type check. A function-valued default supplies dependencies only up to the outer id wrapper. Its result binders are not fields.

When `extract_lets` introduces class values, they participate in local instance search for the following tactics. In an application with further arguments, a law's synthesized dictionary can refine the preceding implicit operation. The replacement must be definitionally equal to the inferred operation. Both arguments are checked at their specialized domains.

For exposed data, proof-valued field defaults can refer to private imports. [Local_rec](lib/local_rec.ml) abstracts their captures into checked theorem helpers just as it does for source proof blocks. Each record site and field share a name across elaboration retries. The parser counts literal sites during the helper traversal. The scheduler reserves sparse source positions using the maximum imported constructor width, including flattened constructors. The public interface is checked independently.

For private data instances, finish resolving the fields before extracting nested proofs in constructor order. Infer each proof’s type and reduce lets and applied lambdas under binders. This gives stable theorem names and signatures even when inherited defaults were resolved out of order. The stock comparison uses Lean names directly so numeric components of private names survive.

A structure or class becomes an inductive block with one constructor. Each projection is a separate definition using the kernel projection primitive. Its type is inferred from the constructor, including substitutions of preceding projections for dependent fields. The scheduler reserves the required source positions before elaborating a layer. A class projection marks its receiver as an instance parameter and turns the class’s own instance parameters into ordinary implicit arguments. Classes skip automatic SizeOf and injectivity generation. The scheduler and generator use the same eligibility test. The two telescopes of noConfusion erase parameter annotations. Constructor-specific noConfusion and ctorIdx retain the original annotations, including outParam. [Auto_bound](lib/auto_bound.ml) recognizes a free type variable passed to a local type constructor such as `m : Type u → Type v` and introduces an implicit parameter inside the field. The projection keeps the binder kinds and names. When an implementation gives bare explicit parameters, the record elaborator inserts omitted implicit binders from the projection.

[Structure_fields](lib/structure_fields.ml) abstracts field defaults over the structure parameters and the fields needed by the value and its type. A default cannot refer to its own field, a later field whose type has yet to be inferred, or a field whose type depends on one of these. An `id` wrapper separates these arguments from the body of a function-valued field. The module writer preserves and checks the argument names. The resolver fills fields on demand, marking active fields to catch cycles. An explicit value takes precedence over a projection from an update source, which takes precedence over the field default. For `{}`, the frontend also tries `EmptyCollection` and reports ambiguity if both interpretations succeed.

[Constructor_helpers](lib/constructor_helpers.ml) opens the shared parameters of a nonrecursive, nonindexed inductive type once and opens each constructor under those parameters. Records also use these fields to prove injectivity. For independent fields, projection congruence turns constructor equality into a conjunction of field equalities. The converse replaces one field at a time. Proof irrelevance handles proof fields. The resulting `inj` and `injEq` are checked theorems. Dependent fields still need heterogeneous equality.

Each constructor contributes one branch of the size recursor. The branch starts at one and adds the sizes of its data fields. The same sum appears on the right of its constructor theorem. A type parameter gets a local `SizeOf` dictionary. A family such as `β : α → Type v` gets a dictionary for every index. Ordinary instance search uses these locals to size composite fields. The module publishes the generated instance both to subsequent commands and through the binary instance extension. The kernel checks every constructor specification by reflexivity. The scheduler reserves positions for the function, the instance and all constructor theorems before assigning the next command a position. Otherwise instance search can reject a new dictionary as a forward reference and select the default zero size.

[Simple_equation](lib/simple_equation.ml) implements the single-equation case of Lean's `mkSimpleEqThm`. When `rw` or `simp` unfolds a definition in a public module theorem, the command records the requested definitions by name. A worker resolves each name against the current interface after incremental cache lookup. It opens the definition's lambda binders, forms the equality with its body and closes a reflexivity proof over the same locals. Parallel requests can coincide. Publication keeps the first copy in the same deterministic order as other declarations.

Exposed definitions get `f.eq_1`. A hidden body gets a module-private equation name. Stock Lean retains these proofs in the public region, even when a private equation refers to a private helper. LeanOx checks every proof and statement against the full environment. It also checks the visible signatures against the public environment before retaining equation proofs. The incremental tests vary body exposure and compare the results of concurrent requests with a clean sequential build.

[Class_info](lib/class_info.ml) computes the output positions and the universe parameters that occur only in outputs. For each source instance it starts with the variables determined by the input positions of the result. It schedules a prerequisite once its input variables are known, then adds the variables determined by that prerequisite. The incremental engine compares this order when validating a cached registration.

[Application](lib/application.ml) indexes an instance returning a class abbreviation under both the abbreviation and its underlying class. Expansion can supply or reorder arguments, so the underlying index computes specificity and dispatch from the expanded result. The solver unfolds the result to match the requested class.

[Synth_instance](lib/synth_instance.ml) opens a candidate with fresh locals. After matching the result, an unresolved ordinary argument must occur in a pending instance domain. Only matching a child dictionary against its domain can still determine that argument. Rejecting impossible candidates here prevents irrelevant membership instances from triggering recursive order decisions during Boolean equality search. It substitutes universe levels before inserting arguments, since the caller may use the same universe names. Missing outputs can be left open in a child query. Every candidate answer gives the remaining prerequisites their own substitution. If those prerequisites fail, search can resume at the next answer. The solver caches only successful fully specified queries within an application. Concurrent declarations share the immutable index and keep separate search state. A single search follows candidate order sequentially.

For `f x`, [Application](lib/application.ml) first checks whether the type of `f` reduces to a function type. If it does not, a `CoeFun` query fixes the input type and leaves the result family and its universe open. Leanox applies the checked projection to the receiver and follows any further coercions with cycle and depth checks. A bad argument to an ordinary function never triggers that fallback.

The parser uses the binding powers from `Init.Notation` and `Init.Control.Basic`. It passes the right operand of `<|>`, `>>`, `<*>`, `<*` and `*>` as a function from `Unit`. The standalone kernel export omits the `macro_inline` attributes on `andM` and `orM`, so the importer restores them for short-circuit evaluation. The compiler projects known functor and sequencing methods before collecting their runtime dependencies.

Instance search tries local dictionaries first. A local instance can be a dependent family `[∀ i, C (F i)]`. The solver opens its telescope with fresh variables, matches the result against the query and checks the resulting application. For a goal that itself requests a family, search can reuse a matching local directly or solve its body under fresh arguments and close the answer as a lambda. Both scheduling and search use the output positions computed by [Class_info](lib/class_info.ml). In `ReadKey α β`, the output `β` and its dependent `Key β` dictionary can be inferred together. Both are checked against the final application. For global candidates, it matches result types, recursively constructs the instance arguments and checks the resulting dictionary against the goal. Cycles are cut off, with an additional depth limit of 32. Candidate lists use descending priority. Within a priority, registration expands reducible type aliases and records a string of concrete and wildcard positions in traversal order. The first difference favors a concrete position. Equal strings favor the newest registration. This approximates Lean's discrimination tree for first-order type patterns. When the first class argument has an inductive head, [Application](lib/application.ml) merges candidates for that head with generic candidates, using the same ordering. Other goals use the full list. Incremental validation tracks the full ordered list in both cases. A source instance introduces a dependency for every subsequent command. This conservative scheduling preserves which instances can be used at each source position. The [instance model](proofs/Instances.lean) proves preservation of a leading sequence of higher-priority candidates, tie order and sequential composition. The [compiled tests](test/compiled_test.ml) compare this model with the actual registration function and a stable sort on every sequence of zero through seven registrations at priorities 100, 1,000 and 2,000. The theorem `firstSelected` preserves the first successful candidate under the assumption that every discarded candidate fails. Tests compare the merged lists with a filter over the compiled model on all 9,331 sequences of up to five registrations, with two priorities and three head classifications. The theorem `retry` covers a failed prefix followed by another block of candidates. Tests exercise the solver itself on all 255 sequences of up to seven choices between two outputs and all four combinations of available score instances in [Outputs](examples/Outputs.lean). These tests check the selected output or exhaustion against the compiled model. They leave the correspondence between unification and the model's success predicate unproved. The [class example](examples/Classes.lean) tests a mid-file change to addition, including deterministic exports and compiled behavior.

The NDJSON kernel export omits the attribute environment. [Instances.lean](bridge/Instances.lean) generates an index of `Init` classes, record fields and instance priorities. Only names present in the loaded prelude participate. To regenerate the embedded prelude and its metadata with the pinned toolchain, run

```sh
sh tools/prelude.sh > lib/prelude.ndjson
lean --run bridge/Binders.lean Init lib/prelude.ndjson > lib/prelude.binders
lean bridge/Instances.lean > lib/instances.txt
```

The two optional iterator fragments extend that same export. [tools/loops.sh](tools/loops.sh) produces the full list and array snapshot. With `--ranges` it adds the range iterator. Run the same binder extraction on each snapshot. Save only the extra bytes after the preceding snapshot in `lib/loops.{ndjson,binders}` and `lib/ranges.{ndjson,binders}` respectively. [The oracle test](test/loops.py) compares both concatenations with fresh exports. Dune freezes the three environments separately. The parser records which fragment the commands require and the incremental import key includes this choice. Only one snapshot needs decoding per project. Explicit preludes and binary imports retain their own selection rules.

## Pattern syntax and conversions

[Parser](lib/parser.ml) follows `slean-elab/src/binders.rs` for pattern arguments and `builtin_notation.rs` for anonymous functions. A parenthesized expression keeps a counter for its own `·` placeholders. Their order is fixed during parsing, before elaboration can reverse operands or duplicate branches. A nested pair of parentheses gets a fresh counter. A pattern lambda collects ordinary arguments first and matches them in source order. Alternatives with a common right-hand side keep separate rows and lexical bindings. [Matcher](lib/matcher.ml) uses the constructor telescope to expand a final `..` and insert wildcards for implicit fields. A named pattern binds its whole argument before specialization so later substitutions update the alias too.

When the imported environment supplies `CoeT`, [Application](lib/application.ml) asks for a dictionary at the source type, actual value and target type. The ordinary instance solver follows the graph from `Init.Coe`. Projections are expanded only after checking definitional equality. This preserves coercions that target a type with `NatCast` and also supports a small standalone prelude containing only individual coercion classes.

## Sequencing and early returns

[Parser](lib/parser.ml) expands the supported `do` syntax into binds, actions, returns, local definitions and branches. It extracts nested `←` expressions in source order. A guard that returns early puts the remaining statements in the other branch. A failed binding pattern can take its own alternative. The parser expands `if let` into a match with a wildcard fallback. For `←` it lifts the action once before splitting on its result. The other branch and the continuation remain outside the pattern bindings. Independent declarations and input batches can run in parallel. Each block retains the order of its actions.

A dictionary with a universally quantified type needs its input types before search can introduce its binders. [Synth_instance](lib/synth_instance.ml) defers an unresolved telescope just as it defers a class with a missing input. In `String.split`, a later `ToForwardSearcher` instance determines the iterator family needed by earlier quantified dictionaries. The next pass resolves them with the learned substitution. If the pass makes no progress, application elaboration still requires every dictionary when building the checked term.

When the input type of an unannotated callback is unknown, [Application](lib/application.ml) first tries to resolve class constraints whose input parameters are available. For example, the output of instance search for the state type of `modify` can determine the type of the variable in `fun st => { st with ... }`.

[Do_notation](lib/do_notation.ml) splits the expected type into a monad and result, derives the input and output universes and infers each bound type separately. It constructs ordinary applications of `Bind.bind` and `Pure.pure` using the selected dictionaries. A different source monad can use `liftM` after abbreviation expansion and `MonadLiftT` search. An identity continuation can disappear only when its result type agrees with the bound type. For example, returning a natural number as an optional natural number must keep the inserted coercion.

A `let mut` introduces a local. Each subsequent assignment checks the previous type and rebinds it. A branch whose continuation needs updated state passes the assigned variables to a shared local function. This avoids duplicating the rest of the block. Following `slean-elab-do` and `Lean.Elab.BuiltinDo.For`, a loop carries the outer variables written by its body in declaration order. The state is a right-nested product, a single value or `PUnit`. For early returns an additional `Option` stores the result, with `Unit` padding if there are no mutable variables. `break` and `continue` select `ForInStep.done` and `ForInStep.yield`. An early return selects `done` and forwards the stored value through enclosing loops.

Iterator search leaves the element type and universe open. A proof binder also leaves the membership dictionary open and receives a proof tied to the actual collection. All-numeral list and array literals try a rigid element first to approximate Lean's search before numeral defaulting. This handles the two different choices tested by `Loops.custom` and `Loops.inferred`. General postponement of metavariable constraints remains incomplete.

[Loop_codegen](lib/loop_codegen.ml) recognizes saturated calls with the standard list, array and range dictionaries and `Id` or `Option`. It validates reachable definitions against the frozen iterator snapshot before emitting a tail loop. The callback can be inlined under that loop, preserving early termination and monadic failure. Other dictionaries keep the ordinary call. Iterations remain ordered and the compiled batch scheduler distributes independent calls.

The shared lowering pass projects known methods from closed dictionaries and combines saturated calls. For `BEq.beq` it calls the selected comparison directly when the field has a known constant head. A custom comparator supplied by a parameter still goes through its dictionary. Given a lambda continuation and a selected `Option.bind`, it checks the two constructor equations with a fresh payload and continuation before lowering to `Option.rec`. Unknown dictionaries retain dynamic dispatch. The `Option.getD` branches return thunks so strict evaluation skips an unused default. [Actions](examples/Actions.lean) exercises both a custom bind and a large unused default. The [sequencing proofs](proofs/Actions.lean) describe the source behavior.

### String interpolation

[Lexer](lib/lexer.mll) keeps literal chunks separate from token arrays for embedded terms. Each embedded term uses ordinary lexing, including nested records, comments and recursive interpolation. Escaped opening braces remain literal. [Parser](lib/parser.ml) applies the appropriate conversion to every nonempty piece, including literal pieces, and combines the results from left to right. A wholly empty interpolation converts one empty literal.

[Lower](lib/lower.ml) inspects the selected method before specializing a closed dictionary. It can eliminate identity and eta wrappers while leaving custom conversions intact. Compiled `String.append` uses the runtime's UTF-8 representation after validation against the [pinned reference](tools/primitives.sh). For a left-associated sequence, the code generator can concatenate the resulting strings in one pass. Kernel conversion continues to use the checked definitions.

## Executable code

[Vermod](vermod/DESIGN.md) specifies the contract audit, boundary
schemas, shared Lean inputs and cross-language conformance tests.
The [LeanOx adapter](VERIFIED-MODULES.md) translates versioned requests
at build time. [Module_report](bin/module_report.ml) reads the checked
environment and contract audit. [Module_schema](bin/module_schema.ml)
serializes the same types used to generate the OCaml interface. Only
reporting builds stream the environment to the adapter for hashing.
The generated libraries have no dependency on Python
or Vermod at runtime. The host test driver receives only calls and
the shared comparator checks its output against stock Lean examples.

[Entry_schema](lib/entry_schema.ml) uses the output target to type each entry.
Programs only need schemas for arguments. The [JSON driver](lib/driver_codegen.ml)
can print arbitrary constructed results. Libraries also require a schema
for the result. [Binding_codegen](lib/binding_codegen.ml) derives the
public signature and the corresponding input and output conversions in
one traversal. Each [codec](runtime/bindings.ml) has a single OCaml type
for both directions. A Lean `Option α` uses OCaml `option` and delegates
the payload to the same codec as a standalone `α`. A sealed signature keeps the runtime representation
private. Both targets use the same lowered functions and optimizer.

[Module_contract](lib/module_contract.ml) checks named theorems after
the kernel pass and before lowering. It follows definitions from the
statements for coverage, then audits dependencies including proof
bodies for axioms. The scheduler explicitly trusts `propext` and
`Quot.sound`. The policy library requires no axioms. An integer bound
must apply the entry to every Nat binder in order and compare the
result to one binder with `Nat.le`. It changes only the boundary codec.
[Boundary_types](lib/boundary_types.ml) emits record and variant
declarations in dependency order, sharing one codec per Lean type.
A constructor argument that names a member of its own inductive family
becomes a reference. Each member is checked before the family can be
published. A generation request uses one checker over the already
checked environment. Entries are closed, share reductions and each
receive the full reduction budget. Neither the checker nor the schema
table crosses requests. For a family without universe parameters, the
table caches its generic declaration independently of its applications.

Parameter binders must be types. The schema records their positions
and checks that recursive references pass those parameters unchanged.
Constructor payloads omit the parameters, matching the erasure in Lower.
A codec factory accepts one converter per type argument and constructs
the recursive conversion records together. Child conversions use the
local records directly. Binding_codegen names closed codec applications
at module scope in dependency order. Generic field conversions stay in the scope of their factory parameters.

A public function can also quantify over data types. Entry_schema
records their erased positions while discovering the argument types.
The OCaml call supplies E in those slots. Each call uses a fresh
extensible variant constructor per type variable, local to
`abstract_codec` in [bindings.ml](runtime/bindings.ml). Packing and
pattern matching on that constructor preserve the OCaml type without
a cast. An unexpected tag fails to decode. Conversions depending on
those tags are shared within the call and never published globally.
A type-only function takes unit so the result generalizes in OCaml.

Function conversions reverse the direction for arguments. When Lean
calls an OCaml function, the adapter decodes its input and encodes
its result. A returned closure does the reverse and keeps its original
type tags alive. Outer binders have already become locals, so a Pi
body with a loose index depends on the argument and is rejected.
Callbacks run only in the generated program. Theorems quantify over
pure total functions and provide no guarantee about OCaml effects.

The emitter reserves a whole family before visiting external dependencies.
Lean declaration order determines the OCaml `type … and` group and its
matching `let rec … and` group of conversion records. Constructor names
in mutual groups include the type name, so siblings can both use `more`.
Each conversion calls the corresponding child codec. Only finite acyclic
inputs correspond to Lean values.
The same signature seals the runtime and supplies the public .mli.
Both files are staged before publication. Individual renames are
atomic, so use the Dune rule to coordinate readers of the pair.

The [scheduler example](examples/verified_scheduler/dune) generates
the partition functions from [their proofs' source](proofs/Scheduler.lean).
The host enforces positive grain and schedules the resulting intervals.
The kernel checks the Lean definitions and proofs. Correct translation,
conversion and execution still depend on the compiler and runtime.

The JSON driver accepts `Lean.Name` as an array of strings and natural numbers and `Char` as a string containing a single Unicode scalar. [NameParts.lean](proofs/NameParts.lean) models the conversion between components and names after parsing. It leaves JSON validation and the runtime representation outside the proof.

The CLI checks the whole input before compiling the requested roots. Each worker lowers a reachable declaration into a pure expression language using fresh local ids. Proof and type arguments retain their positions as erased values. Only dependencies that remain in the lowered program need executable implementations. Successive batches discover outgoing dependencies, including mutual recursor references. The linker orders definitions by original declaration group. Native closure calls use OxCaml functions. A saturated global call statically names its destination. Partial applications become closures. Natural operations use Zarith.

[Lower](lib/lower.ml) applies inline annotations before discovering executable dependencies. Imported annotations come from the `Lean.Compiler.inlineAttrs` extension. The module writer orders entries by `Name.quickLt` and reads them back during staging. Source and binary metadata are separate from the kernel definition hints. Each declaration has an independent expansion budget, so scheduling cannot affect which calls are expanded.

- `macro_inline` substitutes level parameters and arguments before lowering the result. This permits lazy arguments to conditionals. The frontend rejects recursive macro definitions and hidden public macro bodies.
- `inline` and `always_inline` specialize saturated applications, retaining local bindings for nontrivial runtime arguments. Partial calls can still produce closures. The ordinary budget of 64 expansions per declaration also applies to `inline_if_reduce`. Forced and macro expansions bypass this heuristic and use the overall step limit.
- `inline_if_reduce` can contract a recursor on a visible literal or nullary constructor. A stuck recursor retains the call. This is a limited form of Lean's case analysis.
- `noinline` prevents expansion. The native backend also requests `[@inline never]` on the generated OxCaml function. Primitive operations and dedicated conditional forms keep their own lowering rules.

[OpenSubstitution.lean](proofs/OpenSubstitution.lean) models substitution when the replacement mentions an outer variable. Its proof relates evaluation before and after lifting free indices through a binder. The elaborator uses this operation to reduce beta redexes under binders in inferred result types, including the type of `Sigma.snd` specialized to a constant family. Closed arguments still use the kernel’s ordinary instantiation path.

[Inlining.lean](proofs/Inlining.lean) models substitution of a literal for a de Bruijn index. The induction maintains agreement between environments under each binder. Compiled tests exercise indices 0 through 39 at 32 depths with three literal values. This leaves general multi-argument substitution and code generation unproved.

Lean 4.36 stores the Boolean decision in the first field of `Decidable`. Equality can obtain the decision by specializing a local or global `DecidableEq` dictionary. The elaborator emits `ite` or `dite` and checks any named branch hypotheses. The shared lowering pass converts saturated conditional applications into branches before evaluating either alternative. The OxCaml backend emits pattern matching. The interpreter backend emits a terminal case in a helper with the free variables of its alternatives, keeping the continuation shared. The pinned primitive reference covers the comparison and branching operations used here.

Recursor bodies come from the validated computation rules. When the rule passes unchanged minor premises to recursive calls on direct fields, the generator emits a local pattern match and drops unused recursive hypotheses. Higher-order cases can use the general compiled rules. For singleton elimination from a proposition, the compiler recovers computational fields from their positions in the indices. This supports the accessibility recursor underlying well-founded recursion in the [library example](examples/Library.lean). Natural folds use an ascending loop. A direct tail call on an accumulator becomes a descending loop.

For a natural accumulator updated by a single addition of a literal or captured variable, the generated program calls `descend_add`. It computes `step * count + seed` using the checked arbitrary-precision operations and calls the original zero branch once. A successor uses step one. Neither an index-dependent increment nor doubling the accumulator qualifies. [LocalRec.lean](proofs/LocalRec.lean) proves the formula for both addition orders and its preservation under a terminal function. The recognition pass and emitted OxCaml are outside this proof.

Lean 4.37 defines `WellFounded.fixF` through `Classical.choice`, so its logical body cannot run. [Lower](lib/lower.ml) maps it to the runtime primitive `wf_fix`, which unfolds by the equation `fixF_eq`: `fixF F x _ = F x (fun y _ => fixF F y _)`. The primitive is for execution only; the kernel never sees it.

For a single accumulator, [Codegen](lib/codegen.ml) checks whether the step uses only its two inputs, captured variables, small natural literals, let bindings, `Nat.succ`, `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div` and `Nat.mod`. Specialization of a higher-order call can expose such a step. When both runtime inputs and all captures are immediate Zarith naturals, [the runtime](runtime/runtime.ml) runs this step on unboxed machine integers. Adding nonnegative machine integers can overflow only into a negative result. Multiplication checks the bound before multiplying, and subtraction saturates at zero. Division by zero yields zero and remainder by zero returns the dividend. On overflow the loop restarts from its original inputs with arbitrary precision. The step restriction excludes effects during replay. The base case runs once, outside the overflow handler.

`Descent.restartCorrect` in [Inlining.lean](proofs/Inlining.lean) proves that the restart agrees with an exact loop under a per-step correctness hypothesis. It does not verify the machine instructions or code generator. The compiled suite checks 280 arithmetic loop inputs against kernel evaluation, including large initial values, overflow during addition and multiplication, saturating subtraction and zero divisors.

The backend generates one deterministic source listing with `--emit-ml`. For executable builds, the number of object partitions is bounded by the requested jobs and the ceiling of the entry count divided by 16. Functions reached by more than one partition and their dependencies go into a common base. Mutually defined recursors stay together. After compiling the base, the scheduler builds private objects concurrently and links them with a small driver. The compiler runs with explicit argument vectors in a temporary directory, and only a successful build replaces the destination.

The runtime represents inductive values by constructor names and immutable field arrays. Input strings, literals and formatter output use immutable UTF-8 strings. A field projection or a generic or specialized string recursor materializes Lean 4.36.0's byte array structure with its erased validity proof. Both forms work for hashing, formatting and JSON output. The [display example](examples/Display.lean) proves that matching on the string constructor and rebuilding the string preserves the value. The library tests also check reconstruction by projection. A compiled batch shares immutable globals. Each call owns its intermediate values. The scheduler reports batch errors in input order. The `panic!` and `unreachable!` terms elaborate to `panicWithPosWithDecl` with a Unicode source column. The native runtime emits each diagnostic on the calling domain and returns the instance default. The interpreter backend uses Lean's borrowed calling convention. The runtime has no general IO monad or Lean C ABI support.

[Arrays](runtime/arrays.ml) stores a logical length alongside the backing array and an atomic count of claimed slots. Only the visible prefix belongs to the value. A push can claim the next free slot once, write it and then return the longer prefix. A competing push, an extension after a pop or a capacity miss copies the visible prefix into a new buffer. Pop shortens a view and set copies before writing. Generic projections and recursors can still observe the logical list field.

A compiled batch divides the domain budget among requests. A request with at least two domains can split a map or filter over more than 2,048 elements. Chunk size is the larger of 1,024 and the length divided by four times the domain budget, rounded up. Each worker builds its chunk privately with a nested budget of one. Joining in input order preserves the order of retained elements. The code generator disables splitting for each entry point that can reach a panic diagnostic or a checked access with a runtime bounds error. Folds and short-circuiting predicates keep their sequential traversal.

[ArrayChunks.lean](proofs/ArrayChunks.lean) proves the ordered join law for arbitrary trees of mapped or filtered arrays. For a positive grain it then constructs a partition using the scheduler's chunk count and slices at successive multiples of the grain. Induction on the chunk count shows that the first k pieces reconstruct the prefix up to the kth boundary, clipped to the array size. The final boundary covers the input. Tests compile this model and compare it with the optimized traversals and independent Python calculations. The proofs leave memory ownership, allocation and scheduling to the implementation. [Array tests](test/arrays.py) compare 3,169 outputs to Lean on one and eight domains, exercise competing pushes on a shared prefix across batch boundaries and check diagnostic order.

[Lower](lib/lower.ml) checks the reachable native implementations of printing, string operations, array operations and hashing against the pinned reference declarations and their dependencies before emitting code. This extra check is specific to compilation. Kernel conversion keeps opaque operations opaque. [Hash64](lib/hash64.ml) supplies wrapping 64-bit mixing and UTF-8 string hashing to both the module writer and the generated executable. The runtime preserves the `UInt64` wrapper around `BitVec` and `Fin` so projections see the unsigned result.

[Pretty](runtime/pretty.ml) renders Lean format trees with separate explicit work lists for lookahead and output. It accounts for the starting column, signed indentation, hard newlines in text, alignment and the two flattening behaviors. A width probe stops when it overflows or finds a forced break. The renderer rejects an individual indentation over eight million spaces. It produces plain text and ignores tag metadata.

## Verification and outstanding work

[The reference benchmark](tools/bench_references.py) rebuilds the
Rust checkers, logs revisions and validates each verdict. For installed
modules it disables the LeanOx cache and uses slean's cold proofs mode.
For exports it passes the same NDJSON path to all three checkers.
Gruszka packs the export in memory. The optional prepacked measurement
times a second Gruszka invocation on a freshly generated Susz file.
Wall times include process startup. [FASTER.md](FASTER.md) records the
workloads, revisions and results.

With `STOCK_BATCH` above one, [the stock runner](test/stock.py) reads the import graph from the header checker after it verifies the source headers against the binaries. The runner selects a large dependency closure, then adds modules with overlapping closures. It excludes candidates that import a group member or are imported by one, including transitive paths. A generated empty module imports the group. Leanox checks shared dependencies once. For each source the Lean replay bridge creates an environment with only that source’s imports. A failed build marks every member of the group as failed. Comparison failures remain specific to a single member.

The source oracle stages the installed dependencies of a local package next to the locally compiled files. This preserves lookup of installed siblings once the first local file creates a package directory. It links individual module parts and IR companions. The temporary directories are removed without following the links.

`make check-facades` rebuilds installed modules containing only imports,
scope delimiters and settings, excluding sources exercised by `check-stock`.
The runner builds `Init` as its own root because the project loader
resolves an imported `Init` from the installed library.
The scan selects candidates only. Stock Lean must replay each output and
confirm that both public and private regions on both sides contain no
constants. The ordered imports must agree in both regions, including
export, meta and import-all flags. The extension comparison also checks
aliases, protected names and match patterns. These files exercise module
assembly against installed dependencies and count separately from tests
of declaration elaboration. The ordinary `--all` comparison continues
to reject empty reference interfaces.

The runner compiles [Stock.lean](test/Stock.lean) into a temporary Lean module once per suite invocation. Only comparison processes see that directory on their Lean search path. Each comparison starts a new Lean process and reads both public interfaces once. Private parts are indexed separately for structural body checks. The temporary directory lives until all workers finish.

[Stock.lean](test/Stock.lean) checks signatures of rebuilt modules against the installed public declarations. An explicit `--levels` group allows Lean to normalize universe expressions in the signatures of `instHashableProd`, `Std.DTreeMap.toList_iter` and selected hash map iterator lemmas. The default comparison keeps the order of maxima. The `--option-callback` mode checks equality of two applications whose last argument is a function out of `Option`. It builds a proof using `Option.rec` for the two cases, `funext` for the continuations and `congrArg` for the applications. Lean’s kernel checks that the proof has the equality of the complete bodies as its type. For selected definitions it also compares the terms from both private module parts after renaming universe parameters by position. For the `--convert` signatures in the string slicing and dependent hash map tests, Lean checks both types and their definitional equality in an environment built from the shared imports alone. For `--defeq` bodies, Lean checks conversion in the installed environment so it can unfold its own generated helpers. The test first expands local definitions and theorem proofs from the generated module to prevent an accidental lookup of Lean's version.

For `--cases` the kernel compares applications to constructor arguments with symbolic fields. When the inductive itself comes from the rebuilt module, both sides may refer to it only after the test verifies that the inductive block, its constructors and recursor rules agree with the installed module and do not depend on other local definitions.

- `make test` runs without Lean. The suite covers the four slean inductive/eta fixtures, a modified proof, invalid references and universes, native positive and negative programs, evaluation, serial and parallel verdicts, and work distribution. It compares 320 evaluations of six native functions with the corresponding terms compiled by Lean and stored in `test/data/functions.ndjson`. Both sides use Leanox reduction. The oracle suite separately checks the generated terms using Lean's kernel, including the 766 arithmetic equations.
- The executable tests check 2,148 Boolean comparisons with standard and custom instances, check 766 arithmetic equations against machine-integer calculations and explicit boundary values on one and four domains, compare 640 compiled results against kernel reduction, check dependency partitioning and output order across batch boundaries, and exercise malformed input, partial application, recursive structures and proof erasure.
- `make oracle` checks the embedded instance metadata against the pinned toolchain and runs Lean source checks and Lean's replay checker against generated exports. It compiles [Library.lean](examples/Library.lean) through both the bootstrap and native frontends, checks Unicode string handling and tests compiled merge sort on 48 additional lists against the host sort. Standard Lean verifies by reflexivity that the default order on natural-number lists agrees with the specialized comparator. It also confirms rejection of a constructor type referencing an unavailable constructor. The nonterminating structure-eta fixture is deliberately confined to the native suite.
- [Interpolation tests](test/interpolate.py) compare 1,878 interpolated strings and 938 evaluations of the [joining model](proofs/Interpolation.lean) with standard Lean on one and eight domains. They include escaped braces, multibyte characters, embedded nulls, nested interpolation, custom dictionaries, format rendering and integers larger than a machine word.
- [Display tests](test/display.py) compare 1,893 results with standard Lean, including widths 0 through 139, large naturals and embedded nulls. A separate module built by both compilers checks eight signatures and four instance bodies. A Lean client imports the generated module and synthesizes instances.
- `make arena` exercises four suites from an external Lean Kernel Arena checkout. See the [instructions](README.md#lean-kernel-arena) and [results](BENCHMARKS.md).
- `make compare-olean MODULE=Lean` compares binary declarations against `leanexport` and checks argument binders independently against the Lean environment. The smaller oracle suite covers `Init.Prelude` and a freshly compiled three-part module. [Compacted region tests](test/compact_test.ml) exercise malformed inputs without Lean.
- `make compare-extensions MODULE=Lean` compares decoded aliases, protected names, classes with output positions, structure fields and parents, global instance priorities and synthesis orders, and inline attributes with the environment loaded by [Extensions.lean](bridge/Extensions.lean). The reference program enables Lean initializers. Use only trusted modules. [Mixed project tests](test/mixed.py) exercise import order, shadowing, cache invalidation, compilation, replay and sibling isolation.
- Further kernel work includes proving arithmetic shortcuts, conversion corner cases and connecting the Lean models to the executable algorithms. Full native elaboration, runtime and compiler coverage, complete phase and visibility checks, remaining environment extensions, persistent incremental builds and the language server remain separate substantial ports.

### Reading executable Lean IR

[Ir_decl](lib/ir_decl.ml) describes Lean's IR (4.37) and decodes it over
either compacted objects or runtime values. It checks tags and field
counts and returns immutable declarations. These retain no references
to the source image. The evaluator, ahead-of-time compiler and
reachability analysis use the same traversal of direct calls and
partially applied functions.

[Ir](lib/ir.mli) indexes `Lean.IR.declMapExt` in a module's `.ir` and
`.ir.sig` pair. A single read of the public `.olean` supplies exported
symbols and initializers. Additional initializers from the IR follow
in declaration order. For files written without the `module` header,
the public `.olean` itself contains the IR, imports and attributes.
Both paths use the same declaration index and lazy decoder. The inspector `ir_show --entries` reads a
requested part with the earlier parts its pointers may reach. An IR
implementation sees its signature, the server sees the public part,
and the private part sees both server and public parts.

```sh
dune build --profile release tools/ir_census.exe
_build/default/tools/ir_census.exe "$(lean --print-libdir)" 8
```

The census decodes each companion on a separate domain and merges the
per-module summaries. The installed Lean 4.36.0 library has 2,588
companions with 419,741 function bodies and 1,029 extern declarations. All
decode, and every function called without a body is one of those externs.
Those 1,029 names are the runtime an interpreter needs before it can run
arbitrary compiled Lean code. The census lists them by call count, led by
array, natural number, string, reference cell and machine word operations.
Decoding took 3.7s on one domain and 0.43s on eight on the Apple Silicon
machine in a single run each, before the loader also read export tables. The oracle alias runs the census.

### Measuring startup dependencies

[ir_reach](tools/ir_reach.ml) uses the runtime linker and
`Ir.iter_initializers`. Marking a module before descending into imports
handles shared dependencies and reentrant plugin loads. The evaluator
owns the lock and runs each action. The analysis uses a private table
and records action names without executing them. It rejects missing
imports. A named initializer supplies a value for its declaration.
An action without a separate initializer runs for its effect.
The [linker test](test/ir_link_test.ml) reenters a shared import
and separately raises in its first action. No later action, sibling
or parent may run after the failure.

```sh
dune build --profile release tools/ir_reach.exe
scan=_build/default/tools/ir_reach.exe
lib=$(lean --print-libdir)
"$scan" "$lib" 8
"$scan" "$lib" 8 Lean
"$scan" --constants "$lib" 8 Init
```

The default combines Lean startup with `Lean.Elab.runFrontend`.
Giving a module alone selects its startup actions. The scan links
that root's imports, as the runtime does with `--root`. Entry names
must resolve in that closure. The graph follows direct calls,
partial applications and exported Lean implementations of externs.
Dynamic lookup by name can reach other functions. `--constants` also
includes every nullary IR body in those modules, even unused ones.
Workers decode separate modules and the caller merges their root lists.

### Running Lean IR

[Ir_eval](lib/ir_eval.ml) normally links all companions on separate
domains and merges their declarations in path order. With explicit
`--root` arguments, [Ir.closure](lib/ir.ml) uses the same parallel
[discovery queue](lib/module_files.ml) as kernel imports. It resolves
each module in search path order and merges the inputs in deterministic
dependency order. Each directory is checked for a companion first and
then an embedded object. A modular object whose companion is missing
is an error, even when a later directory provides the same name. Unrelated programs with the same entry name stay
outside the index. Root selection controls linking. Initialization
still follows the requested actions and entry owners. The two loaders
share discovery and cycle checks, with separate file readers and
resolvers. The kernel reader never loads executable bodies from IR.

For modular files the IR companion supplies the imports. The linker also needs exports
and initializer attributes from the public `.olean`. For that second
read, [Olean_decode.extensions](lib/olean_decode.ml) opens the extension
array with a name table private to that image. It checks the objects it
reads and leaves unrelated constant and import data untouched. A full
module import still validates the constant arrays and reads the header.
The linker merges public and companion actions in their original order.

**The link cache.** Linking the front end, the closure of `Lean`
(2,484 modules), maps three files a module and decodes every
declaration's name: about 2 s and most of a runner's start-up.
[Ir_link](lib/ir_link.ml) keeps the result per roots and search path in
the cache directory of the store cache ([Cache_io](lib/cache_io.ml)):
each module's path, package, imports, exports, initializers and its
declarations' names and addresses. A later run reads that one file,
and [Ir.of_index](lib/ir.ml) maps a module's `.ir` pair only when one
of its declarations is first decoded, under the module's lock. The file
is valid only for the executable that wrote it and for the exact files
it was built from (each `.ir`, `.ir.sig` and public `.olean`, or that
`.olean`'s absence, by device, inode, size and times), with every
module still resolving to the same file; its body is hashed before it is
unmarshalled. A closure with IR embedded in an `.olean` is not recorded.
Linking then takes 0.4 s instead of 1.2–3.0 s, and the runner starts in
554 MB instead of 893 MB.

[Ir_index](lib/ir_index.ml)
counts the entries once, then fills a power-of-two array of nullable
entry references. Each entry already holds its key. Linear probing
stops at the matching name or the first vacant slot. At least half
the slots stay vacant, and the interface permits no mutation after
construction. The first occurrence of a repeated specialization
determines both the code and its owning module. Each
entry carries its address and a reference to its module's decoder.
The module lock protects its shared name table. On a cache miss the
reader takes that lock, checks the entry again and atomically publishes
the declaration after a successful decode. A failed decode can be
retried. Later readers need one lookup and an atomic read.

The file image stays mapped while the program uses it. Each machine
resolves the shared declarations for its own domain and keeps its own
step budget and evaluated constants. The [link test](test/ir_link_test.ml)
checks physical sharing across readers of `Init.Prelude` and checks
both link orders for two independent loads of its declarations.

[Ir_code](lib/ir_code.ml) resolves a function the first time that
machine calls it. Callee names become direct references, `inc` is
dropped and `dec`/`del`
clear the variable's slot (Lean's reference counting marks there that the
frame lets go, so the collector can reclaim what Lean would free), each
jump points at its join point's code, and a call whose result is
returned immediately becomes a tail call, so IR loops run in constant
stack. A constant is evaluated once per machine. Variables take frame
slots by lexical depth (the branches of a case share slots, a join's
body starts after its parameters): Lean numbers variables across the
whole declaration, and frames sized by those numbers were mostly empty,
3.8 GB of them while elaborating a 100-line file, some large enough to
go straight to the major heap. Compiling that file got 12% faster and
resident memory fell from 3 GB to 1.8 GB.

[Ir_frame](lib/ir_frame.ml) uses that same numbering for calls.
Function parameters start at slot zero. Join parameters start at
the lexical depth of the join. Resolution therefore needs only a
base and a count for a join, and the arity and frame size for a
function. It checks the arity of every jump. [Ir_moves](lib/ir_moves.ml)
plans simultaneous assignments at resolution time. A destination with
no remaining readers can be overwritten. Each such copy releases its
source. What remains is a permutation, handled by swaps along each
cycle. The interpreter follows the plan and jumps to the shared body
without allocating a temporary array. [The exhaustive test](test/ir_moves_test.ml)
compares the plan with reading a frozen frame first.

Resolved calls read directly from the caller into a fresh frame.
[The frame allocator](lib/ir_frame_stubs.c) has separate entry points
for direct calls and closures. Both check the destination range, copy
caller arguments with source checks and represent erased arguments
by unit. A closure also supplies an immutable prefix. No frame aliases
the caller, even on a tail call.

For a small nonempty frame, the allocator initializes just the local
slots before installing the parameters. Between allocation and the
last store it cannot call back or allocate. If a source index is
invalid, it fills the remaining slots with unit before raising.
A major frame starts fully initialized and uses `caml_initialize`
for references into the nursery. The [allocator tests](test/ir_gather_test.ml)
exercise valid and invalid transfers across the size boundary.
The [frame test](test/ir_frame_test.ml) forces a minor collection
inside a 300-parameter callee with a young caller argument or capture.

A closure holds its target, arity and an immutable array of captures.
Both the interpreter and the [native emitter](tools/ir_aot_values.ml)
create this representation directly. The host list interface converts
at the boundary. Saturation uses the array length.
Each resolved application site remembers the first named function
it calls with exactly the remaining arguments. The reference belongs
to the machine that resolved the site. An identical name object leads
straight to that function cell. All other names go through the machine's
string table without replacing the reference. This avoids repeated
writes when many different closures pass through one site. Each call
reads the cell's current state and the actual closure's captured values.
If the target has resolved code, the frame
takes the captured values first and copies the remaining operands
directly from the caller. This preserves argument order and keeps
resolved code private to the executing domain. The frame checks the
actual parameter count, even when a closure claims another arity.
First calls, host callbacks, partial and excess applications still
use lists. An excess application passes the list suffix to the result.
Instruction and expression dispatch pass the machine and frame
explicitly. OxCaml compiles the instruction walk as a loop with
`[@loop]` and inlines expression evaluation at a binding. A tail
call enters the same evaluator in tail position.
Clearing a dead slot consumes no fuel. [Probe.Calls](test/data/ir/Probe/Calls.lean) checks the
permutation and partial application paths against Lean. A separate
[IR test](test/ir_frame_test.ml) forces an overlapping jump and
rejects arity mismatches.

[Ir_value](lib/ir_value.ml) defines the values. OxCaml's collector owns all
storage and every value is treated as shared, so `isShared` is true and
`reset` never yields a reusable cell. A boxed scalar, a constructor
without fields, a machine word and an erased argument share the
representation of a Nat. A value is a [Lean_obj](lib/lean_obj.ml), the
layout compiled code uses. A Nat is a Zarith `Z.t` (an immediate, or
a custom block when big), a `String` an
OxCaml string, a constructor with fields a mixed block tagged with its
constructor index plus one (object fields, then the scalar area as raw words, Lean's
small scalars packed in them by byte offset, then one raw identity word).
The mixed-block header stores the scanned field count plus one in eight
bits. For Lean's largest constructor with 255 object fields, a fully
scanned block holds the fields at their usual offsets and a final pointer
to the raw words in a separate block. Both layouts keep the scalars and
identity outside the collector's scan. The [layout test](test/lean_obj_test.ml)
checks the boundary through promotion and compaction.

The identity word is the object's address to Lean (`ptrAddrUnsafe`),
claimed once. A constructor read from a compacted region is unpacked
one level into a fresh block that claims the compacted object's
address, so every view of one imported object is one object to Lean.
`Ir_value.same`, the pointer equality that comparisons and caches
short-cut on, compares these known addresses as well as physical
identity. Lean's budgeted equality charges for every pair it cannot
settle by pointer, and a budget's answer decides cache entries, so a
second view that compared as a different object changed how many
fresh names elaboration took (test/data/front/FreshIds.lean).

The interpreter and both emitters compute scalar byte offsets with
`Ir.scalar_byte_offset` before execution. At access time `Ir_value`
distinguishes offsets from the start of the payload (IR) and from
the scalar suffix (runtime helpers). It checks the lower bound before
subtracting the base and checks the remaining space without adding
the width to the supplied offset. For a mapped constructor, one
unboxed layout supplies the field count, suffix start and byte length
to the reader. The [frame tests](test/ir_frame_test.ml) exercise both
origins and the wide layout before and after saving and mapping.

Resolution computes the scalar word count and folds fieldless
constructors into immediate values. For a block, `Ir_value.map_ctor`
reads fields from the current frame into their final slots. The
allocator zeroes the scalar area once. The `ir_aot --values` backend
uses the same constructor operation.

For the experimental frontend, `ir_aot --select FILE DIR` reads one
IR name per line. [Layout](tools/ir_aot_layout.ml) checks that each
selected name has a body before writing files. Only selected edges
participate in grouping mutually recursive functions and modules.
[Code generation](tools/ir_aot_values.ml) calls selected functions
directly and leaves other definitions and constants with the current
machine. As in the interpreter, `Ir_code.direct_call` chooses eligible
externs and removes erased arguments. Generated units bind each primitive
once and read its operands with `Ir_value.leaf`. No domain shares a
machine or frame through those bindings.

A `UInt64` or `USize` local that a word primitive, a box, a scalar
store or a jump uses as a word is an unboxed `int64_u`. Its
arithmetic, shifts and comparisons compile to machine instructions;
64-bit arithmetic already wraps, and shifts take their count modulo
64 as Lean does. Scalar fields are read and written as bits
(`Ir_value.word`, `set_word`) and boxed with `box_uint64`. A compiled
function that compiled code calls directly takes its word parameters
and returns a word result as `int64_u` too, so a hash computed in one
function and masked in another never becomes a number on the heap (a
word at or above 2^62 would be a Zarith block). Its installer converts
at the interpreter's boundary, so interpreted calls and closures still
pass values. Anywhere else the local is converted to a value.
Hash-map and `PersistentHashMap` code is where these locals live:
hashes, shifts and masks.

Each linked program owns its compiled table. Before initialization,
[Ir_selection](lib/ir_selection.ml) compares every linked selection
with the generator's input, including its entire body. A named
selection records each defining module. A function may be omitted
only if both its module and its name are absent and no installed
body refers to it. A specialization provided by a different module
is still checked. The complete selection needs no additional traversal.
For a smaller closure the installer gathers all direct and partial
calls from the present bodies, whose bytes must match before any
registration. This lets LeanIR run from its own imports. The separate
`--emit --values` mode follows exported symbols and always checks
its complete graph.

An unselected callee may change implementation, but its signature,
body versus extern status and symbol must still match. A named selection
can call an extern whose implementation comes from a different root.
The installer checks its export binding when the provider is linked.
If both provider and implementation are absent, that binding may be
missing. A changed binding still fails. The call goes through the
runtime resolver and fails if the implementation is unavailable at
execution. The runner compares exact bytes emitted by the same OxCaml serializer with sharing disabled.
It never unmarshals the bytes. All checks finish before registration
because direct calls can bypass the table. This guards against stale
generated code. It does not authenticate the library.

Both paths charge `Ir_eval.step` before each executable instruction.
`Ir.tail_call` identifies calls whose return is folded into the same
step. Join declarations and reference count annotations cost no steps.
Use the runner only for trusted execution. Kernel replay never runs IR.

Everything else is a host value, one constructor each of the extensible
`Lean_obj.host`: arrays, byte arrays, closures, references, thunks, handles,
packed region objects, and floats (an OxCaml boxed float in a `value array`
would make it a flat float array). Each host extension carries one
boxed payload. Its fully scanned tag-zero block has two fields, the
extension slot and the payload. Tag 0 belongs to host values alone,
since constructor index c is block tag c + 1 (1 to 244), so `is_host`
is one tag test and `Ir_value.is_obj` one range test on the header,
even for the fully scanned wide constructors. Compiled constructors
(`Ctor_shapes`) put a placeholder at variant position 0; OCaml's limit
of 244 non-constant constructors leaves index 243 to the C stub.
`Ir_value.value` is abstract with the kind `value non_float`, so
arrays of values are pointer arrays.

Lean tasks can share a suspended computation. [Ir_value](lib/ir_value.ml)
stores its state in an atomic cell. The first domain to acquire its mutex
evaluates the suspension. Waiting domains recheck the cell after taking
the mutex, and every later read of a successful result is lock-free.
Region serialization uses the same force operation as the interpreter.
A compacted thunk already stores the result.

Lean's IR distinguishes an unboxed scalar from the object passed
through a polymorphic function or saved in an environment extension.
On a 64-bit target `UInt64`, `USize`, `Float` and `Float32` boxes are
zero-tag constructors containing a scalar word. The interpreter and
checked emitter share `Ir_value.needs_box`. A direct call reads the
declared result representation. Initializer publication and `evalConst`
exchange boxed objects. For example, a widget's hash in a pair needs a
box even if the number fits in an immediate. The compacted region oracle
passes lists of all four types between Lean and LeanOx in both directions.

`Ir_value.Integer` owns the signed interpretation. Lean stores a small
`Int` as an unsigned 32-bit pattern. The same scalar means −1 as an
`Int` and 4294967295 as a `Nat`. The positive `Int` 4294967295 has a
heap object instead. A host `BigInt` keeps heap integers distinct from
scalar Nats of the same magnitude. Above the Nat scalar range a Zarith
block suffices for both. `ptrAddrUnsafe` returns the full tagged word
for a scalar. Compacted regions store a heap number with the sign in
the used limb count, even when its magnitude fits a scalar.

Arrays are persistent ([Varray](lib/varray.ml), one
polymorphic module that compiled code shares): the newest version owns the buffer
and older versions record their differences, so linear use updates in
place, as Lean does for unshared arrays, and shared use stays correct
without reference counts. Reading or updating an older version gives it
its own copy with its differences applied, which is when Lean would
have copied; the newest version keeps its buffer. (Rerooting the family
instead, Baker's way, made every switch between an old environment's
extension states and the newest cost the distance between them.)
Arrays are shared across domains (references, task results, promises),
so updates and reads of older versions hold the family's lock, one
compare-and-set (a `Mutex` cost the compiled benchmark 12%). A read of
the version that owns the buffer, the common case, takes no lock: it
reads the atomic state, the element and the state again, and keeps the
element if the same `Root` is still there. An in-place update demotes
the version before it writes the buffer, nothing else writes an owned
buffer, and OCaml's atomics are sequentially consistent, so a changed
element is always seen with a changed state (the lock and its release
were 9% of busy time on Array.Lemmas; the mutants that skip the check
or write first fail test/varray_test.ml).
A frozen cell keeps its original extent and an immutable reader.
Element reads use that reader without locking. A pop changes only the visible length. The first
update or snapshot under the lock materializes the full backing store,
even through a shorter view. Publication follows successful decoding.
A failed read releases the lock so another operation can retry.

Each edit records its inverse. An assignment saves the displaced
value. A swap saves just the indices, since reversing the path swaps
the same pair again. Both use one lock acquisition and one version
transition. The root counts edits against the buffer. After as many
edits as the buffer's capacity (at least four), the next edit starts
a new family. This bounds a reversal by the capacity and amortizes
the copy over the preceding edits. [Array tests](test/varray_test.ml)
cover shortened views, failed reads, concurrent first updates and
reversals through mixed assignments and swaps. Without that bound,
old versions of `PersistentHashMap` nodes (32 slots) sat 40,000
differences away and initializing `Lean` took 80 s. The bound
brought that down to 0.55 s.

[Byte_vector](lib/byte_vector.ml) represents a byte array as either a
string from the host or an immutable prefix of a growable buffer. Only
one child can claim the first unused byte of a prefix. The claim is
atomic and the child becomes visible only after the write. A competing
child copies exactly the parent prefix. No reader or copy operation
accesses the unused suffix. When the buffer fills, the next child grows
it geometrically up to the host string limit. A linear chain of pushes
therefore takes linear total time. Extending an older, already claimed
version costs a copy.

Size and indexed reads use the prefix directly. A consumer needing a
string, including region export and byte-array identity comparison,
gets a cached immutable snapshot of exactly those bytes. Concurrent
readers may compute identical snapshots. Arbitrary byte replacements
still copy.

Strings are native OCaml strings, except those built by appending.
Lean appends in place to a string that nobody else holds, and Lean
programs rely on it. The `lean` command itself reads every source file
with `String.fromUTF8Lossy`, one `String.push` per character. A copy on
every append made that quadratic: 18 GB of copying for a 191 KB file,
most of it allocated straight into the major heap. `String.push` and
`String.append` therefore produce a `Text` host value once the result
reaches 1 KiB. A `Text` is a `Byte_vector` prefix, extended by
`Byte_vector.extend` like a byte array, so a chain of appends takes
linear time and a version that has already been extended copies.
Readers see it through `to_string`, which takes its snapshot once.
`is_string`, `classify`, `address` and `share_common` treat it as a
string. Other string updates still copy.

[Ir_runtime](lib/ir_runtime.ml) resolves extern functions over these values.
A family chooses its operation during resolution, so an operation it
lacks is counted as open. [Ir_primitive](lib/ir_primitive.ml) describes
operations that take one, two or three values without a machine context.
This includes effects on objects passed in, such as writing a reference.
[Ir_text](lib/ir_text.ml) groups UTF-8 string, byte array and slice
operations. It supplies the same typed primitives to the interpreter
and generated modules. Slice offsets are byte offsets. The parent
slice can be mapped, so `field_of` decodes its payload and offsets
before inspecting their representation. The five-argument comparison
and slice copy use the general adapter.

For a direct call to a known primitive, [Ir_code](lib/ir_code.ml)
removes erased and `void` operands once using the declaration. The
instruction reads the remaining operands from the frame through
`Ir_value.leaf`. Only the immediate check is inlined. For blocks,
the reader leaves mapped constructors in place and passes the
tag of a mapped leaf to the same decoder used by `view`. That
decoder handles strings, big numbers and arrays. Primitives use the same tag,
field and scalar accessors for mapped and heap constructors. This
also lets an array or reference keep the original value when the
primitive only stores it. A call through a closure or by name uses
the same function through the general extern adapter, which still
materializes a one-level view. IR bodies, compiled
overrides, initialized constants and arity errors keep their ordinary
dispatch and diagnostics. The instruction costs the same step as before.

[Ir_word](lib/ir_word.ml) implements all ten machine word types. Values
on the interpreter stack have the same representation as their unsigned
bit pattern as a Nat. The arithmetic itself uses native 64-bit operations.
The low bits give wrapping results at every width. Division, comparison
and arithmetic right shifts read signed operands through sign extension.
An integer converted to `Float` rounds directly to double. For `Float32`
the conversion preserves a guard bit and whether any lower bit was set,
so a double rounding cannot turn a near miss into a tie.

[Ir_profile](lib/ir_profile.ml) reads Lean's profiler options through
the compiled getters. Each machine remembers the last immutable options
object and its setting. Each action charges its full duration to its
parent as child time and records only its own time. A suspended fiber
takes the current frame with it so unrelated work on that domain
cannot become a child. Individual reports go to the current Lean
error stream. A mutex protects the process-wide category totals.
Display takes an immutable snapshot and writes it to process stderr
after releasing the lock. Simultaneous workers can overlap in time.

[Ir_os](lib/ir_os.ml) is the operating system as Lean's `IO` sees it:
handles and the standard streams, paths, directories and metadata, the
environment, clocks, the platform and the build constants. `IO.appPath`
captures the executable's absolute path at startup so a later directory
change or runner replacement cannot break discovery of a sibling solver.
A handle reads
ahead like C's `FILE`; each domain has its own current streams, as each
thread does in Lean. Errors are Lean's own: [a small C stub](lib/ir_os_stubs.c)
classifies an errno with the constructor and text Lean's runtime gives
it, from a table read out of Lean's runtime and keyed by errno name, and
supplies nanosecond `stat`, the clocks, `flock` and the target triple.

[Ir_environment](lib/ir_environment.ml) coordinates access to the process
environment across IR domains. A short lock protects reads and updates.
Child launches can overlap. Each registers before copying the environment
and stays registered through `posix_spawnp`, which can read the parent's
`PATH`. A pending update stops new launches and waits for current launches
to return. Running children hold no lock. Native libraries accessing the
environment independently do not participate in this protocol.

Child processes start with `posix_spawn`, which is safe while other
domains run, unlike `fork`; a program that cannot run, or a directory
that cannot be entered, gives a child that reports it and exits with 255,
as Lean's does. Lean closes a child's taken standard input when its last
reference goes; its own code takes the input only to write it and drop
it before reading the child's output, so here the taken input closes when
the parent first reads that output or waits for the child. Host objects
such as handles extend `Ir_value.foreign`, an open type, so each module
adds its own without touching the value type. IO heartbeats are
[Ir_heartbeat](lib/ir_heartbeat.ml): a domain counter that every fresh
constructor and partial application increments, in the interpreter and
in compiled code alike. As in Lean, a job starts at zero and keeps its
count across suspensions, and forcing a thunk does not count toward the
forcer. Runtime primitives do not count, so limits trip a little later
than in Lean, never earlier. Mathlib depends on them tripping: instance
searches cut short by synthInstance.maxHeartbeats recover, and without
the cut Mathlib.Algebra.Star.ZeroHom ran for a day. The kernel keeps a
separate task counter.

[Ir_system](lib/ir_system.ml) serves synchronous Unix queries from
`Std.Internal.UV.System`. Paths, clocks and error conversion use the
same operations as `IO`. Environment and account queries read the
current process on each call. Group records carry an unboxed 64-bit
ID after the name and members, while user records have optional boxed
IDs. The [Unix resource calls](lib/ir_resource_stubs.c) return the
sixteen UInt64 fields of `RUsage` as one scalar block, with CPU times
in milliseconds and peak RSS in KiB. Priority calls follow Lean 4.36
in narrowing the process ID to 32 bits and checking the signed priority
before narrowing it. On Unix, direct calls to the Windows time zone
database return Lean's two operation-specific invalid argument errors.

[Hardware queries](lib/uv/hardware.ml) read the same libuv archive as
the pinned toolchain. The [Unix binding](lib/uv/stubs.c) copies the
public libuv 1.x records before freeing each native array. CPU times
are five UInt64 fields in milliseconds. The speed follows the model
and times in the scalar section. Interface records keep libuv order
and share IP conversion with DNS. The [probe](test/data/ir/Probe/Hardware.lean)
compares stable fields and hashes the complete interface list.

Process titles use the same binding. Like [Lean 4.36](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/uv/system.cpp#L23-L48),
the getter uses a 512-byte buffer. Setters for titles and environment
variables share the embedded NUL check. The host controls argument
storage. When libuv has no writable argument buffer, both operations
report its error through `IO.Error`, as in stock `lean --run` on macOS.
Without the archive all eight calls stay unresolved.

The [IR probe](test/data/ir/Probe/System.lean) compares per-process
facts against Lean's other APIs inside each runner, then compares
stable observations between the runners.

[Decode](lib/decode.ml) is the one decoder of Lean's `Name`, `Level`,
`Expr` and `ConstantInfo` into kernel declarations, a functor over a view
of Lean objects. `Olean_decode` applies it to compacted objects addressed
by pointer (the `native` loader, `olean_write`); [Ir_kernel](lib/ir_kernel.ml)
applies it to runtime values, packed or built. (`leanox check` reads
`.olean` files through the flat store, `olean_store.ml`, a separate
decoder tuned for that path.)

The kernel bridge ([Ir_kernel](lib/ir_kernel.ml)) answers Lean's
`addDeclCore`, `addDeclCheck` and explicit `addDeclWithoutChecking`.
[Ir_kernel_decl](lib/ir_kernel_decl.ml) uses the same signature and
value checks as the substitution checker. Ordinary definitions,
including standalone partial definitions, check before insertion.
An unsafe definition or a mutual block first checks every signature
against the original environment. Members of a block have distinct
names and share their universe parameters and safety annotation.
Lean's persistent `Kernel.Environment.add` builds a private extension.
All members are visible to the bodies. Only a successful check
returns the extension. An open body can never be decoded as a closed
one, even through a reference from an earlier member.

For unsafe inductives a field such as `Unit → m (Stream m)` mentions
the family but returns an application of a local type constructor.
That occurrence affects the recursive and reflexive flags. It supplies
no induction hypothesis. Direct recursive fields still supply hypotheses.
For unsafe declarations, the written type determines whether a nested
inductive application is visible. An array of `IO.Ref Tree` introduces
array and list recursors. Unfolding the reference alias would incorrectly
introduce recursors for the reference implementation and its proof field.
The source checker and binary replay both use `Recursor.analyze` for
these unsafe families. Replay checks the rules independently in Nbe.
Safe families retain the positivity check and reject this pattern.

[Ir_kernel_env](lib/ir_kernel_env.ml) looks up constants in Lean's kernel
environment by their original `Name`. Each domain owns the decoder,
its arena, the reverse map to Lean names and the cache keyed by
`ConstantInfo` identity. Only Lean values move between domains.
Decoded terms never leave their arena, so each arena can number them
consecutively. The internal name with no components decodes back to
`Name.anonymous`. A single empty component is quoted by `Env.name_part`
and stays distinct. Runtime declarations can use both. File entries
still require a nonempty key matching the declaration. Lookups first
consult the supplied environment, even when a worker has already
decoded a constant with that name. The
decoder shares the logical fields of a constant between
the kernel and elaborator. The kernel keeps the outer binders for
recursor generation. Only the elaborator collects argument names,
nested binder information and source group membership. The
pinned primitive declarations are immutable and shared after a single
initialization. Imported constants precede the
ones being added (kernel `line`). A safe declaration may not use unsafe
or partial constants. Primitive dependencies (`Nat.add`, …) must equal
Lean's `Init`. The bridge constructs the four quotient constants at
`init_quot`. Both addition APIs validate inductive and quotient
packages. LeanChecker replays one quotient declaration for each of
the four constants. The kernel environment's `quotInit` flag records
successful package installation, so later requests reuse that environment.
The presence of a name alone cannot authorize reuse. Unsafe inductives relax positivity while retaining checks
on field types, constructor results and recursors. LeanOx also guards
against replacing an existing constant on explicit unchecked insertion.

[Ir_kernel_error](lib/ir_kernel_error.ml) keeps the constructor tags
and fields of Lean's `Kernel.Exception` together. A rejected declaration
can replay inference with the query syntax table and its own universe
parameters. [Ir_kernel_diagnostic](lib/ir_kernel_diagnostic.ml) follows
the failing subterm through binders, reconstructing Lean's local context
with the original names, types, binder annotations and let values.
Replay can refine a rejection and can never accept the declaration.
Some failures still return `Kernel.Exception.other`.

[Ir_inductive_error](lib/ir_inductive_error.ml) replays failed
inductive signatures in two stages. It checks the family types against
the input environment, then checks constructors with all family names
in a private extension. This lets Lean shorten those names in error
messages. It uses the same telescope code as recursor generation to
reconstruct the locals from Lean's nested-occurrence scan and the
fields of earlier constructors. No constructor or recursor is inserted
by replay. The normal success path still validates the complete block
before publishing any of it.

Both environment APIs distinguish unchecked addition, ordinary checking
and checking with an `IO.CancelToken`. For an ordinary declaration the
bridge tests the token after name, universe parameter and closedness
checks, before type inference. A pending interruption cannot replace a
more specific header error. An unchecked addition has no token.

[Ir_kernel_scope](lib/ir_kernel_scope.ml) applies a declaration's
heartbeat limit against work already done in the current task.
Zero lets the check proceed without a limit. Each checker charges
the larger of reduction and inference steps or fresh scratch terms.
Steps can stop a reduction in progress. Allocation is sampled when
the checker returns or raises, before publishing an extension.
All signatures and bodies in a mutual block share that allowance.
The compiled front end gets `Kernel.Exception.deterministicTimeout`
on exhaustion. The standalone proof checker keeps its own fuel.

The same bridge passes both checked entry points' `maxRecDepth` to
the substitution checker. Lean 4.36 scales a nonzero argument by 16
in machine-word arithmetic. A call to inference, weak-head reduction
or conversion borrows a level and returns it on success or exception.
Consecutive binders of the same kind share a level. Following the next
head of a reduction also stays at the same level. A request to reduce
a subterm such as a recursor's major premise borrows another. Each
checker owns its counter. Siblings and other tasks retain their allowance.
[Probe.Depth](test/data/ir/Probe/Depth.lean) checks the boundary,
an unlimited call, a chain of type aliases and the scaling wraparound.
Optimized reductions can take a different number of levels from Lean.

Each top-level IR call and submitted task starts at zero. A suspended
fiber saves its count and restores it on resumption, as exercised by
the [task test](test/task_budget_test.ml). The units are local to
LeanOx. Exact cutoffs can differ from Lean, whose kernel takes
different reduction steps. Standalone kernel queries and general
runtime allocations are still unmetered. Polling for cancellation
during inference remains open.
[Probe.Declarations](test/data/ir/Probe/Declarations.lean)
compares exceptions and environment visibility with the pinned kernel.

[Random kernel comparisons](tools/kernel_fuzz.py) generate questions
with stock Lean. [Recorder](tools/fuzz/Recorder.lean) encodes a
successful numeric reduction as an equality by reflexivity and also
tries the next number as a negative control. The driver selects each
kernel mode of slean's numbers generator separately. A digest printed
by a generator is never evidence of a check. Every mode must yield
recorded questions. Diagnostics on constructors and recursors count
against their enclosing declarations, indexed by dotted name prefixes.

[Ir_kernel_query](lib/ir_kernel_query.ml) implements `Kernel.check`,
`Kernel.whnf` and `Kernel.isDefEq` with the substitution checker.
Each call owns its terms, local definitions and syntax. It follows
`FVarId` references through the supplied local context, including let
values. Only the input decoder can resolve free variables. A variable
absent from that context stays neutral during reduction. Its type is
`Null`, so inference fails if it needs that type. Typed locals retain
their direct pointer through OxCaml's `or_null`. Imported declarations
use a closed decoder in the same arena. A side table
records the source expression for each binder. Substitution and
lambda inference carry the source to the new binder, even when two
binders have identical kernel children.
[Ir_query_syntax](lib/ir_query_syntax.ml) gives an annotated occurrence
its own id, sharing its kernel node with the underlying expression.
It retains the original metadata maps across substitution. For a
query, a let-bound local carries both the declared type and its
definition. At the end of a lambda or let telescope, the syntax hook
performs Lean's limited beta reduction of the inferred type. A let is
rebuilt only if that type still mentions the local. The same operation
that closes the binder detects that dependency. [Queries](test/data/front/Queries.lean)
also checks the recursor beneath a symbolic sum. Only ordinary
conversion may abbreviate that sum by its next successor. Weak-head
reduction consumes the outer annotation. Lean's constructors rebuild
the answer with its names, annotations and cached flags. The checker
has no IR evaluator for proofs. The flat store has no syntax table.

Inductive declarations ([Ir_inductive](lib/ir_inductive.ml)): the
constants are built as Lean values with Lean's binder names, as Lean's
`add_inductive_fn` does (`motive`, `t`, the fields, `field_ih`), over a
small builder of locals and binding that calls Lean's own `mkForallEx`,
`mkInductiveValEx`, `Name.appendAfter`. What needs the kernel (the
eliminating universe, K, recursive/reflexive/nested) comes from LeanOx's
`Recursor.generate`, and LeanOx's kernel then checks the whole block, its
recursors against its own construction, so the builder is presentation
and is not trusted. A nested occurrence (`List Tree` in a constructor of
`Tree`) is a family of its own, built on the occurrence with the nested
type's constructors instantiated, in the order LeanOx's kernel finds
them, rather than Lean's detour through auxiliary types renamed back:
the constants are the same (`Tree.rec_1`, `motive_2`). As in Lean's
kernel, an inductive type is reduced to whnf before each binder, so
indices may sit behind a definition (`ObjectProperty C := C → Prop` in
Mathlib); constructor types are read syntactically.

Installation order matters too. Lean writes the private constants by
traversing the environment's persistent hash map. Entries that share a
bucket can retain insertion order. Ordinary blocks install all types,
all constructors and then all recursors. A block with nested occurrences
installs each declared type with its constructors and recursor, followed
by the auxiliary recursors. In the [declaration test](test/data/front/LeanDeclaration.lean),
`Count.Step.rec` and `Count.Batch.parts` share their low ten hash bits.
Interchanging them changes the private declaration order.

Substitution can turn a constructor's field type into an application
such as `(fun _ => Tree) key`. For the minor premise the builder keeps
the original field type. To determine the induction hypothesis it
contracts the head application as it opens the field's binders.
[Ir_beta](lib/ir_beta.ml) shares argument collection and de Bruijn
substitution with the metavariable traversal. That traversal also
expands lets. The builder only exposes the head lambda. The ordinary
kernel still generates and compares the complete recursor and its
computation rules. The [client proof](test/data/front/Basics.use.lean)
reduces through two nodes of a two-argument family.

`mkCasesOnImp` is built the same way; the elaborator
adds the result as a definition, which the kernel checks.

`evalConst` ([Ir_env](lib/ir_env.ml)) decodes the IR the compiler
stored in the environment (`Ir.Decls`, the decoder of `.ir` files, over
runtime values) and adds it to the running program with what it calls.
Compiled code stands for a declaration only if the environment has the
declaration from the module the program compiled it from. A name keeps
its declaration once declared, since closures and evaluated constants
refer to it by name; Lean reuses names across environments (each
`#eval` compiles its own `_eval`), so a declaration that differs from
the program's, and whatever calls it, is declared under a fresh
version of its name. `runInit` runs the initializer of an imported
declaration whose module the program does not have, the same way, and
gives the declaration the value (`context.set_initialized`), as module
initialization does for the program's own modules.

A nullary `evalConst` reads an imported initializer's published value
first. If Lean's regular init attribute identifies a declaration whose
initializer has yet to run, the call returns Lean's `Except.error`.
This lets an attribute handler recover when applied in the defining
module. The initializer never runs a second time.

The [source runner](tools/Run.lean) tokenizes frontend arguments and
passes each option to Lean's `ShellOptions.process` for validation,
early exit and changes to compiler options. A single alias table supplies
both long and short spellings. Long-only options keep their internal
codes private. For `--print-prefix` and `--print-libdir`, Lean's
`shellMain` derives the installation paths from the running executable
via `IO.appPath`, independently of the search path for imports.
The scanner accumulates file operands
while processing options, so Lake can give the source path first and
`--setup` last. At `--` it appends the untouched arguments. At `--run`
it passes the remaining arguments directly. A parameter ends a short group and takes
the rest of the group or the next argument. A partially consumed group
at `-r` remains in the file list, matching the upstream option scanner.
The shell passes plugin paths and explicit symbols to Lean unchanged.
Only the runner's `--plugin-ir` bindings can select an IR initializer.
`LeanOx.run` prepends
`--run` to the same `LeanOx.shell` entry so postponed compilation is
disabled and program arguments remain untouched. Only options backed
by the interpreter are exposed. The `runMain` extern uses the same
environment lookup as `evalConst`. If the requested declaration is
missing, an unrelated linked definition such as Lake's `main` cannot supply it. Lean checks
the source signature before emitting IR. The interpreter passes the
argument list when present, followed by the world token. Successful
`Unit` and `PUnit` results already represent exit status zero. An IO
error prints Lean's diagnostic and returns one. The CLI's named entry
uses the same calling convention and trusts the requested signature.

Compacted regions (`.olean` parts) are read in place, as Lean maps
them. `Lean.CompactedRegion.read` ([Ir_region](lib/ir_region.ml)) loads a
part read-only. Concurrent reads share the published mapping. Each
read acquires one reference under the registry lock. Only the last
free removes the path, so other tasks can still resolve dependencies.
Packed values keep their mappings alive independently of the registry.
The loader returns the root as
`Ir_value.Packed`: a region and a byte offset. The evaluator reads a
packed object's tag, fields and scalars straight from the bytes, a field
being another packed object or a boxed scalar; nothing is decoded ahead.
Runtime functions receive their arguments through `Ir_value.view`, which
decodes one level (a constructor with packed fields, a string, a big
number, or an array read from the region until first updated); deeper
reads go through `tag_of`/`field_of`/`u64_of`, which decode leaves and
leave constructors packed. The file base resolves serialized pointers
and may repeat across files with the same key. For `ptrAddrUnsafe`,
caches and compaction, each mapping reserves its own aligned range
once. The runtime identity is that base plus the object offset, even
for an unpacked constructor or array view. These identities are 0 mod 8.
Fresh heap addresses are 4 mod 8. A `.server` or `.private` part resolves pointers
into the parts it depends on. Reading every part of `Init`, `Std` and
`Lean` and walking their constant names takes 1.64 s on one domain and
0.16 s on eight, with memory equal to the files; decoding everything
eagerly took 28 s and 9.4 GB.

By default a region is then translated once into a frozen image
([Ir_image](lib/ir_image.ml), [image_stubs.c](lib/image_stubs.c),
[FROZEN-IMAGES.md](FROZEN-IMAGES.md)): its objects become ordinary
OxCaml values outside the collected heap, with the `NOT_MARKABLE`
colour, so the collector never marks, scans, moves or frees them, and
a field read is one load with no `Packed` view. Constructors take
`Lean_obj`'s layout with the identity their views would claim, strings
are OxCaml strings, and arrays and big naturals are `Image_array` and
`Image_nat` host blocks that `view` and `leaf` decode as they decode
compacted ones. The invariant: an image points only to image blocks,
immediates and static constructor slots, and nothing writes to it.
A region is translated only when its dependencies are images; one the
translator refuses (a scalar array, a thunk, a constructor of more
than 254 fields) is read in place, and so are its dependents.
`LEANOX_IMAGES=0` reads every region in place. Translating `import
Lean` takes about 1 s on one domain and 0.44 GB of private memory;
the Lean package builds about 5% faster with images.

`CompactedRegion.save` (the same module) writes a value's object graph
with `Compact_write`, the writer LeanOx's own `.olean` output uses, at the
address Lean derives from the key's hash, walking the graph once and
sharing by identity. A `Compactor` remembers what earlier parts of a
module wrote, so `.server` and `.private` parts point into them. Lean
imports the `.olean` files Lean's front end writes on LeanOx.
[The front-end test](test/front_end.py) runs Lean's front end on LeanOx
over [fixtures](test/data/front) through [Ir_compile](lib/ir_compile.ml),
compares the messages with `lean -o` byte for byte and compares the
public and full declaration views with the same comparator as the
bootstrap. Stock Lean then imports both `.olean` files and checks the
output of each client. A fixture may import modules
Lean compiles first (`InitUse` imports `Inits`, whose initializers run
through `runInit`).
The [query fixture](test/data/front/Queries.lean) distinguishes
locals by their free variable ids even when their user names agree.
The [SAT fixture](test/data/front/Sat.lean) checks DIMACS output for
large atoms separately from the solver and the bit-vector proof.
The [bit-vector probe](test/data/ir/Probe/Bitvectors.lean) compares
the computed hash fields of nested expressions with stock Lean.
It exercises all ten constructors, every unary and binary operator
and a 130-bit constant. The ordinary frontend suite also checks the
`omega` and `grind` examples below against installed dependencies.
The [declaration fixture](test/data/front/LeanDeclaration.lean) defines
two mutually inductive types and a pair of mutually recursive functions.
Its [client](test/data/front/LeanDeclaration.use.lean) checks the
generated recursors, rewrites with the imported theorem and reduces
a concrete tree.

[The library build](test/init_build.py) uses the same
[front-end comparison](test/frontend_oracle.py). The [stage planner](test/bootstrap_stage.py)
sends each round of newly discovered source paths to the
[OxCaml scanner](tools/check_headers.ml) in one batch. Domains parse
headers independently. Documentation commands end the scan before the
body. Results follow input order and use Lean's dependency JSON format,
including a row for each failure. Only the work list is deduplicated.
The ordered import lists keep external and repeated dependencies,
including both implicit imports of Init. A missing header or a parser
error fails the build. Independent modules run in separate processes.
After a compilation failure, the driver compares successful branches
and previously verified dependencies. It excludes failed and blocked
jobs even when their files remain from a previous build. Only complete
builds can publish a stage or run clients.

With `AOT=1`, the Make source targets pass Dune's checked executable
to the same driver. [The generation rule](tools/aot/checked/dune)
owns a directory because the set of OxCaml units depends on the IR
call graph. The installed Lean library is outside Dune's source tree.
The rule therefore rereads it on each requested build and lets Dune
compare generated files by content. Ordinary builds leave this rule
disabled. The runner still checks each linked input before execution.

The [build queue](test/bootstrap_queue.py) walks the graph in reverse
topological order. Each module's priority is its estimated cost plus the
largest priority among its direct dependents. Source bytes estimate
compilation work. One average file's worth of bytes per module accounts
for process startup. The coordinator submits only enough work to fill
free slots, so a newly ready module on a long chain can run next.
A module becomes available to its dependents after both compilers succeed
and their messages agree. Failed imports block their descendants while
independent modules continue.
Each side imports the modules it wrote. `--installed Init` selects a
shared base library and refuses a local copy that would shadow it.

After comparing logical declarations the driver checks executable
declarations from both formats with `compare_modules --ir`. [Ir_compare](tools/ir_compare.ml)
uses the same decoder as the evaluator on both trees. It compares
ordered imports, exported symbols, initialization actions and every
decoded function or extern in order. It ignores storage addresses,
object sharing and fields the evaluator does not decode. This is a
comparison of the interpreter's inputs. It executes no IR and does
not establish correctness of either compiler. Files without a module
header contribute their embedded IR. A selected compiler stage
undergoes the IR comparison again, including older manifests that
predate the check. The negative test swaps executable code while
preserving identical logical declarations.

For a full-source comparison, [bootstrap_stage](test/bootstrap_stage.py)
records the toolchain and a SHA-256 digest per module over both trees'
sources, three object parts, IR and IR signature. The driver removes
stale outputs before each compilation and publishes the manifest
after the library comparison succeeds. An explicit `--extend DIR`
requires a subset closed under imports and a different output directory.
The driver checks the copied files against the pinned sources and
recorded digests before compiling dependents. It compares the entire
graph again and checks the reused digests before publishing. Examples
and clients always run again. This detects changes to trusted local
artifacts. An earlier stage can come from another LeanOx revision.

`make std-collections` tests the hash set and tree set dependency
chains this way, then runs the same client against both outputs with
stock Lean and checks the LeanOx roots with the separate proof checker.
`make std-lemmas` runs the same sequence on the larger lemma closure.
The [proof client](test/data/front/StdSetLemmas.use.lean) checks
both explicit lemma applications and simplification.
`make std-sets` builds the complete set imports. The
[client](test/data/front/StdSetRoots.use.lean) exercises iterator
lemmas, decidable equivalence and bounded tree slices. The same
client runs under `make bootstrap-sets`, which adds `Init` as a
source root and removes the installed base from the dependency
exclusions. Each compiler then consumes its own generated `Init`.
`make bootstrap-data` adds the full `Std.Data` import. Repeated
`--client` options run both the set client and a
[data client](test/data/front/StdData.use.lean) with stock Lean.
The latter checks that two extensional maps agree on repeated keys,
parses integers from a byte slice and proves signed parsing correct
for decimal representations of natural numbers. The standalone
checker reads each resulting root with the store cache disabled.
`make bootstrap-std` adds `Std` and a [third client](test/data/front/Std.use.lean).
It proves a bit-vector identity using a simplifier lemma from `BVDecide`,
checks calendar arithmetic across a leap day and exercises IPv4
round-tripping and rejection. Each client imports the corresponding
build in a fresh stock Lean process.
`make bootstrap-environment` continues through `Lean.Data.Json` and
`Lean.Environment`. Its [client](test/data/front/LeanEnvironment.use.lean)
decodes a name from JSON and retains two versions of a persistent map.
After adding an axiom to an empty kernel environment, it checks the
old and new views and the exception on a duplicate addition.
`make bootstrap-lean-data` adds `Lean.Data` and its
[client](test/data/front/LeanData.use.lean). The client converts a
file offset after a Greek letter and a supplementary Unicode character
into an LSP position. It checks the UTF-16 column and the inverse UTF-8
offset after JSON-RPC serialization. Inserting that column into a name
trie changes the longest matching prefix only in the new version.
The [parser client](test/data/front/LeanParser.use.lean) for
`make bootstrap-parser` parses and reprints terms, tactics and commands.
It also checks rejection of incomplete input and trailing tokens.
The [command client](test/data/front/LeanCommand.use.lean) for
`make bootstrap-command` checks that a local universe disappears
when its scope ends. It elaborates a definition in a namespace,
infers its type in the updated environment and proves its value
outside the namespace.
The [frontend client](test/data/front/LeanFrontend.use.lean) for
`make bootstrap-frontend` passes the previous snapshot to
`IO.processCommandsIncrementally` across two edits. It replaces
a definition with an ill-typed one and then corrects it. The old
definition and the temporary diagnostic must disappear. A proof
in the final edit uses both the retained and replacement definitions.
The [simp client](test/data/front/LeanSimp.use.lean) for
`make bootstrap-simp` imports `Lean.Elab.BuiltinCommand` and
`Lean.Elab.Tactic.Simp`. It exports a definition, opens a theorem
for a single example and runs `simp only` on a goal and a hypothesis.
Both builds must reduce the exported definition to the same value.
The [arithmetic client](test/data/front/LeanOmega.lean) for
`make bootstrap-omega` exercises `omega` on natural division,
integer inequalities and remainders. The bootstrap driver's
`--example` option runs a stock client against both dependency
trees and also compiles the client with each frontend. The module
comparison then checks the generated proofs. The Make target checks
the resulting LeanOx module with the store cache disabled.
The [importing client](test/data/front/LeanOmega.use.lean) uses the
proof of both word bounds to build a pair of `Fin (2^64)` values from
a `Fin (2^128)`. It evaluates inputs on either side of the first
carry and at the largest possible input.
`make bootstrap-declaration` adds `Lean.Elab.Declaration` and the
mutual recursion example. The driver builds all examples before
running the `--client` files, so the declaration client can import
the examples from the two generated trees.
`make bootstrap-deriving` adds `Lean.Elab.Structure` and
`Lean.Elab.Deriving`. The [example](test/data/front/LeanDeriving.lean)
extends a chunk with a worker number, proves that moving work preserves
the chunk and derives instances for both structures. The
[client](test/data/front/LeanDeriving.use.lean) uses the equality proof,
checks the inherited fields through JSON and tests ordering and hashing.
`make bootstrap-tactics` adds `Lean.Elab.Parallel` and seven tactic
modules. The [example](test/data/front/LeanTactics.lean) proves how
the count and cost of two batches combine. In `MetaM.par'` two jobs
assign different values to the same initially open metavariable and
another throws an exception. Both frontends must collect results in
input order and leave the original metavariable unassigned. Stock
Lean [imports the result](test/data/front/LeanTactics.use.lean) and
reruns the computation.
`make bootstrap-bvdecide` adds `Lean.Elab.Tactic.BVDecide`.
The [SAT example](test/data/front/Sat.lean) exercises incremental
solving, congruence with uninterpreted functions and the LRAT path
for a carry identity. It checks the diagnostic for the sole unsigned
eight-bit counterexample to `x + 1 > x`. The [stock Lean client](test/data/front/Sat.use.lean)
uses the imported identity to prove that doubling is a left shift.
It prints the axioms of both theorems. Each uses a native verification
axiom generated by Lean. During independent replay the kernel accepts
these declarations as axioms and keeps IR execution disabled.
`make bootstrap-grind` adds `Lean.Elab.Tactic.Grind`. The
[example](test/data/front/LeanGrind.lean) combines quantified rules,
congruence and natural number arithmetic to show that splitting a
batch preserves lookups and keeps tickets distinct. A third proof
normalizes a polynomial for the offset of a grid cell. A
[stock Lean client](test/data/front/LeanGrind.use.lean) specializes
the first two results, rewrites with the third and lists the axioms
of each proof.
`make bootstrap-all-tactics` adds the `Lean.Elab.Tactic` umbrella.
The [cache example](test/data/front/LeanAllTactics.lean) uses
`split`, `solve_by_elim`, `injection` and a focused `conv` rewrite.
Its [client](test/data/front/LeanAllTactics.use.lean) evaluates a hit
and a miss, uses the two-job theorem and lists the proof dependencies.
`make bootstrap-elab` adds `Lean.Elab` and compiles
[Scheduler.lean](proofs/Scheduler.lean), the same source that Dune
uses to generate the OxCaml bindings. The bootstrap takes example
paths directly and derives client and module names from each filename.
Stock Lean [imports the scheduler](test/data/front/Scheduler.use.lean)
from each build. It checks the three demo ranges and proves that
the worker owning a live index is unique. The client reports
`propext` for coverage and `propext` and `Quot.sound` for ownership
and disjointness.
`make bootstrap-meta` adds `Lean.Meta`. Its
[example](test/data/front/LeanMeta.lean) opens two lambda binders,
checks which local variable the body refers to, then increments that
variable with `replaceSubexpr` and type checks the result.
The [client](test/data/front/LeanMeta.use.lean) imports the metaprogram
and checks the resulting function on pairs of distinct arguments.
`make bootstrap-lean` adds the compiler, server and top-level Lean module.
[LeanRoot](test/data/front/LeanRoot.lean) defines a round-robin increment
and proves its bound for a nonempty pool. The [client](test/data/front/LeanRoot.use.lean)
checks the imported IR declaration with `Lean.IR.findEnvDecl`, runs the
function and specializes the proof. This comparison still starts from
the pinned toolchain's IR for the frontend. After the library has
passed declaration comparison, `init_build.py` switches the interpreter's
library search root to the rebuilt tree for the examples.

`ir_run --compile SOURCE OUTPUT` links and initializes Lean. It resolves
`lean_shell_options_mk`, `lean_shell_options_process` and `lean_shell_main`
by exported symbol in that IR tree. The host passes the output path and any
`-Dname=value` options in order, then the source path. Lean owns the option defaults, module name,
frontend invocation and diagnostics. The option processor can return
an exit status directly. The shell uses the same IO error path as main.
No separately compiled Lean entry module is needed.

The [Mathlib driver](test/mathlib.py) assembles a temporary source
tree from the checkout and its Lake packages. The bootstrap queue
retains external Lean imports and builds the selected source closure
in two separate trees. The driver scopes compiler options by library
and exposes the widget sources that `include_str` reads. Header comparison
checks all flags independently of the compiler builds. Selecting
`Mathlib.Basic.Complex.Basic` also compiles the MathlibComplex client
against each tree and compares the generated proofs, including a
`ring` proof about the real coordinates of a complex product.

If a Mathlib branch fails, the queue still compares declarations and
IR for every successful module. With `--audit-partial`, the driver also
checks that every local dependency succeeded. It imports the maximal
successful roots together in stock Lean on each tree, compares the
output and replays the LeanOx tree without a cache. Failed or blocked
jobs contribute no roots, even if older artifacts remain on disk.
The original build still exits with failure.

For third-party builds the stage manifest records the installed library
names, compiler options by library and hashes of shared resource files.
The Mathlib driver supplies both widget directories. An explicit
`--extend` requires the same inputs and checks each copied source and
compiler product before use. Only imports from declared installed
libraries can lie outside the recorded subset. Full toolchain stages
still require every requested module to succeed.

[bootstrap-shell](test/bootstrap_shell.py) reuses a verified Lean
compiler tree. The direct compiler entry compiles Run.lean. This shell
compiles Run.lean into a fresh directory. The second shell compiles
LeanRoot.lean. All three LeanOx processes run with PATH pointing to
the null device. Each compiler reads imports from its own stage.
Both shells pass declaration and IR comparisons before use. Stock
clients import both products and LeanOx checks each generated root
with caching off. The shell is a module
with a separate Run.ir, so its outputs stay outside the compiler tree.
This keeps the compiler's exact IR membership check intact.

`--compiler-stage` selects the compiler separately from the module
search path. The driver verifies the exact Lean import closure against
the saved comparison before linking and rejects extra IR companions.
Every module is a new job. Only the compiler reads IR from the previous
stage. Both output trees use their own freshly produced imports. The
stock frontend provides the reference build in each stage.

The direct compiler entry reads its complete import path from `LEAN_PATH`.
The bootstrap sets only the fresh output directory. Partial builds and
standalone fixtures explicitly add the pinned installed library.
The compiler's own `-I` roots provide executable IR independently. An
empty import tree must therefore reject even `import Init`, as tested
in [front_end.py](test/front_end.py).

`bootstrap-lake` adds `Lake` and `LakeMain`. The source path resolver
accounts for the pinned distribution's separate `src/lean/lake` tree
when planning, copying and fingerprinting. Output paths still follow
module names. [The client](test/data/front/LakeProjects.use.lean)
loads a TOML library target, rejects a duplicate key and exercises
the CLI version command.

[The CLI comparison](test/lake_cli.py) runs the upstream LakeMain
entry on the evaluator after comparing its library, with a fresh
workspace at the same absolute path as the stock run. This preserves
the paths in setup-file JSON and prevents reuse of prior build results.
The evaluator loads Lake from the selected tree. Both Lake processes
launch the pinned native Lean compiler for package jobs. The two
providers agree on a public interface but differ in its implementation,
so an ordinary import succeeds and an all import fails. Identical and
conflicting legacy modules exercise both outcomes too.

[The cache comparison](test/lake_cache.py) gives each driver a fresh
local cache at the same path. Only the dependency opts in. After two
edits, the other driver restores its first version from the cache while
the importing module proves the expected value by reflexivity. Check
the build log to exclude recompilation of the dependency and compare
cache files byte for byte. The same test checks package URL maps with
quoted names, Unicode values and invalid JSON or value types.

A second project uses a Lean configuration. Swap which process
writes the configuration and which reads it. Check the package
in setup-file JSON and the inode and modification time of the
compiled lakefile before and after a source change. This exercises
configuration elaboration in the interpreter and cache compatibility
in both directions.

[ImportBench](tools/ImportBench.lean) measures the imports of a stock
Lake configuration. A separate process times each registered extension
callback and then runs Lean's scoped import loop on the finalized
environment's imported entries. Its control descriptor retains the
scoped namespace map, passes entries through unchanged and counts
global entries. The control state is discarded. This avoids calling
extension-specific initializers or insertions twice.

`bootstrap-toolchain` compares the planned graph with the installed
`.olean` inventory before starting compilation. The header parser
keeps the ordered imports and Lean's `isModule` flag together.
The flag determines the required stage products. A source using
`module` requires all companions. A legacy source embeds its data
in one `.olean`, and stale companions fail stage validation.
[The replay client](test/data/front/Toolchain.use.lean) loads the
generated LeanChecker and uses its kernel replay on LeanRoot.

**Comparing generated modules.** slean's `xtask core-modules` inspired
[compare_modules](tools/compare_modules.ml). The two source builds use
the same toolchain and sources. Once both finish, the driver supplies
their sorted list of module names. With `--imports` each line also
contains the expected direct dependency names separated by tabs.
The comparator checks them against the reference module before
comparing both compiled headers, including the flags. This catches a
schedule that missed an edge even if an installed module happened to
satisfy both compilers. Each domain compares one pair at
a time, using private decoders. The coordinator reports discrepancies
in module order. [Olean_compare](lib/olean_compare.ml) checks the public
and full views, including imports, declaration names in order, safety,
universe parameters, binder metadata retained by the decoder, types,
bodies, proofs and recursor rules. It shows sample names found on only
one side or the first position that changed. The count includes the
full view once per module. The check compares decoded terms, so
alpha-renaming and erased expression metadata can agree. Extensions
and IR are outside this comparison. Stock clients and independent
kernel checks still run.

The optional [slean comparison](test/slean_kernel.py) uses source
fixtures from a local checkout. Lean 4.36.0 supplies the expected
messages. A negative case must fail compilation on both frontends
with the expected diagnostic. One fixture exercises parser recovery
followed by kernel lookups of the anonymous constant. The comparison
checks the entire message stream, including source positions.

Module initialization runs as a compiled program's does before `main`
(`Ir_eval.initialize`): for the module of the called function, its
imports first, then each `builtin_init` and `init` entry of the module in
declaration order, read from the `.olean` and the `.ir` (the attributes
preserve declaration order). An entry with an initializer function gives
its declaration the function's result; an entry without one is an
`IO Unit` action. The program publishes each result under a lock, so
an `IO.Ref` made by an initializer is one object everywhere. Later
imports and plugin loads use the same traversal.

When Lean asks whether a module initializer is linked, the demangled
symbol must match the entire module name and its optional package from
`modPkgExt`. A suffix match would let the linked `Init` claim a module
such as `Local.Init` and suppress its interpreted initializers. Explicit
plugin bindings already identify the module directly.

The recursive mutex
from [Ir_sync](lib/ir_sync.ml) lets the initializing task load another
module while other tasks wait, even on the same domain. Each module
is marked started before entering its imports, as in generated Lean C.
An error during startup stops the runner. During loading the original
`IO.Error` goes back to the Lean caller. Lean's `Lean.Environment` imports 804 modules with 106
initialized values, initialized in 14 ms.

[Ir_loop](lib/ir_loop.ml) runs Lean's event loop on one domain.
It waits in `select` on watched descriptors and a nonblocking wake pipe.
For high descriptors that `select` rejects, the [poll binding](lib/ir_poll_stubs.c)
waits on the same watches. The number of watches determines the storage
required. EOF and errors wake the caller to perform the actual operation.

[Ir_alarms](lib/ir_alarms.ml) gives each scheduling domain an indexed
min-heap. A key remembers its heap and slot. Reset replaces it and
repairs just one path, even when another domain issues the reset.
Detached keys have no slot. Deadlines are exact nanoseconds and a
shared sequence number breaks ties. The one-day cap applies only to the
OS wait. A domain publishes its heap when it becomes nonempty and
removes it when it empties. The loop reads this immutable list, locks
one heap at a time and merges due alarms before dispatching callbacks
outside all queue locks. Inserting an earlier local minimum wakes the
poller, including when a new heap appears after its snapshot.
The poller sets an atomic sleep flag before taking its snapshots.
Only the first producer to clear that flag writes a wake byte. Both
ends of the pipe are nonblocking, so the [wake operations](lib/ir_signal_stubs.c)
can run without releasing the runtime lock. If
timers are already due and no descriptors are watched, dispatch
starts immediately.

`Loop.alive` observes a [single activity count](lib/ir_socket_stubs.c)
shared with the socket finalizer. An armed timer, signal subscription,
listening socket or outstanding request counts once across retries,
resets and dispatch. The count drops before publishing a completed
one-shot result. Idle repeating timers and canceled signal subscriptions
continue to count while live. Internal pipes and idle resolver workers
never count. [The stock probe](test/data/ir/Probe/Loop.lean) runs alone
because other clients in the same process would change its answers.

[Ir_poll](lib/ir_poll.ml) implements the two Unix options of
`Std.Internal.UV.Loop.configure`. They accumulate across calls.
Enabling an option wakes the event domain so it can apply the change
at the next wait. The default path calls `select` directly. With idle
accounting enabled, the event domain adds the monotonic elapsed time
of each wait to its nanosecond counter. With profiling signals blocked,
it restores its previous signal mask before dispatching callbacks,
including after an interrupted wait. Other domains keep their masks.

[Ir_signal](lib/ir_signal.ml) shares one Unix handler per signal number.
The [handler](lib/ir_signal_stubs.c) sets a lock-free pending bit and
writes a byte to a nonblocking pipe. The first subscription creates
that pipe. A full pipe already promises a wakeup. Only the loop and
registering callers dispatch pending arrivals, under the registry lock.
A new subscriber joins after dispatch to existing listeners. The last
departure restores the saved disposition if LeanOx still owns it.
Hosts must serialize changes to the same signal disposition. LeanOx
rejects existing custom handlers and reserves synchronous fault signals
and SIGPIPE.

Concurrent calls to `next` share one pending promise. The task cell
reports which publisher won. If the caller already resolved a repeating
listener's promise, the arrival stays buffered for the next wait.
Cancellation releases the promise and leaves the handle listening.
The registry owns the state separately from the caller's handle. Its
finalizer sets a flag and wakes the loop without taking the registry
lock. A canceled subscription can then leave the registry. The
[ownership test](test/signal_test.ml) covers collection, handler
restoration and concurrent callers. The [stock probe](test/data/ir/Probe/Signals.lean)
exercises one-shot and repeating delivery.

[Ir_timer](lib/ir_timer.ml) gives each timer its own lock. Its armed
state pairs the current alarm key with a promise. Only a callback with
the current key can fire. Reset, cancellation and stop invalidate the
previous key even after the loop has detached that callback. The timer
publishes the result before another caller can request the next tick.
Promise observers enqueue work or wake waiters. Lean code runs off the
loop domain.

An idle repeating timer remembers its next deadline. The loop holds no
reference to it. On the next request, one remainder operation skips
missed periods. A zero-period repeating timer starts immediately and
then ticks at one millisecond. The [clock test](test/timer_test.ml)
instantiates the same functor with a manually advanced clock, so stale
callbacks and missed periods can be tested deterministically. The
[Lean probe](test/data/ir/Probe/Timers.lean) compares actual behavior
with stock Lean, including a short timer among very distant deadlines.

[TCP](lib/ir_async.ml) and [UDP](lib/ir_udp.ml) use the same
[descriptor owner](lib/ir_socket.ml). Queued operations retain it until
their last syscall. Collection closes the descriptor and retires any
listener. This can happen later than Lean's reference-counted release.
[Ir_socket_io](lib/ir_socket_io.ml) provides the common request lifecycle,
address conversions and one pending read slot per socket.
A second concurrent read raises EALREADY. The callback keeps the socket
alive through select and carries a ticket identifying the request. Under
the socket lock it checks the ticket before consuming data. Cancellation
clears the slot and removes the watch. Even a callback already detached
from the queue cannot consume the next request's data or keep the old
promise alive. The [TCP probe](test/data/ir/Probe/TcpCancel.lean) checks
overlap, repeated cancellation and reuse.

UDP shares TCP's address conversion and byte-array concatenation.
[Nonblocking native operations](lib/ir_udp_stubs.c) send a complete
datagram in one call and inspect MSG_TRUNC on receive. Oversized packets
yield a resource error and leave the next packet available.
[The probe](test/data/ir/Probe/Datagrams.lean) uses local IPv4 and IPv6.

[Ir_blocking](lib/ir_blocking.ml) gives blocking DNS and random-byte
requests a FIFO separate from the event loop and the Lean task pool.
Up to four domains start on demand. They take work under the queue
lock and release it before entering libc or settling a promise.
The [resolver binding](lib/ir_dns_stubs.c) retains address order,
protocol duplicates and the EAI codes lost by OCaml's Unix.getaddrinfo.
An empty hostname or oversized random request fails before a promise
is returned. Lookup errors arrive through the promise as Except.error.
TCP and DNS share IP address conversion. The [probe](test/data/ir/Probe/Blocking.lean)
submits twelve lookups before waiting and compares the resulting
addresses and errors with stock Lean.

A pending socket operation, blocking request or armed timer owns its
promise until completion or cancellation. While that owner exists the
promise cannot be dropped. A drop is observable only if Lean also
requested the result task. The promise tracks both events atomically.
Whichever happens second, cancellation or observation, registers the
pending promise with the weak monitor. An ordinary Lean promise starts
in the released state. A caller retaining the promise can still resolve
it. A caller retaining only its result task eventually observes `none`
when the last reference disappears.

[Ir_dropped](lib/ir_dropped.ml) pairs weak references with result cells.
It requests collection only when a waiter exists, the task pool is idle
and the table has entries. A minor collection and sweep usually find
young drops. If none were found and work is still stuck, the collector
domain runs a full collection, spacing these to target a tenth of elapsed
time. This relies on frames clearing dead variables at `dec`, above.
The table is global, so an unrelated watched promise can still trigger
collection during an I/O wait.

[Ir_task](lib/ir_task.ml) runs Lean tasks on OxCaml domains. A pool job,
a promise resolution or a continuation from `map` or `bind` fills a
[task cell](lib/ir_task_cell.mli) once. The cell holds one atomic value.
While waiting or running it contains registered callbacks. Once finished
it contains the result. The first successful publication takes the
callback list and runs it in registration order. A registration racing
with publication either joins that list or reads the finished result.
The same state answers `IO.getTaskState`.

A worker suspends a waiting fiber with an effect and takes other work.
The fiber resumes on its original domain, whose machine it uses. This
lets a tree of tasks wait for their children on a fixed pool. Outside
the pool a wait blocks. Every priority shares the pool.

[Ir_sync](lib/ir_sync.ml) implements mutexes and condition variables
using a [monitor](lib/ir_monitor.ml) over the same cells. A guard
protects the lock state and FIFO of waiters. An exclusive unlock
selects one waiter to retry. Further releases can share that wakeup
until the selected caller retests the lock under the guard. If the
caller fails while waiting, its peers all retry. A recursive owner is
the running task or, outside the pool, its domain. Only the outermost
unlock wakes a waiter.

The last shared reader wakes one writer. A writer wakes the full queue
since several readers can proceed together. Each `notifyOne` selects
one waiter, even when an earlier notification is still in flight.
Registering a condition wait before unlocking lets the cell remember
a notification that arrives before suspension. The [monitor test](test/monitor_test.ml)
controls these interleavings explicitly.

[Ir_task_pool](lib/ir_task_pool.ml) has a shared queue for new jobs
and a queue per worker for suspended computations. A fresh job starts
under a deep effect handler. A continuation already carries its handler,
so the worker resumes it directly from the worker loop. The task and
kernel budget travel with the continuation.

Each sleeper has its own condition and a slot in a dense array. Under
one mutex the pool removes either the last sleeper for fresh work or
the specific owner for a resumption. In the latter case the last
sleeper fills the vacated slot. If a continuation arrives while its
worker is waking for fresh work, the worker passes that wakeup to
another sleeper before resuming. No handler runs under the mutex.
One counter covers both queued and running jobs so the promise
collector cannot observe a gap as a worker takes a job.

[Ir_task_call](lib/ir_task_call.mli) gives each top-level IR call
one condition variable for its blocking caller. A cell captures the
call that created it. This includes both stages of a bind, even if
another domain later resolves the dependency. The caller wakes on
completion or on the first OxCaml exception in its workers. A worker
can raise before resolving a promise that the caller is waiting on.
The filler stops counting the waiter before waking it. If an exception
wins the race, the caller stops counting itself. Only one of them can
decrement the count. Other calls in the batch keep their own results.
Lean IO errors remain values, and dropping an ordinary promise keeps
Lean's `result?` and `result!` behavior.

For an extern without an OxCaml definition, the
evaluator looks for a Lean definition exported under the same C symbol with
`@[export]`, read from `Lean.exportAttr` in the module's `.olean`, and runs
its IR instead. Of the installed library's 1,029 externs, 873 have a
native definition or belong to a covered family, 66 run as exported
Lean code and 90 remain open. The default frontend scan finds only
`Lean.Dynlib.Symbol.runAsInit` unresolved without explicit plugin bindings.

[Ir_dynlib](lib/ir_dynlib.ml) owns the Unix loader handles. Each symbol
retains its library. The [binding](lib/ir_dynlib_stubs.c) requests lazy,
global loading and checks the loader error after lookup because a valid
symbol can have address zero. Collection closes temporary handles.
`Runtime.markPersistent` and `Runtime.forget` retain a process root, so a
library reachable through a larger object stays loaded too. Rooting costs
one list entry per call and retains the graph for the runner's lifetime.

The optional `--plugin-ir LIB SYMBOL MODULE` table belongs to the linked
program. A binding pairs a canonical library path and exact symbol with
a trusted module from the same build. Lookup still goes through the Unix
loader. The symbol must belong to that handle. The evaluator calls the
module's compiled IR initializer and shares its results with the host.
The [oracle](test/ir_plugin.py) checks the order of nested loads, a
shared registry, repeated calls after failure and concurrent requests.
The broken plugin records a second event if initialization ever
continues past the error. Neither execution may record it.
LeanOx cannot call a native-only initializer or import a native heap
object. No mapping is inferred from a symbol's spelling.

[Ir_ffi](lib/ir_ffi.ml) serves four private `Lean.Compiler.FFI` calls.
At build time [Flags.lean](lib/ffi/Flags.lean) imports the pinned module
with private declarations visible and captures the exact bytes for C,
internal C, internal linker, static and shared linker flags. The generated
module holds immutable strings shared across domains. The public Lean
functions split and relocate those flags. A missing or different Lean
version leaves the four externs unresolved. The same build probe records
`System.Platform.target` for the version header and platform queries.
Without a matching toolchain the runner uses the host triple.

[Ir_cadical](lib/cadical/ir_cadical.ml) translates Lean's signed words
and solver operations. Each [solver](lib/cadical/solver.ml) owns a
[native handle](lib/cadical/stubs.cpp) and a lock. A search takes
exclusive ownership, releases the lock and runs outside the OCaml
runtime. A second domain can observe the searching state and set an
atomic cancellation flag. The solver polls it without entering OCaml.
The handle stays rooted until the search returns. Independent solvers
share no lock.

The binding uses CaDiCaL 2.1.2 from the Lean toolchain. Without it,
47 externs remain open, ten reachable from the front end. With
`bv_decide +uf`, Lean uses incremental SAT for refinement and separately
invokes the command-line solver for an LRAT certificate. Lean's tactic
checks that certificate. Kernel replay never invokes the IR runtime.

[Ir_expr_compare](lib/ir_expr_compare.ml) owns the cached data,
equality and orders of names, levels and expressions in the IR.
Identity, unequal hashes, different constructors and leaf comparisons
need no visited table. A recursive comparison remembers only proven
equal pairs below its root. This table belongs to one comparison, so
alpha equivalence cannot supply a result to structural equality.
Applications walk the function spine in tail position.
Lean 4.37's `equalBudgeted` and `eqvBudgeted` take a meter and charge
as `budgeted_expr_eq_fn`: a unit per constant or compound node the
table does not settle, one per further application along a spine
(walked without pointer checks), string bytes, metadata entries and
syntax payloads. Running out answers undef, and the units spent count
as heartbeats. The inference cache evicts on undef, so these charges
decide which types are inferred again and which fresh ids follow. The
charges match Lean's, but which subterms are shared can still differ.
Lean caches only objects with more than one reference, and in
`instantiateMVars` that makes extra copies where an application spine
shares a prefix. LeanOx has no reference counts, so it cannot copy
the same way. In two Mathlib v4.37.0 aesop proofs this is enough to
pick a different hypothesis. `ShareCommon.shareCommon'`
([Ir_value](lib/ir_value.ml) `share_common`) returns a fresh, maximally
shared copy of constructors and arrays. Strings and numbers are shared
by content, and closures, thunks and other host values stay as they
are.

[Ir_expr](lib/ir_expr.ml) implements instantiation, abstraction,
lifting and lowering of bound variables, search, replacement and the
kernel's printer (`Expr.dbgToString`). [Ir_mvars](lib/ir_mvars.ml) is
`instantiateMVars`: a pass that replaces assigned metavariables and
writes normalized assignments back, then, only when needed, a pass that
resolves delayed assignments by substituting free variables.
Reads and writes of the context use Lean's exported operations.
The persistent assignment map uses the derived hash of `MVarId`.
Only private tables keyed by names can use the name hash directly.
The [assignment probe](test/data/ir/Probe/Assignments.lean) mixes
all three insertion paths and reads each result back.
Replacement and both assignment passes share `map_children`, which
visits children in order and passes the binder depth explicitly. Only
the body of a lambda, forall or let increments it. Physical identity of
all children preserves the parent. The assignment passes share a
separate application walk that handles the arguments outside in.
The traversal cache has one table per substitution scope; an entry records the outermost
scope its result depends on, and moves down when a deeper scope ends. New
expressions come from Lean's own exported constructors (`Lean.mkAppEx`
and the rest), so the hash and cached data word of an expression have one
definition, in Lean. Traversals remember subterms by identity for the
length of one call, as the C++ does by pointer, and keep a node whose
children come back physically unchanged, so sharing survives.

Pointer identity. Lean's `ptrEq`, `PtrSet` and its expression caches
compare `ptrAddrUnsafe` results, so equal addresses must mean the same
object. OCaml's collector moves objects, so constructor objects (their
last raw word, claimed by a C compare-and-set), closures, arrays and
references carry an atomic identity word, zero until
first asked and then claimed by compare-and-set (`Ir_value.address`).
Strings and other leaves get addresses from a weak table keyed by
content; an address there may change once the copy it was given for is
collected, which costs a cache miss, never a wrong answer.

```sh
dune build --profile release tools/ir_run.exe
_build/default/tools/ir_run.exe -I "$(lean --print-libdir)" Nat.toSuperscriptString 1234
```

`ir_run` links the given directories and runs one function, or with
`--calls FILE` one call per line on separate domains. Arguments are natural
numbers or strings with a leading quote. [The oracle test](test/ir_eval.py)
builds [Probe.lean](test/data/ir/Probe.lean) with Lake and compares the
output of each batch byte for byte with stock Lean on one and eight domains. The probe
covers loops and ranges, lists, array insertion and sorting, Unicode strings,
machine words and hashing, `Std.HashMap` and `Std.TreeMap`, JSON printing
and parsing, `Except` and `Option`, names, derived `Repr`, `BEq`, `Hashable`
and `Ord` instances, references in `IO`, thunks and closures.
The [bitvector probe](test/data/ir/Probe/Bitvectors.lean) compares
hashes and the results of Std's memoizing evaluator on the same
expression trees. A 70-bit assignment for a 65-bit variable tests
truncation. The 130-bit expressions include shared operands, shifts
beyond the width and zero divisors. Logical evaluation includes
all four gates and both branches of a conditional.
The [channel probe](test/data/ir/Probe/Channels.lean) creates the
waiters before closing each channel. An empty channel wakes pending
receivers with `none`. A full buffer rejects the pending send and
retains its earlier values. A zero-capacity channel can still deliver
the pending value. The cancellation test checks a waiting descendant,
its sibling branch, the surviving reasons and live token counts.
The [lock probe](test/data/ir/Probe/Locks.lean) checks recursive and
shared locks, condition signaling and 96 tasks updating one counter.

In single runs on the Apple Silicon machine, linking the whole library took
about 1.1s. Three larger calls took 0.5s, 1.6s and 5.0s in the evaluator
against 0.7s, 1.0s and 2.8s for `lean`, whose times include startup and
which runs library code natively. These are not benchmarks. Before
resolving calls once and running tail calls in constant stack, the first
call took 15.9s.

### Compiled code in native #eval

Native `#eval` first reduces the term in the kernel. If that sticks or
exhausts its budget and the file has compiled imports, it evaluates again
with [Ir_bridge](lib/ir_bridge.ml) installed as a hook in the renderer's
own checker. The build links the IR companions of the compiled imports
once, on demand, and evaluations on other domains share the program.

When reduction reaches a definition or opaque constant applied to all the
arguments its IR takes, the bridge converts the arguments to runtime values,
runs the function in an IR machine and converts the result back to a term.
The conversion follows Lean's object layout. Types and proofs are erased. A
structure with one relevant field is that field. A constructor without
relevant fields is its index. `Nat`, `Int`, `String` and `Array` have their
own forms. A function, such as the method of an instance, becomes a closure
that reduces in the kernel when compiled code calls it. Scalar fields are
packed as Lean packs them: `usize` fields first, then the others by
decreasing size, each group in declaration order, with an enumeration
stored in the smallest machine word that holds its constructors. A type
with computed fields, such as `Name` with its hash, is built by calling its
compiled `_override` constructors. A proof in a result becomes a fresh
local of the proposition. Floats have no kernel form. If any argument or the result
cannot be converted, the call is left to the kernel and the reason is added
to the stuck diagnostic. An opaque constant whose result has no kernel form,
such as a `Format`, returns a handle: a fresh local of the result type that
a later compiled call turns back into the value. Machine steps are charged
to the evaluation budget.

A result of type `Std.Format` is printed by the compiled `Format.pretty` at
width 120. When the renderer cannot display a value, the command is
elaborated again as `repr e` and then as `toString e`, as in Lean.

Declaration and proof checking build their checkers without the hook, so a
theorem cannot observe compiled code. [The oracle test](test/eval_command.py)
checks that `rfl` cannot prove a call to a partial function, compares
partial functions from a Lake-built module with standard Lean, and compares
thirteen evaluations over `import Lean` that need compiled code: a comparison
whose loop sits behind a classical decision, derived instances that exist
only as IR, an instance passed as a closure, `Repr`, `ToJson` and `Format`
output, fill layout, names and machine words. The unchanged slean fixture `elab/derived_from_ir.lean`
prints the same 30 lines as Lean 4.36.0.

Instance resolution now treats a constant that is itself a type and is
written with `def`, such as `Lean.SubExpr.Pos`, as distinct from its body.
Before this, `Repr Nat` could resolve to the instance for `Pos`. The
environment does not yet record the `reducible` attribute of imported
definitions, so other non-reducible synonyms are still seen through.
