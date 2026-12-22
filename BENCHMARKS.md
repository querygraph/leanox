# Leanox benchmarks

## Checking Mathlib

LeanOx checks every declaration of Mathlib's import closure from the
installed `.olean` files: 833,255 declarations, no errors. The reference
is [slean](https://github.com/vjeux/slean) at revision 1f374073a with
`--cold-proofs`; LeanOx runs with its store cache off. Both read the
same files. Measured 2026-12-21 with Lean 4.37.0.

On a 10-core arm64 Mac at eight workers (`make bench-references
MODULE=Mathlib JOBS=8 ROUNDS=3`, minimum and median):

| Checker | Minimum | Median | Peak memory |
| --- | ---: | ---: | ---: |
| LeanOx | 17.30 s | 17.49 s | 3.2 GB |
| slean | 25.95 s | 26.22 s | 2.4 GB |

On an 18-core, 36-thread x86 Mac that another build was also using
(three interleaved rounds, minimum and median of the whole run; the
load on the machine was 9 to 27):

| Workers | LeanOx minimum | LeanOx median | slean minimum | slean median |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 25.1 s | 29.1 s | 34.4 s | 37.9 s |
| 16 | 16.8 s | 18.2 s | 23.9 s | 25.0 s |
| 24 | 15.4 s | 16.4 s | 21.6 s | 22.5 s |
| 36 | 14.3 s | 15.0 s | 19.9 s | 20.0 s |

Both keep gaining to 36 workers. LeanOx's load takes 5.9 to 8.0 s and
slean's decode 6.8 to 8.3 s at every count; the rest is the kernel,
8.4 s for LeanOx and 10.9 s for slean at 36 workers.

On Linux, in a 16-CPU virtual machine on the same x86 Mac (so not
comparable with the rows above), LeanOx takes 21.6 to 21.8 s at 16
workers and 32.1 to 32.4 s at eight; slean takes 35.0 to 35.4 s and
48.1 to 49.0 s.

From a prepared input on the arm64 Mac at eight workers, LeanOx with
its store cache warm takes 12.0 s and slean from a package pack takes
14.3 to 14.7 s. From one NDJSON export of Mathlib (6.5 GB), slean is
ahead: 9.7 to 10.0 s against 17.8 to 18.3 s, of which LeanOx spends
5.75 s reading the file.

Standard Lean's `leanchecker --fresh Lean` replays the `Lean` closure in
76.0 s on one thread of the arm64 Mac. LeanOx checks the same closure in
13.9 s with one worker and about 2.3 s with eight.

## Stateful loops

`make bench-loops JOBS=8` compiles [Loops.stride](examples/Loops.lean) with oracle checking on the 10-core arm64 Mac. The [benchmark](tools/bench_loops.py) checks 256 independent calls with exclusive upper bounds from 120,000 through 120,255. Each loop sums natural numbers starting at 2 with stride 3. The expected result is `k * (3*k + 1) / 2` for `k = floor(n/3)`.

| Generated implementation | 1 domain | 8 domains | Speedup |
| --- | ---: | ---: | ---: |
| Generic iterator call | 2.5328 s | 0.8500 s | 2.98× |
| Specialized tail loop | 0.1143 s | 0.0230 s | 4.96× |

These are medians of three runs per configuration, alternating order. Timings include process startup and JSON input and output. Compilation and kernel checking are outside the timing. The generic baseline used the earlier binary before loop specialization. To repeat the comparison, pass `BASELINE=/path/to/old/executable` with the same `Loops.stride` entry. The eight-domain gain measures parallelism across independent calls. A single stateful loop still processes its elements in order.

## Constructors and equality proofs

[The constructor benchmark](tools/bench_constructors.py) generates 16 independent families with 32 constructors each. Each family has a proof of field recovery, a proof of disjointness and a check of the last constructor index. The driver requires byte-identical `.olean` output on one and eight domains before timing native elaboration and kernel checking.

| Workload | 1 domain | 8 domains | Speedup |
| --- | ---: | ---: | ---: |
| 512 constructors and 48 proofs | 2.2500 s | 0.3524 s | 6.39× |

These are medians of three fresh runs on a 10-core arm64 Mac. Timing includes startup and the bundled prelude. It excludes module writing and standard Lean replay. The checker accepted 2,811 declarations without axioms. Standard Lean replayed all 1,728 local declarations. This measures independent inductive families. The work for one large declaration still runs on a single domain.

Run `make bench-constructors JOBS=8`, or use `python3 tools/bench_constructors.py 8 --oracle` after building to include the separate replay check.

## String interpolation

`make bench-interpolate JOBS=8` checks and compiles [Interpolate.repeated](examples/Interpolate.lean), then sends 8,192 independent requests to the generated program. Each request interleaves eight copies of a 16-byte string with seven separators. The driver checks every output against an independent Python join. For a comparison, `python3 -B tools/bench_interpolate.py 8 /path/to/earlier/leanox` also builds the example with an earlier compiler that supports the same syntax.

| Generated code | 1 domain | 8 domains | Parallel speedup |
| --- | ---: | ---: | ---: |
| Library implementation of append | 369.11 ms | 164.76 ms | 2.24× |
| Direct UTF-8 concatenation | 19.54 ms | 12.48 ms | 1.57× |

Times are medians of five interleaved runs per configuration on a 10-core arm64 Mac. They include process startup and JSON input and output. Building, verifying and comparing results are outside the timed interval. The optimized program builds a single output from the UTF-8 pieces. It was 13.2× faster at eight domains than the earlier eight-domain version. The measurement applies to this batch of short strings. [Interpolation.lean](proofs/Interpolation.lean) proves regrouping preserves the Lean result. The runtime implementation and the compiler's selection of the optimization are tested separately.

## Local recursive functions

Run `make bench-helpers JOBS=8` to time the current compiler's output. For a comparison, `python3 tools/bench_helpers.py 8 /path/to/previous/leanox` also compiles the same sources with an earlier executable that supports local recursion. The baseline below predates the two optimizations for captured natural numbers.

Each cell reports median wall time for five runs of 512 independent calls on a 10-core arm64 Mac. The driver interleaves the configurations and checks every result against independent Python arithmetic. Times include process startup and JSON I/O. Compilation and checking the output are outside the timed interval.

| Compiled workload | 1 domain | 8 domains | Parallel speedup |
| --- | ---: | ---: | ---: |
| Repeated addition, original loop | 171.86 ms | 32.16 ms | 5.34× |
| Repeated addition, closed form | 5.56 ms | 6.07 ms | 0.92× |
| Modular polynomial, original loop | 198.64 ms | 36.03 ms | 5.51× |
| Modular polynomial, unboxed captures | 130.65 ms | 22.67 ms | 5.76× |

[Repeated addition](proofs/LocalRec.lean) takes 65,536 to 66,047 steps per input in the original loop. A single multiplication and addition give the same answer. At that point one domain was fastest. The [polynomial](examples/Helpers.lean) still performs 32,768 to 33,279 iterations per input. Checking the captured multiplier and modulus once per call allows the loop to use machine integers when they fit. Distributing those calls across eight domains cut the median from 131 ms to 23 ms.

## Comparing a rebuilt module with Lean

The stock comparison tool reads the generated and official public interfaces once and indexes their declarations by name. It also indexes each private part once for structural body comparison. Previously each signature comparison read both public interfaces again.

For `Std.Time.Format.Modifier` the comparison produced byte-identical output for 348 signatures and 236 bodies. The table gives medians of three runs on the 10-core arm64 Mac with `lean -j 2 --run test/Stock.lean`. The order was old, indexed, indexed, old, old, indexed. Each run used the same two prebuilt modules and the arguments from `modifier_checks()` in [the stock runner](test/stock.py). We measured elapsed time around the subprocess and peak resident set size with `/usr/bin/time -l`.

| Interface lookup | Seconds | Peak resident memory (decimal GB) |
| --- | ---: | ---: |
| Repeated reads | 2.041 | 1.784 |
| Indexed | 1.574 | 1.369 |

The comparison took 23% less time and used 23% less peak resident memory on this module. Other tests were running concurrently. These figures exclude building and replaying the module.

A second trial also restricted the comparison program’s imports to `Lean.Environment` and shared its compiled `.olean` across fresh Lean processes. The original program took a median 2.153 seconds and 1.776 GB, the prepared program 0.300 seconds and 0.445 GB. The order and inputs matched the first trial. The 584 output lines were identical. Preparing the comparison program once took 0.57 seconds in one run. This saving applies to the comparison process. The full suite also spends time loading dependencies, checking the kernel and replaying modules.

## Reusing workers across batches

These are median wall times from five process runs per configuration on a 10-core arm64 Mac. The drivers interleaved the two versions and alternated their order. Both used the same prelude and source code. The earlier scheduler created fresh domains for every parallel batch. The new scheduler reuses domains within one operation. The generated program also groups short requests into chunks to reduce contention on the atomic counter.

| Workload and scheduler | 1 domain | 8 domains | Parallel speedup |
| --- | ---: | ---: | ---: |
| Dependent layers, fresh workers | 0.1476 s | 0.1170 s | 1.26× |
| Dependent layers, reused workers | 0.1480 s | 0.0582 s | 2.54× |
| Compiled calls, fresh workers | 0.0733 s | 0.0447 s | 1.64× |
| Compiled calls, reused workers and larger chunks | 0.0742 s | 0.0362 s | 2.05× |

`make bench-waves JOBS=8` generates 128 layers of 16 definitions each. Each definition after the first layer calls its predecessor in the same column. The [driver](tools/bench_waves.py) times startup, parsing, elaboration and kernel checking. It also checks byte equality of the exports outside the timed runs. Reusing workers cut eight-domain wall time by 50% on this workload, where individual declarations are inexpensive and layers synchronize frequently.

`make bench-names JOBS=8` compiles [Names.lean](examples/Names.lean) and sends 24 repetitions of 2,085 requests to a single process per run. The [driver](tools/bench_names.py) includes startup and JSON processing in the timing and excludes compilation and comparison with Lean. All 50,040 results matched. Eight-domain wall time fell by 19% with both changes together. The single-domain measurements changed by less than 2% on both workloads.

Both Python drivers accept an optional second argument for before-and-after measurements. Pass the previous checker to `bench_waves.py` and a previous executable built with the same entry points to `bench_names.py`.

## Parallel array traversal

Run `make bench-arrays JOBS=8` to measure the current compiler. One request maps 65,536 elements through 256 steps each of `(48271 * x + 1) % 2147483647`, then sums the results sequentially. [The driver](tools/bench_arrays.py) computes the expected checksum independently by composing the affine transformation once. All runs returned `70364160082904`.

| Generated arithmetic loop | 1 domain | 8 domains | Parallel speedup |
| --- | ---: | ---: | ---: |
| Before specializing remainder | 0.4008 s | 0.0806 s | 4.97× |
| Checked machine integers with arbitrary-precision fallback | 0.2040 s | 0.0402 s | 5.08× |

These are medians of three process runs per configuration on a 10-core arm64 Mac. Timings include startup and batch JSON processing and exclude compilation. The driver interleaved the two binaries, alternating which ran first. The updated loop took about 50% less time on eight domains. A previous run with the larger proof prelude measured 0.2035 s on one domain and 0.0413 s on eight (4.93×). The parallel speedup measures work within one compute-heavy map. Short traversals and inexpensive callbacks may see little benefit.

## Deriving and running printers and hashes

On the 10-core arm64 Mac, [the display benchmark](tools/bench_display.py) generated 256 independent recursive tree families in one file. Each derives `Repr` and `Hashable`. The serial and parallel exports had the same SHA-256 digest. In a separate run, standard Lean accepted the source and replayed the 3,657 declarations, including the prelude, with zero axioms.

| Workload | 1 domain | 8 domains | Parallel speedup |
| --- | ---: | ---: | ---: |
| Parse, derive and check the 256 families | 0.3379 s | 0.0753 s | 4.49× |
| 4,096 formatted reports and 4,096 hashes, eager string expansion | 0.0887 s | 0.0308 s | 2.88× |
| Same requests, compact UTF-8 strings | 0.0523 s | 0.0225 s | 2.33× |

The runtime keeps strings compact until a projection or recursor requires Lean's byte array. The change cut execution time by 41% on one domain and 27% on eight for this batch. Every run produced identical ordered JSON output. The [oracle test](test/display.py) independently compares a separate set of 1,893 results with standard Lean.

The medians include process startup and, for the batch, JSON parsing and serialization. Compilation of the executable is outside the batch timing. The driver runs domain counts 1, 8, 8, 1, 1, 8 and alternates the order of the two executables. Run `make bench-display JOBS=8` for the current implementation or pass a saved executable as the last argument to `python3 -B tools/bench_display.py 8 PATH` to include a comparison.

## Simplification across declarations

On the 10-core arm64 Mac, `make bench-simp JOBS=8` generated [two sources](tools/bench_simp.py) with 1,024 registered equality rules and 1,024 proofs each. In the first, each proof applies the corresponding rule to two nested calls with its own head. In the second, every left side has the form `tagged (marker i) x`. The tag contributes to the sum, so each proof needs the rule with the matching literal. Independent declarations run in parallel within each layer. Rewriting within a proof is sequential.

| Parse, elaborate and check, including the prelude | 1 domain | 8 domains | Parallel speedup |
| --- | ---: | ---: | ---: |
| Separate heads, 4,267 declarations | 0.5185 s | 0.1299 s | 3.99× |
| Shared head, 3,245 declarations | 0.2832 s | 0.0856 s | 3.31× |

The medians include process startup, with three runs per setting in order 1, 8, 8, 1, 1, 8. The driver compares the SHA-256 digests of serial and parallel exports before timing. Separate `native --oracle --no-axioms -j 8` runs checked both sources with standard Lean and replayed the exports. Both kernels accepted them with zero axioms.

The matcher checks heads, arities and natural literal arguments before attempting conversion. For example, looking for `0 + n` in `(x + 1024) + 1024` used to trigger reduction of the inner symbolic sum. A [regression test](test/test.ml) checks the nested proof with 4,096 as the offset under a 10,000-step budget per declaration. The original search exhausted that budget. This workload exercises the lookup filter and parallelism across proofs. It does not measure arbitrary tactic scripts.

## Concurrent module checks

We measured [the stock runner](test/stock.py) on `Init/Data/Nat/Package` using four domains per process. Each concurrent build used a separate temporary directory, built the unmodified module against installed dependencies, replayed it with Lean and checked the selected signatures. The table reports the median of three batches at each setting. Timing begins after source synchronization and the checker build.

| Host | Concurrent modules | Total domain budget | Batch times in seconds | Checks per minute |
| --- | ---: | ---: | --- | ---: |
| 10-core arm64 Mac | 2 | 8 | 6.69, 7.01, 7.01 | 17.1 |
| 18-core Intel Mac | 3 | 12 | 15.37, 19.40, 15.85 | 11.4 |
| 18-core Intel Mac | 4 | 16 | 16.41, 34.70, 17.81 | 13.5 |

The Intel host ran the batches at background priority in order 3, 4, 4, 3, 3, 4. Other work on that machine overlapped the slower samples. Four concurrent checks improved median throughput by 19% in this trial. The hosts had different background loads and priorities. Repeating one module can benefit from warm file caches, so these timings do not predict the duration of a full suite.

The driver copies the source tree once per snapshot. Compilation, replay and comparisons run on the worker host without further transfers per module. In one trial over SSH, a fresh rsync of 252 files (9,546,661 bytes) took 1.36 s and an unchanged sync took 0.36 s. These times exclude toolchain setup and compilation.

### Sharing imported declarations

For the 123-source stock suite at commit `05470ea`, we counted the transitive imports of each build using `tools/check_headers.exe --imports`. An import contributes once per build regardless of the number of paths to it. We verified that every source occurs in exactly one group and that no group contains both a source and one of its transitive dependencies.

| Maximum sources per build | Builds | Total imported modules across builds |
| ---: | ---: | ---: |
| 1 | 123 | 48,575 |
| 4 | 32 | 15,480 |
| 8 | 17 | 10,391 |
| 12 | 14 | 9,078 |

For `Init.Data.Fin.MinMax`, `Init.Data.Fin.Log2` and `Init.Data.OfScientific.Basic`, separate checks processed 9,366, 8,202 and 2,144 declarations respectively. A shared build processed 9,386 declarations. Both runs replayed the individual modules with standard Lean and checked the same signatures. Counts measure duplicated work. Elapsed time also depends on the size of each dependency, Lean’s per-module replay time and the available memory.

On the 18-core Intel Mac, the same 123 modules at `05470ea` passed in 581.36 seconds (12.7 modules/minute). Both shards ran sequentially on that host with three concurrent builds, four domains each and groups of up to eight sources. The 65-module shard took 332.88 seconds and the 58-module shard took 248.47 seconds. The times include Lean replay and comparison and exclude the 20.03-second release build. Lean replayed 123 modules, and comparisons passed for 793 signatures, 363 structural bodies, eight definitions by kernel conversion, 616 constructor combinations and one proof by function extensionality.

At `86273d9` the 128-module suite ran on both hosts with batches of up to eight sources. The first shard started 17 seconds after the second. Elapsed time from the first start to the last finish was 444 seconds (17.3 modules/minute), excluding setup and compilation.

| Host | Shard | Concurrent builds × domains | Modules | Signatures | Structural bodies | Seconds |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 10-core arm64 Mac | 1/2 | 1 × 4 | 66 | 802 | 450 | 426.45 |
| 18-core Intel Mac | 2/2 | 3 × 4 | 62 | 450 | 208 | 254.22 |

Both shards reported plan `c13df0f2b2c49a30cee189e5cc0a86b12a0c5e67cd44748fb396513883256eda`. Together they also passed eight comparisons by conversion, 616 constructor combinations and one proof by function extensionality. The arm64 host overlapped other checks. A subsequent single-host run at `eda1e0d` on the Intel Mac passed 129 modules in 613.09 seconds with three builds of four domains at background priority. It included 1,277 signatures, 668 structural bodies and 688 constructor combinations. Compilation took another 16.47 seconds. The single-host runs used different suites and revisions, so the timings cannot isolate the effect of adding a host.

At `ea64b43` both hosts ran the same 130-module plan with the prepared comparison program. The arm64 host started at 12:54:51 and finished at 12:58:45. The Intel host started the suite at 12:55:06 after a 19.79-second release build and finished at 12:58:46. The combined run covered 130 modules in about 235 seconds (33.2 modules/minute) from the first suite start through the last finish. The two shards finished within one second of each other with these staggered starts. Other local tests and background work on the Intel host ran concurrently.

| Host | Shard | Concurrent builds × domains | Modules | Signatures | Structural bodies | Seconds |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 10-core arm64 Mac | 1/2 | 2 × 3 | 66 | 809 | 463 | 234.01 |
| 18-core Intel Mac | 2/2 | 3 × 4 | 64 | 483 | 217 | 220.15 |

Both hosts used batches of up to eight and plan `6ff019e41afeb9f0ccbedee3f31fb8194f42f652e185eef902e8c66f82ff8f43`. All 130 module names appeared exactly once among the successful checks and once among the replays. The suite also passed eight body comparisons by kernel conversion, 688 constructor combinations and one proof by function extensionality. We compared 2,171 lines of replay counts and comparison results as a multiset against the previous 130-module run with indexed interfaces. They agreed. That run took 377.55 seconds on the arm64 shard with one five-domain worker and 285.10 seconds on the Intel shard with three four-domain workers. Load, local concurrency and the comparison program changed between runs.

The 131-module run with the compiler at `131a95f` used plan `d26781ef9b3fe62f928782c6f8967d3620081194cc83d00291a0b1d3a74240f8`. Each host ran nine batches independently. From the first suite start to the last finish took about 244 seconds (32.2 modules/minute). The Intel host built the compiler in 20.26 seconds at background priority, overlapping the start of the arm64 run. Its suite started about 16 seconds later and finished 22 seconds later. The hosts ran different modules, so the times measure the balance of the split under concurrent load.

| Host | Shard | Concurrent builds × domains | Modules | Signatures | Structural bodies | Seconds |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 10-core arm64 Mac | 1/2 | 2 × 3 | 66 | 847 | 484 | 221.29 |
| 18-core Intel Mac | 2/2 | 3 × 4 | 65 | 449 | 200 | 227.31 |

All 131 modules passed and replayed exactly once. The comparison retained all 2,171 result lines from the 130-module run, including the eight body comparisons by kernel conversion, 688 constructor combinations and the proof by function extensionality. The nine new results cover replay of `Std.Data.TreeSet.AdditionalOperations` and the signatures and bodies of its four definitions.

An earlier ungrouped 118-module run took 30 minutes of wall time including a pause for another benchmark. The source sets, background load and interruptions differed, so those runs do not establish a batching speedup.

### Worker counts and placement

At `c5835ea`, the 135-module suite used batches of up to eight sources and plan `bc72d77bc52cb16414bd26ac110426ce3e1b4708f9959fae08abae00f397d10b`. The driver sent a source snapshot over SSH in 1.70 seconds. Source hashes agreed. The Intel host built the release compiler in 26.77 seconds while the arm64 host started its suite. Each host ran the planner, kernel, Lean replay and comparisons locally. The driver did not send individual proof requests over SSH.

| Host | Shard | Builds × domains | Modules | Signatures | Structural bodies | Seconds |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 10-core arm64 Mac | 1/2 | 2 × 3 | 70 | 835 | 476 | 254.26 |
| 18-core Intel Mac | 2/2 | 6 × 2 | 65 | 518 | 232 | 254.61 |
| 18-core Intel Mac | 1/2 | 6 × 2 | 70 | 835 | 476 | 265.25 |

The split run started at 13:42:25 on arm64 and 13:42:45 on Intel. Both finished by 13:47:00, about 275 seconds after the first suite started (29.5 modules/minute). The final row repeats the arm64 workload on Intel. Running the two shards sequentially on Intel took 519.86 seconds of suite time (15.6 modules/minute). The split delivered about 1.89 times the throughput. The times exclude the transfer and compiler builds, except for the delay between suite starts in the split measurement. The Intel jobs ran at background priority with a 12-job limit. Local tests and higher-priority work on Intel overlapped these measurements. These are single observations of this partition, and a single queue of 19 batches could have different scheduling costs.

All 135 modules passed and replayed exactly once in each configuration. The 70 repeated modules produced identical comparison and replay results on both architectures. The split run retained the previous 2,259 result lines and added 24 for the list and vector theorems. In addition to the numbers above, the run checked 20 bodies by kernel conversion, 688 constructor combinations and one equality by cases on an option.

For comparison, at `1336cf3` three four-domain builds on Intel took 249.06 seconds for 65 modules of a 133-module suite. Seven of nine batches (49 modules) were unchanged in the six-worker run. For these batches the median ratio of load plus kernel time per batch was 1.98 (six workers divided by three). Twice as many simultaneous builds gave each build half as many domains. Neither timing shows a clear gain in overall throughput from the extra workers. The compiler revision, two batches and host load differed between measurements.

### Batch size and repeated checking

At `ec054ee` we ran the same 138 sources with two batch limits. Each host reused its release binary for both plans. The driver copied the source snapshot over SSH in 1.60 seconds. Both copies had the same source digest. The Intel host took 20.95 seconds to compile at background priority. The worker budget stayed at three four-domain builds on Intel and two three-domain builds on arm64. The Intel host also ran higher-priority work.

| Batch limit | Host | Builds | Modules | Declarations checked across builds | Suite time (s) |
| ---: | --- | ---: | ---: | ---: | ---: |
| 8 | 10-core arm64 | 10 | 73 | 655,859 | 241.29 |
| 8 | 18-core Intel | 9 | 65 | 627,877 | 233.26 |
| 16 | 10-core arm64 | 8 | 73 | 575,997 | 154.34 |
| 16 | 18-core Intel | 7 | 65 | 499,433 | 196.54 |

The larger groups reduced the declaration count across builds from 1,283,736 to 1,075,430, a reduction of 16.2%. Comparing the longer suite time in each pair gives 241.29 seconds and 196.54 seconds. The first pair had staggered starts because the Intel build overlapped the start of the arm64 checks. Elapsed time from first suite start to last finish was about 253 seconds with groups of eight and 197 seconds with groups of 16. The second pair started together with both compilers ready. Other local tests overlapped most of the first run and only the beginning of the second. These single measurements include differences in load, caching and work distribution.

The declaration totals include imported declarations each time a build checks them. Grouping up to 16 sources moved 30 modules in each direction. Both schedules replayed every source once in Lean. The comparison covered 1,403 signatures, 708 structural bodies, 20 bodies by conversion, 688 constructor combinations and one proof by option cases. All 2,325 per-module comparison and replay lines agreed as multisets after excluding the generated empty batch roots.

Use `make check-stock JOBS=6 STOCK_WORKERS=2 STOCK_BATCH=16 STOCK_SHARD=1/2` on arm64 and `make check-stock JOBS=12 STOCK_WORKERS=3 STOCK_BATCH=16 STOCK_SHARD=2/2` on Intel. Change `STOCK_BATCH` to 8 on both hosts for the first plan. The plan digests for batch limits 8 and 16 were `6ff544e3c0d2a69c1d56c919906f7521e2975bc837ef090a469a11c9c0da3572` and `ed4a05e801104b167b4eb40df6cbcbd8ffcf09df6005895e51739b9152b8fe5d`, respectively.

## Boolean equality and proofs

On the 10-core arm64 Mac, `make bench-beq JOBS=8` generated [256 independent recursive tree families](tools/bench_beq.py) in separate namespaces in a single source file. Each derives `BEq`, `ReflBEq` and `LawfulBEq`. The exports on one and eight domains had identical SHA-256 digests. Leanox and standard Lean accepted the 3,508 declarations with zero axioms.

| Workload | 1 domain | 8 domains | Parallel speedup |
| --- | ---: | ---: | ---: |
| Parse, elaborate and check before the scheduler change | 1.5779 s | 0.8109 s | 1.95× |
| Parse, elaborate and check with the current scheduler | 1.5679 s | 0.2769 s | 5.66× |
| Run 256 compiled calls comparing trees | 0.1965 s | 0.0712 s | 2.76× |

The previous scheduler treated the bare name `Tree` as a possible method call when adding a namespace prefix. This serialized independent families with the same short name. The new scheduler checks the qualified names directly and keeps the method dependency search for dotted syntax. The new export matched the previous export byte for byte. Each family still generates one comparison or proof at a time.

The compiled batch folds over ranges of length 3,000 through 3,255, comparing trees with a varying leaf. The driver checks each count against `(n + 1) // 3`. It parallelizes across calls. A separate comparison of direct calls to known equality methods with dictionary dispatch showed no consistent timing advantage on this batch.

All times are medians over three fresh processes per configuration, in order 1, 8, 8, 1, 1, 8. The compiled times include startup and JSON handling. Export comparison, compilation and standard Lean replay ran separately.

## Compiled Option fold

On the 10-core arm64 Mac, [bench_actions.py](tools/bench_actions.py) ran 256 independent sums over ranges of length 10,000 through 10,255. Each step performs two `Option` binds. The driver checked every result against `n * (n + 1) / 2`. The two executables used the same input and prelude.

| Compiled code | 1 domain | 8 domains | Parallel speedup |
| --- | ---: | ---: | ---: |
| Before specializing binds and combining known calls | 511.5 ms | 178.1 ms | 2.87× |
| With both optimizations | 486.9 ms | 161.4 ms | 3.02× |

The optimizations reduced median elapsed time by 4.8% on one domain and 9.4% on eight for this workload. Parallelism is across sums. The steps of each sum remain sequential. Each median covers three fresh processes, including startup and JSON handling. The domain counts were 1, 8, 8, 1, 1, 8, alternating executable order. Compilation and Lean verification ran separately.

Run `make bench-actions JOBS=8` for the current compiler. To compare with a previously saved executable for the same workload, run `python3 -B tools/bench_actions.py 8 path/to/saved/fold`.

## Dependent instance search

On the 10-core arm64 Mac, `make bench-instances JOBS=8` generated [512 independent definitions and proofs](tools/bench_instances.py) using [Outputs](examples/Outputs.lean). Each definition needs a second instance to determine the first prerequisite's input type. It also uses a separate search that retries a candidate after an unsatisfied prerequisite. The native frontend and kernel accepted 1,684 declarations with zero axioms, including the 585-declaration prelude.

| Domains | Median process wall time over three runs | Speedup |
| ---: | ---: | ---: |
| 1 | 849.8 ms | 1.00× |
| 8 | 186.5 ms | 4.56× |

The exports had identical SHA-256 hashes. The timed runs used fresh processes in order 1, 8, 8, 1, 1, 8. This measures parallel elaboration and kernel checking across declarations. Kernel checking accounts for most of the time. Candidate selection within each query is sequential. Standard Lean verified the source and replayed the export separately with `_build/default/bin/main.exe native --oracle --no-axioms -j 4 _build/bench/Instances.lean`.

## Named calls and dependent defaults

On the 10-core arm64 Mac, `make bench-arguments JOBS=8` generated [512 independent recursive definitions](tools/bench_arguments.py). Each recursive call mixes named and positional arguments. Each definition has a partial application using a dependent default and a proof checking the result. The native frontend and kernel accepted 2,120 declarations including the 584-declaration prelude, with zero axioms.

| Domains | Median process wall time over three runs | Speedup |
| ---: | ---: | ---: |
| 1 | 161.3 ms | 1.00× |
| 8 | 47.4 ms | 3.40× |

The serial and parallel exports had the same SHA-256 digest. Standard Lean separately accepted the source and replayed the export with `_build/default/bin/main.exe native --oracle --no-axioms -j 4 _build/bench/Arguments.lean`. The timings exclude this reference check. This workload has three layers of independent declarations. Files with long dependency chains can expose much less parallelism.

With `make compare-olean MODULE=Init`, the binary decoder matched the names and kinds of leading binders from the installed Lean environment on all 59,979 selected declarations. Binder kinds differed from the shared JSON representation for 669 declarations. The prelude uses [per-declaration metadata](lib/prelude.binders) from Lean to avoid losing information during sharing.

## Inlining and compiled arithmetic loops

On the 10-core arm64 Mac, `make bench-inline JOBS=8` ran [a higher-order loop](tools/bench_inline.py) that applies a function twice per iteration. Each process evaluated 256 independent calls of 100,000 to 100,255 iterations. Every output was checked against `n * (n - 1) + initial`. The two variants differed only in the `@[inline]` annotation. They produced identical kernel exports, and standard Lean accepted both sources and replays.

| Compiler and call | 1 domain | 8 domains | Parallel speedup |
| --- | ---: | ---: | ---: |
| Before loop specialization, ordinary | 160.9 ms | 31.5 ms | 5.11× |
| Before loop specialization, inline | 161.9 ms | 32.3 ms | 5.02× |
| With loop specialization, ordinary | 160.8 ms | 30.0 ms | 5.36× |
| With loop specialization, inline | 44.3 ms | 10.6 ms | 4.16× |

The inline annotation alone had little effect here. It exposed the two additions to the new loop specialization, which kept the index and accumulator in machine integers. All timed inputs fit in this representation. Overflow causes a restart with arbitrary precision and can cost more than using arbitrary precision from the start.

These are medians of three fresh processes per variant and domain count, including process startup and JSON communication. Each compiler used domain counts 1, 8, 8, 1, 1, 8, alternating which variant ran first. Compiler versions ran consecutively. Compilation, source checks and replay were outside the timed region. The parallel speedup measures throughput of the batch. Each loop itself is sequential.

## Module header comparison

On the 10-core arm64 Mac, `make check-headers JOBS=8` checks 2,419 Lean 4.36.0 headers and 10,523 imports. Three warm runs per configuration took 209.4, 165.1 and 157.4 ms on one domain and 79.9, 94.7 and 74.6 ms on eight. The median fell from 165.1 to 79.9 ms (2.07×). Run order was 1, 8, 8, 1, 1, 8. The timer covers reading and comparing source and binary headers, excluding file discovery, declaration parsing and kernel checking.

## Parallel scheduling

On the 10-core arm64 Mac, `make bench-scheduler JOBS=8` compared the previous per-worker list of chunks with direct writes to disjoint slots. The benchmark alternates run order within eight pairs and reports medians. It calls the same integer squaring function and verifies every output after timing. Domain creation, work distribution and result collection are timed. A full major collection before each run is excluded.

| Items | Chunk size | Gather (ms) | Direct (ms) | Speedup |
| ---: | ---: | ---: | ---: | ---: |
| 1,000 | 1 | 0.818 | 0.706 | 1.16× |
| 100,000 | 1 | 12.825 | 8.394 | 1.53× |
| 1,000,000 | 64 | 29.023 | 18.770 | 1.55× |
| 1,000,000 | 256 | 25.130 | 17.977 | 1.40× |

The callback is deliberately cheap to expose scheduling overhead. Actual kernel and frontend tasks spend much more time inside the callback. With direct writes, an independent `check -j 8 --oracle` run on the default selection of `Lean.olean` loaded 175,539 declarations in 3.5886 s and checked them in 32.9559 s. It reported four axioms and zero errors. Standard Lean accepted the export. The 36.5444 s total excludes export generation and replay. This single run does not establish a speedup for the whole checker.

## Building binary modules

On a 10-core arm64 Mac, `make bench-writer JOBS=8` built 1,000 recursive sequences and their proofs in a single source file, then distributed the same workload across 1,000 clients with a shared seed module and an entry module. Each run started a fresh process with an empty output directory. Serial and parallel outputs matched byte for byte across all six runs of each workload.

| Output | Bytes | 1 domain wall (s) | 8 domains wall (s) | Wall speedup | 1 domain writer (s) | 8 domains writer (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 module | 1,444,200 | 0.8760 | 0.2100 | 4.17× | 0.0845 | 0.0267 |
| 1,002 modules | 5,225,432 | 1.1932 | 0.4508 | 2.65× | 0.3504 | 0.2444 |

Wall times include parsing, elaboration, kernel checks, writing, readback checks and publication. Writer times include destination preparation through file renames. Values are medians of three runs per configuration in the order 1, 8, 8, 1, 1, 8. Fixture generation, output byte comparisons and standard Lean replay are excluded. File renames and directory preparation are serial. These synthetic results do not predict speedups for arbitrary projects.

### With Lean interpreter code

`make bench-ir JOBS=8` repeats the workload above with all 1,000 sequence functions selected by `--ir`. Writer time includes parallel lowering, ownership analysis, generating the IR and calling conventions, and reading the signatures back. The same run order and exclusions apply. The six outputs for each workload were byte-identical. These timings measure building the library and exclude execution in Lean.

| Output | Bytes | 1 domain wall (s) | 8 domains wall (s) | Wall speedup | 1 domain writer (s) | 8 domains writer (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 module | 7,487,664 | 1.1674 | 0.3261 | 3.58× | 0.3704 | 0.1588 |
| 1,002 modules | 14,177,960 | 1.4275 | 0.5539 | 2.58× | 0.6087 | 0.3601 |

## Mixed source and compiled projects

On a 10-core arm64 Mac, `make bench-mixed JOBS=8` generated 1,000 client modules and one source file importing them. Every client imports the same compiled [Shapes](examples/Mixed/Library/Shapes.lean) module and indirectly `Init.Prelude`. Each constructs a record, uses an imported class instance and proves a result. The combined environment contains 5,143 declarations and three axioms.

| Maximum domains | Fresh check (ms) | Unchanged (ms) | One proof edit (ms) |
| ---: | ---: | ---: | ---: |
| 1 | 379.546 | 36.274 | 59.811 |
| 8 | 136.137 | 24.705 | 40.964 |

Fresh checks sped up **2.79×**. Timings use the resident protocol and the same three fresh, seven unchanged and seven edited requests per configuration as the incremental benchmark below. They include reading the sources and validating binary path resolution and bytes. They exclude fixture generation, Lean compilation of Shapes and export comparison. Each edit rechecked one declaration. Both configurations produced exports identical to their respective clean builds.

A separate one-shot source check imported `Init.Data.Nat.Gcd` with implicit `Init`, defined a wrapper for `Nat.gcd` and proved that the result on 504 and 156 is 12. Leanox checked 59,981 declarations including four axioms with zero errors. On eight domains loading and elaboration took 1.4907 s and checking took 17.0299 s. Standard Lean accepted the source and the emitted terms. Reference checks and export generation are excluded from the 18.5206 s sample.

`make compare-extensions MODULE=Lean` compared the binary decoder to the pinned Lean environment. The 407 class names, 2,386 ordered structure field lists, 10,018 global instance priorities, 19,386 protected names, 279 aliases and 23,863 compiler inline annotations agreed on all 56,339 entries. After including output positions, output universe positions and synthesis order in the comparison, the decoder again agreed on all 56,339 entries for `Lean` and 14,756 for `Init`. With the simp extension included, all 77,531 entries for `Lean` matched, including 21,148 constant theorem registrations and 46 unfolding directives. With pattern tags included, all 77,588 entries for `Lean` matched, including 57 tags. All 25,143 entries for `Init` matched, including 23 tags. The comparison covers the decoded metadata. It leaves the behavior of instance search and simplification as separate questions.

A separate eight-domain test imported `Shapes` and selected `Nat.gcd` from `Init.olean` with `--prelude-root`. It defined a function using both the instance and the GCD, then proved its result on 18. The median load and elaboration time over three invocations fell from 1.0739 s to 0.1709 s after deferring the decoding of terms used only by the restricted prelude. All six exports of 2,165 declarations matched byte for byte. The old runs preceded the new ones. These times exclude kernel checking and export writing. The source and oracle check are in [the mixed project test](test/mixed.py).

## Binary module import

On a 10-core arm64 Mac using the OxCaml 5.4.0+ox release build, `make bench-olean MODULE=Lean JOBS=8` loaded the full default selection from the pinned Lean 4.36.0 library. The timer covers reading transitive module parts, decoding terms, ordering dependencies and constructing the kernel environment. It excludes process startup, checking, writing an export and replay. Each sample starts a fresh process with a warm filesystem cache. Domain counts alternated in pairs, in the order 1, 8, 8, 1, 1, 8.

| Domains | Declarations | Three import times (s) | Median (s) | Speedup |
| ---: | ---: | --- | ---: | ---: |
| 1 | 175,539 | 11.4375, 11.0866, 11.2347 | 11.2347 | 1.00× |
| 8 | 175,539 | 2.9332, 2.9811, 2.9762 | 2.9762 | 3.77× |

In a separate run, `check -j 8 --oracle` on `Lean.olean` took 3.2377 s to load and 32.7308 s to check, for a total of **35.9685 s**. It reported four axioms, 2,985 inductives or quotients and zero errors. Standard Lean accepted the generated export. This timing excludes export generation and standard Lean replay. The speedup in the table applies only to import.

`make compare-olean MODULE=Lean` reproduces the comparison with `leanexport` and Lean's environment. All 175,539 declarations agreed on names, universe parameters, types, bodies, proofs and the checked declaration metadata including recursor rules. The comparison ignores object ids, binder names and ordering of declarations. Of the argument binder lists, 948 differed from the JSON export. Lean's exporter shares expressions modulo binder annotations. A separate pass read binder kinds and parameter labels directly from Lean and matched the binary decoder on all 175,539 declarations.

## Resident incremental checks

On the same 10-core arm64 Mac, `make bench-incremental JOBS=8` checks 1,000 recursive functions and their proofs in one file or in 1,000 clients of a shared module. The second layout includes an entry module. A single edit alternates the proof of `sample500` between `rfl` and an explicit application of `Eq.refl`. Both prove the same statement. Every edit parsed one file, elaborated one command and checked one declaration. Unchanged requests did none of these. In all four configurations the final export matched a clean build byte for byte.

| Source files | Domains | Fresh (ms) | Unchanged (ms) | One proof edit (ms) |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 808.754 | 0.177 | 24.736 |
| 1 | 8 | 171.538 | 0.165 | 22.493 |
| 1,002 | 1 | 827.426 | 31.820 | 50.688 |
| 1,002 | 8 | 168.495 | 15.116 | 29.452 |

These are median request round trips over three fresh checks following `reset`, seven unchanged checks and seven edits. The timer includes JSON communication, source reads and cache validation. It excludes process startup, writing the edits, export comparison and reference replay. The filesystem cache was warm. On eight domains the ratio of fresh to edited check times was 5.72× for the multi-file workload and 7.63× for the single file. A change to a widely unfolded definition can invalidate many more checks.

A separate one-shot run with this release on the full Lean export checked 175,539 declarations with four axioms and zero errors on eight domains in 53.4518 s. Loading took 12.3082 s and the kernel took 41.1436 s. This is a single observation and is slower than the preceding 48.7352 s sample.

## Deriving equality across modules

On the 10-core arm64 Mac, `make bench-derive JOBS=8` generated 256 independent modules and one entry module. Each module defines a polymorphic recursive tree, derives its equality instance and proves three facts by decision. The two exports had identical SHA-256 hashes. Leanox and standard Lean each accepted the resulting 3,609 declarations with zero axioms.

| Workload | 1 domain | 8 domains | Speedup |
| --- | ---: | ---: | ---: |
| Parse, elaborate and kernel-check 257 source files | 2.2859 s | 0.3781 s | 6.05× |

The [benchmark](tools/bench_derive.py) compares exports before timing. Each measurement starts a fresh process. Times are medians over three runs per configuration, ordered 1, 8, 8, 1, 1, 8. The separate replay in standard Lean is outside the timed region. Parallelism comes from the independent modules and kernel declarations. A single equality instance is generated on one domain.

## Dependent defaults and deriving in one file

On the 10-core arm64 Mac, `make bench-defaults JOBS=8` generated a [single source file](tools/bench_defaults.py) containing 256 structures. Each has three fields, a default that uses two later fields, two derived instances (`Inhabited` and `DecidableEq`) and two proofs. With the prelude before the addition of panic diagnostics, the native frontend and kernel checked 4,918 declarations with zero axioms. Both domain counts produced identical SHA-256 digests. Standard Lean accepted the source and replayed the generated export. To repeat both checks after timing, run `_build/default/bin/main.exe native --oracle --no-axioms -j 8 _build/bench/Defaults.lean`.

| Release build | One domain | Eight domains | Speedup |
| --- | ---: | ---: | ---: |
| Native check including bundled prelude | 0.4327 s | 0.1030 s | 4.20× |

Times are median wall times from three fresh processes per domain count, ordered 1, 8, 8, 1, 1, 8. Fixture generation, export comparison and standard Lean checks are outside the timing.

In a separate comparison, I supplied the same prelude file to both builds with `--prelude`. This earlier prelude omitted empty collection support. Both builds produced byte-identical exports for all 4,913 declarations. The baseline already supported the syntax and derivations. It searched the full list of instances and treated each derivation as a barrier. The new build filters candidates by inductive type and schedules independent instances together.

| Same external prelude | One domain | Eight domains |
| --- | ---: | ---: |
| Full search and separate derivations | 1.3524 s | 0.7251 s |
| Indexed search and parallel derivations | 0.4651 s | 0.1127 s |

At each domain count I alternated the two builds in the order A, B, B, A, A, B and took the median for each. This measures the combined effect on a workload with many instances of the same classes for distinct types. Files with few instances or dependent declarations offer less opportunity for these optimizations.

## Parallel source modules

On the 10-core arm64 Mac, `make bench-modules JOBS=8` generated a shared dependency, 1,000 client modules and an entry file importing them all. Each client has a recursive definition and a proof that depends on it. A single client offers no parallelism between those two declarations. This synthetic project has substantial parallelism across clients and a short dependency chain.

| Release build | One domain | Eight domains | Speedup |
| --- | ---: | ---: | ---: |
| Native check of 1,002 files, before section variables | 0.8207 s | 0.1597 s | 5.14× |
| Native check of 1,002 files, with section variable support | 0.8373 s | 0.1673 s | 5.01× |

Each time is the median process wall time over three runs per configuration. The final build's median internal load times were 0.1437 s and 0.0521 s, and the kernel medians were 0.6799 s and 0.1039 s. The runs include reading the files and checking all 2,463 declarations, including the bundled prelude, with zero axioms. Times exclude fixture generation, export and reference replay. Separately, the one-domain and eight-domain exports matched byte for byte and Lean's `leanchecker --from-export` accepted the result. This measures clean invocations with a warm filesystem cache. It does not measure incremental rebuilds or compare execution speed against standard Lean.

## After primitive validation

The release build now validates the computational dependencies of built-in reductions. It decodes the two embedded NDJSON snapshots at build time. The same 10-core arm64 Mac ran `make bench-compiled bench-native JOBS=8`. Each timing is a median of three runs. See the sections below for the exact workloads and earlier measurements.

| Workload | One domain | Eight domains | Speedup |
| --- | ---: | ---: | ---: |
| Native source, 2,462 declarations | 0.8331 s | 0.1616 s | 5.15× |
| Kernel reduction, 128 calls | 0.536676 s | 0.103220 s | 5.20× |
| Compiled, 128 calls | 0.007263 s | 0.006356 s | 1.14× |
| Compiled, 512 large calls | 0.503870 s | 0.087463 s | 5.76× |

Small compiled batches have shown both slowdowns and speedups across runs. The first implementation of the size guard called into Zarith for every addition. After testing for immediate integers first and reusing the predecessor in the generated tail loop, the large compiled serial median changed from 0.759692 s to 0.503870 s. These measurements combine both changes and system load varied.

An eight-domain replay with primitive validation accepted all 175,539 declarations of the Lean export in 44.6210 s (11.7398 s loading and 32.8812 s checking), including four axioms. This single sample preceded the immediate-integer fast path. A fresh release build with the fast path accepted the same export in 48.7352 s (12.5126 s loading and 36.2226 s checking). Neither sample is a controlled before-and-after measurement.

## Native source

On a 10-core arm64 Apple Silicon Mac using OxCaml 5.4.0+ox in release mode, `make bench-native JOBS=8` generated 1,000 independent recursive sequences and one proof by reflexivity for each sequence. The two dependency layers exercise lexing, parsing, equation compilation, evaluation of proofs and kernel checking. With the 537-declaration prelude, each run checked 2,537 declarations with zero axioms and zero errors. The expected numbers come from a separate iterative Python computation.

Median process wall time over three runs per configuration was **0.8024 s on one domain and 0.1851 s on eight domains**, a 4.33× speedup. The order was 1, 8, 8, 1, 1, 8. Separate serial and parallel builds produced byte-identical exports accepted by standard Lean. The timings exclude fixture generation, export writing and reference checking. This synthetic workload provides abundant parallelism. Files with long dependency chains may see much smaller gains.

An earlier build with a 462-declaration prelude measured 0.7876 s on one domain and 0.1495 s on eight domains. A prior run with the expanded prelude decoded sequentially measured 0.7839 s and 0.1790 s. The eight-domain samples vary, so the difference cannot be attributed entirely to the decoder. An earlier version with a 119-declaration prelude measured 0.7320 s and 0.1366 s.

## Compiled programs

The same Mac and release profile ran `make bench-compiled JOBS=8` before the prelude expansion. The workload uses `sumDown` from [Equations.lean](examples/Equations.lean), a recursive sum with an accumulator. Each result was checked against the arithmetic series formula. Each cell is a median of three runs. The executable build and check took 0.5044 s separately.

| Workload | One domain | Eight domains | Speedup |
| --- | ---: | ---: | ---: |
| Kernel reduction, 128 calls | 0.412703 s | 0.077674 s | 5.31× |
| Compiled, 128 calls | 0.005443 s | 0.005746 s | 0.95× |
| Compiled, 512 large calls | 0.469026 s | 0.073379 s | 6.39× |

The first two rows use counts 600 through 727. The last uses 150,000 through 150,511. Kernel timings cover reductions on an already checked environment. Compiled timings include process startup, JSON decoding, execution and output. The small compiled batch was slightly faster on one domain. The measurements describe these examples on this machine.

`make bench-build JOBS=8` generated the 1,000 sequences and 1,000 theorems from the native workload, compiled 128 named entry points and checked 8,192 calls against independent Python results after each build. Median wall time for checking, code generation, object compilation and linking was **2.7948 s on one domain and 1.3714 s on eight domains**, a 2.04× speedup over three builds per configuration. The measurements exclude generating the source and running the binaries.

## Export replay measurements

Single wall-time samples on a 10-core Apple Silicon Mac, arm64, OxCaml 5.4.0+ox, Dune release profile, 500,000 steps per declaration. Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) produced each file with `leanexport MODULE` using default options. Times include loading the NDJSON and native checking. They exclude export generation, reference replay, source elaboration and compilation. These are local observations under variable system load.

### Current checker

| Export | Declarations | Domains | Load (s) | Kernel (s) | Total (s) | Errors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Init | 59,979 | 1 | 6.9011 | 97.1181 | 104.0192 | 0 |
| Init | 59,979 | 8 | 4.9643 | 17.7845 | 22.7488 | 0 |
| Lean | 175,539 | 8 | 11.6571 | 37.5117 | 49.1688 | 0 |

The current Init comparison used the same release binary and file, serial first. Eight domains gave a 4.57× speedup including loading and 5.46× in the kernel. Other development checks ran during part of the serial sample. Both runs include recursor reconstruction and quotient signature validation. The Lean row used the same kernel before the CLI gained the optional axiom policy. After preserving leading implicit argument counts on import, another eight-domain run accepted all 175,539 declarations in 45.9561 s (11.4899 s loading and 34.4662 s checking). Some test runs overlapped that sample.

After adding preservation of interleaved implicit and instance binders, the reader and kernel accepted the same Lean export on eight domains in 44.0495 s (11.5385 s loading and 32.5110 s checking). This is a single sample. The input contained 175,539 declarations and four axioms.

### Earlier baseline

The following measurements preceded the extra signature comparisons for the four quotient primitives and recursor reconstruction.

| Export | Lines | Declarations | Domains | Load (s) | Kernel (s) | Total (s) | Errors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Init | 6,495,296 | 59,979 | 1 | 7.2163 | 117.8757 | 125.0920 | 0 |
| Init | 6,495,296 | 59,979 | 8 | 5.0180 | 21.2444 | 26.2623 | 0 |
| Std | 10,123,010 | 99,306 | 8 | 8.1524 | 32.7926 | 40.9451 | 0 |
| Lean | 13,186,176 | 175,539 | 8 | 11.7156 | 40.8964 | 52.6120 | 0 |

The two Init runs used the same executable and input, serial first. The measured speedup was 4.76× end to end and 5.55× in the kernel. The Std and Lean runs used the same kernel before the native source frontend was connected. These dependency closures overlap and their counts should not be added together.

All three exports include four axioms. Leanox reported 609, 1,026 and 2,985 trusted inductive or quotient declarations respectively. Standard Lean's `leanchecker --from-export` independently accepted the Lean export. These positive results demonstrate coverage on genuine exports. They cannot establish the rejection of all invalid inputs or equivalence to Lean.

## Input SHA-256

```text
93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba  Init.ndjson
f627086825ed65eb074acea582c1b72425ce1ec8d2e82afc77c46e177494101d  Std.ndjson
78efa68f2e872d49636dccf9517764297e2828eb3152fd37ca3ce2c23a7b4aa8  Lean.ndjson
```

Run `make bench MODULE=Init JOBS=8` to reproduce the comparison. Export order and hashes can vary by toolchain.

After adding quotient signature checks, a further release run of the same Lean export passed all 175,539 declarations in 52.1498 s (11.5979 s loading, 40.5518 s checking) on eight domains.

## Recursor reconstruction and specialized caches

After adding full comparison of generated eliminator types and rule terms, an eight-domain replay of the same Lean export passed all 175,539 declarations in 52.7357 s (11.3910 s loading, 41.3447 s checking). After specializing the substitution, inference and conversion caches for integer keys and pairs of ids, an eight-domain run passed in 49.1688 s (11.6571 s loading, 37.5117 s checking). Both samples overlapped some Lean Kernel Arena fixture generation. These single runs are directional measurements.

## Independent regression tests

At [Lean Kernel Arena b26c629](https://github.com/leanprover/lean-kernel-arena/tree/b26c629ba938b3b664b6efdbd772785ed0fe93b6), the local runner checked 223 exports with four domains per check. The `bugs` and `corner-cases` suites supplied 72, `other` supplied 10 and `tutorial` supplied 141. All 103 required accepts and 90 required rejects matched. The remaining 30 cases permit either outcome, with 13 accepted and 17 rejected. No run timed out or exhausted the step limit. The runner counts specific structural validation failures and disallowed unsafe or partial declarations as rejections. These four suites exclude the Arena performance tests and the large module benchmarks.

## Nested beta reduction

The pinned Lean Kernel Arena fixture `perf/beta-ladder` applies 2,000 nested lambdas to zero. The innermost sum reads all 2,000 arguments. Opening each binder separately used to copy most of the remaining term. The checker now opens a consecutive run together, checking each lambda body under arbitrary fresh variables and using actual arguments during reduction.

On an Apple Silicon Mac, these are three single-domain samples per release build. Other tests and fixture generation were running during some samples. The baseline executable was saved before editing the kernel. Maximum resident size is from macOS `/usr/bin/time -l`.

| Checker | Kernel seconds | Median total seconds including loading | Median peak resident bytes |
| --- | --- | ---: | ---: |
| Before | 12.8965, 13.2189, 13.2195 | 13.2276 | 1,832,812,544 |
| Batched substitution | 0.0078, 0.0074, 0.0079 | 0.0167 | 25,690,112 |

Every run accepted the same 21 declarations with zero axioms. This synthetic case isolates repeated substitution. It gives no estimate for ordinary library replay. The [model proof](proofs/OpenSubstitution.lean) establishes evaluation equivalence for binding expressions, leaving the connection to the executable open.

With the [Arena checkout](README.md#lean-kernel-arena) prepared, run

```sh
(cd _ref/arena && uv run lka.py build-test perf/beta-ladder)
make build
/usr/bin/time -l _build/default/bin/main.exe check -j 1 _ref/arena/_build/tests/perf/beta-ladder.ndjson
```

Input SHA-256 was `9a6bca5f9ece4c413b2b7b8b47d190029bcd4cda6f268b4a47cc1ae90c762741`.

## Delayed substitution under binders

In the Arena `app-lam` fixture, each of 4,000 nested lambdas is passed twice to a function. In `let-ladder`, additions separate 2,000 nested lets. Substituting into the entire remaining body on every descent repeatedly copies shared expressions. Keeping the active bindings in a stack lets inference reuse the original nodes. Each scope has its own type cache. Dependent applications still need their operand, so the checker closes it and uses the shared cache. At the end of a binder chain the checker also returns to that cache. Continuing with a separate cache through the whole body caused the Arena `fueled-chain` test to exhaust the step budget. It passed in 0.06, 0.09 and 0.12 seconds after this change.

On Apple Silicon with four domains, the Arena runner at 925242f measured 53.27 s for `app-lam` and 2.86 s for `let-ladder`. These are single process wall times. After the change, three runs with macOS `/usr/bin/time -l` gave the following results. Other jobs ran concurrently, so these synthetic examples illustrate the cost of term copying rather than throughput on typical proofs.

| Fixture | Wall seconds | Kernel seconds | Median peak resident bytes |
| --- | --- | --- | ---: |
| app-lam | 0.04, 0.04, 0.04 | 0.0107, 0.0102, 0.0119 | 50,593,792 |
| let-ladder | 0.03, 0.02, 0.02 | 0.0076, 0.0049, 0.0048 | 29,245,440 |

Use the nested beta reduction commands above with `app-lam` or `let-ladder` and `-j 4`. Both cases passed before and after. For the entire 46-case performance suite at 925242f, 29 verdicts matched and 17 cases exhausted the kernel step budget. A budget exhaustion gives no verdict, even for an expected rejection.

## Comparing branches before evaluation

At 439f247 the extended Arena suite returned 33 expected verdicts (31 accepts and two rejections) out of 46. All 29 previous successes retained their verdicts. The following four formerly exhausted the 500,000-step budget and now pass at that same limit. Times are single wall-clock observations on an Apple Silicon Mac using three domains with other work running.

| Fixture | Seconds |
| --- | ---: |
| ite-taken-branch | 0.19 |
| proj-lazy-struct | 0.02 |
| short-circuit-and | 0.15 |
| unfold-before-literal | 0.01 |

The checker can compare a selected branch before evaluating its contents. Congruence checks on projections and Boolean operations have a speculative limit so expensive discarded arguments can be skipped. Plain unfolding can explore up to 32 steps during alignment. The full checker still validates the types of both branches.

Seven expected accepts and six expected rejections remain unresolved due to the kernel step limit. Run the performance fixtures separately from the alpha suite.

```sh
(cd _ref/arena && uv run lka.py build-test 'perf/*')
make build
python3 tools/arena.py _ref/arena _build/default/bin/main.exe --suite perf -j 3
```

## Shared natural number offsets

At ab40c7e, the same 46 performance exports yielded 32 accepts and three rejections matching their expected outcomes. All 33 earlier verdicts were preserved. Six expected accepts and five expected rejections exhausted the unchanged kernel step budget.

The new results were `unfold-before-literal-fallback` (accept) and `unfold-before-literal-bad` (reject). Both took about 0.01 seconds in the three-domain run. In a separate four-domain check, the invalid declaration failed with a type mismatch at `Eq.refl`. The valid companion includes a sum whose first element is a literal and whose tail contains the expensive term.

When both sides reduce to the same base plus known natural offsets, the checker compares the offsets. It unfolds overloaded methods through their dictionaries before applying this rule. The [kernel model](proofs/Kernel.lean) proves the arithmetic implications for equal and unequal offsets. It does not establish that the executable always exposes the correct operands.

## Indexed list lookups

At 3c4fe2e, the three-domain performance run preserved all 35 previous verdicts and accepted two additional cases. The magma-list-deep-n21 and n36 checks finished in 0.26 and 0.90 seconds respectively. Of 46 exports, 34 matched an expected accept and three matched an expected rejection. Four expected accepts and five expected rejections still exhausted the 500,000-step budget.

Each checker retains the demanded prefix of its last list. Symbolic indices and missing cells fall back to the pinned Lean definition. Run `make prove-list-lookup` to check the [prefix equation](proofs/ListLookup.lean) in standard Lean and replay the export in LeanOx. The closure contains 574 declarations including propext. The equation covers successful selection. It does not verify the mutable cache implementation.

## Squared translations

At 04008e2 the three-domain performance run matched 34 expected accepts and five expected rejections. Only two outcomes changed. Both `proj-applied-struct-arg-bad` and `proj-applied-struct-bad` went from budget exhaustion to rejection. A separate four-domain run confirmed type mismatches for all four invalid declarations. Four expected accepts and three expected rejections still exhausted the 500,000-step budget.

For a natural function that adds k, squaring it n times adds k times 2ⁿ. The checker recognizes the exact composition step and checks that the base reduces to at most 32 successors of a fresh variable. Other shapes use ordinary reduction. Run `make -j 2 prove-reductions JOBS=4` to check and replay both reduction proofs. The [squaring proof](proofs/FunctionSquare.lean) establishes the equation given the translation hypothesis. It does not verify the OxCaml recognizer.

## Finite and optional indexing

At e401208 the three-domain performance suite recorded 34 expected accepts and six expected rejections. The only change from 04008e2 was `short-circuit-and-bad`. A four-domain rerun rejected the declaration with a type mismatch in 0.67 seconds. Four expected accepts and two expected rejections exhausted the step budget.

`make prove-list-lookup JOBS=4` checks the [list equations and digit example](proofs/ListLookup.lean) in standard Lean, then replays 3,519 declarations with three axioms in LeanOx. The previous checker exhausted the budget on the final digit. Changing just the last digit of the exported input from 9 to 8 caused a type mismatch with the new checker. The full string countermodel still exhausts the budget.

## Boolean guards and list updates

At f110401, 34 valid and all eight invalid performance exports matched their expected verdicts. The only changes were `ite-taken-branch-bad` and `loop-unfolded-once-bad`, rejected in 0.67 and 0.17 seconds respectively with three domains. Single-domain checks confirmed type mismatches. The field cancellation and three magma pair exports still exhausted the 500,000-step budget.

Comparing Boolean guards first can skip comparing suspended loop bodies when the guards differ. Ordinary reduction still handles distinct guards that select equal values. The checker also counts concrete list spines and reduces list updates one cell at a time. The [list proof](proofs/ListLookup.lean) now covers replacement after a prefix, out-of-range writes and length under append. Its combined replay checked 3,523 declarations with three axioms.

## Ordering and field certificates

At 2bad666, 35 expected accepts and eight expected rejections matched in the performance suite. Only the three magma pair exports exhausted the 500,000-step budget. The sole changed verdict was `grind-field-kernel-cancel`. Its 20 certificates passed in 27.47 seconds on three domains during concurrent tests. Replacing the right polynomial of the first certificate with a variable caused a type mismatch.

The direct natural comparison requires the pinned standard instance and two concrete numerals. A regression test supplies a custom ordering that returns greater even on equal inputs. The [Lean equations](proofs/Ordering.lean) cover the standard comparison, ordering composition and conditional selection. Run `make prove-ordering JOBS=4` to replay 406 declarations with one axiom. This verifies the equations independently of the OxCaml implementation.

## Finite decisions

At 68cf481 all 46 performance exports matched the expected outcomes on three domains, with 38 accepts and eight rejections. The 500,000-step limit per declaration was unchanged. The only changes since 2bad666 were the three previously unresolved accepts.

| Export | Wall time during concurrent testing |
| --- | ---: |
| magma-list-pair-n7 | 0.06 s |
| magma-list-pair-n21 | 0.24 s |
| magma-string-pair-n9 | 2.77 s |

The checker enumerates domains of at most 128 elements for chains of standard finite universal decisions ending in standard Fin equality. It builds proofs for each index, applies the supplied decision lambdas and stops at the first false result. Other shapes fall back to ordinary reduction. Indexed list reads now include successful List.getD lookups.

Changing the shared zero multiplier to one in the seven-element operation caused a type mismatch in the countermodel proof. The [finite decision proof](proofs/FiniteDecision.lean) and examples replayed with 834 declarations and two axioms. Run `make prove-finite JOBS=4` to reproduce that check. The proof establishes the enumeration equation independently of the implementation.
