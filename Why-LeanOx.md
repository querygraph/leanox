# Why implement Lean in OxCaml?

[Leanox](README.md) explores whether we can keep a theorem prover’s implementation close to its mathematical description while making effective use of many cores. [slean](https://github.com/vjeux/slean), written in Rust, gives us a working design to learn from and an independent implementation to compare against.

The strongest case for OxCaml is the combination of ML’s fit for symbolic computation, automatic management of shared expressions, and control over the cost of temporary data. Whether that combination beats Rust on a given workload is an empirical question.

## What changes when we use OxCaml?

Consider substituting an argument into a proof. The checker walks an expression, tracks how many binders it has crossed, replaces references to the argument, and reuses subexpressions that cannot change. A shared subexpression may occur thousands of times. Preserving that sharing can matter more than the cost of any single visit.

In [Leanox’s term store](lib/term.ml), algebraic data types describe the expression forms and pattern matching expresses the cases of the algorithm. Immutable references let several expressions share a subtree. The garbage collector reclaims unreachable nodes. We still use arenas, intern scratch terms, and cache transformations to avoid repeating work. OxCaml’s unboxed tuples let us compute several properties of a new term together without allocating a temporary tuple on the heap.

Rust also supports algebraic data types and pattern matching. The tradeoffs become clearer when we look at how the implementation manages storage and concurrency.

| Design question | OxCaml | Rust |
| --- | --- | --- |
| How do we share a large expression graph? | Immutable references and garbage collection simplify sharing across different lifetimes. | Arena indices or reference counting give the programmer explicit control over storage. |
| How do we keep temporary work cheap? | Unboxed representations and local allocation can reduce pressure on the collector. | Stack values, borrowing and bulk arena reclamation give predictable control over allocation. |
| How do we isolate parallel work? | Domains can share immutable inputs and keep mutable scratch state private. OxCaml modes can express additional restrictions on sharing. | Ownership and the `Send` and `Sync` traits enforce many restrictions on sharing at compile time. |
| What should we watch in production? | Allocation rate, garbage collection pauses and memory retained by shared graphs. | Arena lifetime, synchronization costs and the complexity of ownership across long-lived caches. |

The productivity question is whether the ML implementation stays easier to change as Lean compatibility grows. That is a hypothesis we can test by following the cost of implementing and maintaining the same features in both projects.

## Which internals can we change?

Leanox owns the term representation, reduction and equality algorithms, checker, scheduler, native frontend, module reader and writer, and supported compiler and runtime paths. We can change how a term is stored, shared and scheduled together, then use the same proof corpus to check the result. The native executable contains no Rust code.

The [command you run](README.md#checker-preview) determines where that control ends. Native elaboration runs in OxCaml for the supported subset. The `verify` command uses standard Lean to elaborate source, then runs the OxCaml checker on the export. In that path, a faster Leanox checker cannot shorten time spent in Lean's elaborator. Optional oracle checks also invoke standard Lean to validate our work.

Internal representations can change freely as long as the observable behavior remains compatible. For example, two binder annotations can have identical kernel types while requiring different argument inference. Sharing the underlying term is safe only if the elaborator retains the annotations separately.

## What can we optimize once the port is complete?

A complete native port would give Leanox the same freedom to refactor across stages that motivates slean. We can already optimize the stages we own. Once the entire pipeline runs in OxCaml, we can follow a bottleneck from source text to checked proof and change every stage that contributes to it.

Suppose profiling shows that elaboration and kernel checking repeatedly reduce the same large expression. We could preserve shared nodes across that boundary, store frequently used metadata in unboxed fields, and give each domain a local reduction cache. The kernel would still compute its own answers. Reusing an unchecked result from the elaborator would make the kernel depend on the correctness of that code.

We could also use the declaration dependency graph to start work on the longest chain early and let other domains take independent proofs as they become ready. On a file dominated by one sequential chain, making each reduction cheaper may save more time than adding workers.

We would test each change on the same files with one and many domains, measuring elapsed time, allocation and peak memory. A cache that saves CPU time can still slow a build if it keeps too many terms alive. We would also compare declarations, replay proofs in standard Lean and check that invalid inputs still fail.

## What parallelism has delivered

Leanox schedules independent declarations, checks proofs in parallel and distributes batches of compiled calls across domains. Separate machines can also divide a verification suite. These are different kinds of parallelism. A faster suite does not imply a faster individual proof.

The following measurements compare Leanox with itself on one and eight domains on a 10-core Apple Silicon Mac.

| Workload | 1 domain | 8 domains | Speedup |
| --- | ---: | ---: | ---: |
| [Elaborate and check 256 independent tree families](BENCHMARKS.md#boolean-equality-and-proofs) | 1.5679 s | 0.2769 s | 5.66× |
| [Simplification with distinct function heads](BENCHMARKS.md#simplification-across-declarations) | 0.5185 s | 0.1299 s | 3.99× |
| [Simplification with a shared function head](BENCHMARKS.md#simplification-across-declarations) | 0.2832 s | 0.0856 s | 3.31× |
| [Run 256 compiled tree comparisons](BENCHMARKS.md#boolean-equality-and-proofs) | 0.1965 s | 0.0712 s | 2.76× |

The tree benchmark illustrates why scheduling matters. The old scheduler treated unrelated types named `Tree` in different namespaces as potentially dependent. Resolving qualified names more precisely raised the eight-domain speedup from 1.95× to 5.66×. The exported proofs stayed byte-identical. The same scheduling insight could benefit a Rust implementation.

A fair comparison with slean still requires identical inputs, equivalent checks, the same hardware and worker budgets, and measurements of elapsed time, CPU time and peak memory. We should measure cold imports separately from repeated checking and include both independent declarations and long dependency chains. **These results establish parallel scaling within Leanox. A speed advantage over slean remains unproven.**

## What independent implementations buy us

An independent checker can expose mistakes in how another implementation handles universes, reduction, recursive definitions or imported declarations. A disagreement gives us a concrete case to investigate. Agreement is useful evidence, although implementations that share a design can also share a bug.

Our correctness goals have three layers.

1. **Cross-check generated proofs.** Have standard Lean replay Leanox output and compare the declarations against what the original source means. A valid proof of the wrong statement would still pass a kernel check.
2. **Check the models in both systems.** Formalize invariants of the checker and scheduler in Lean, then check those proofs in standard Lean and Leanox. The [kernel](proofs/Kernel.lean) and [scheduler](proofs/Scheduler.lean) models are starting points.
3. **Connect the models to the executable.** Prove that the OxCaml implementation preserves the properties of the formal models. This is the hardest open step. Self-checking alone cannot establish the soundness of the checker that performs it.

Even at equal speed, a second implementation would give Lean users another way to validate proofs and investigate discrepancies. The opportunity for Leanox is to make that independent implementation readable enough to audit and fast enough to run routinely.
