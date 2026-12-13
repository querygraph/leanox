# LeanOx and the proof checker that has to say no

![A red ox leaps over a city toward three figures on a rooftop](../cover/leanox-headboard.png)

*December 13, 2026 · Parallel checker preview*

The first thing I want you to try with LeanOx is to break addition.

We ship a little file in which somebody has replaced natural number addition with the following function.

```lean
fun (a b : Nat) => a
```

It has exactly the right type. Give it two natural numbers and you get a natural number back. Give it 2 and 3 and you get 2.

Why would a proof checker care? After all, you can define that function in Lean and prove perfectly good theorems about it. The trouble starts when you call it `Nat.add` and the checker has a shortcut for computing natural number sums. Unfold the definition and you get 2. Take the shortcut and you get 5. A checker that accepts both answers as equal has a serious problem.

On a Mac you can [download the checker preview](https://github.com/querygraph/leanox/releases/tag/v0.1.0-alpha.1) and follow the [bundled examples](https://github.com/querygraph/leanox/blob/main/PREVIEW.md#try-the-checker) without installing Lean.

Here is how to run that experiment from a LeanOx source checkout with the [build dependencies](https://github.com/querygraph/leanox#build) installed.

```sh
make build
L=_build/default/bin/main.exe
"$L" check --no-axioms -j 4 test/data/demo.ndjson
"$L" check -j 4 test/data/altered-add.ndjson
```

The first file passes with 96 declarations and zero axioms. The second command should exit with status 1 and tell you that the body of `Nat.add` differs from Lean 4.36.0. That failure is one of my favorite features of our first alpha.

## Why build another Lean?

[Lean](https://github.com/leanprover/lean4) lets us write a mathematical argument and ask a computer to check it. The elaborator figures out much of what we left implicit. Tactics help construct a proof. At the end, a comparatively small piece of software, the kernel, has to check the resulting term.

That division of labor gives us a place to start. We can take a proof that Lean has already constructed and ask a second implementation to check it. We can do that long before our own elaborator knows how to read the source that produced it.

[Vjeux’s slean](https://github.com/vjeux/slean) gave us a working design in Rust and a starting point for the port. We wanted to see how far we could take the same idea in OxCaml. In an ML language we can describe each form of a proof term directly and use pattern matching to write the algorithms that walk it. Immutable subterms can be shared across workers. OxCaml also gives us control over allocation in those walks, where even a small temporary object can be created millions of times.

The interesting part for me is that we get to change the whole path through the system. A choice we make while resolving a name can determine how many cores are busy a moment later.

## The 256 trees that had to wait in line

We put 256 independent recursive tree types in a single Lean file. Each lived in its own namespace. Each was called `Tree`. For every type we asked LeanOx to generate an equality test and proofs about that test.

On a ten-core Apple Silicon Mac, going from one worker to eight gave us a speedup of just 1.95×. Why were independent trees waiting for one another?

Our scheduler was treating the bare name `Tree` as a possible method call while trying namespace prefixes. Every earlier tree with the same short name looked like a potential dependency. We taught the scheduler to check the qualified names directly and save the method search for dotted syntax.

| Parse, elaborate and check the file | One worker | Eight workers |
| --- | ---: | ---: |
| Before | 1.578 s | 0.811 s |
| After | 1.568 s | 0.277 s |

The single-worker time barely moved. The eight-worker speedup rose to **5.66×**. The proof export stayed byte-for-byte identical. Both kernels accepted all 3,508 declarations without axioms.

You can [repeat the experiment](https://github.com/querygraph/leanox/blob/main/BENCHMARKS.md#boolean-equality-and-proofs). It measures one deliberately parallel workload. A long chain of proofs where each theorem depends on its predecessor gives the scheduler much less freedom. We still need a controlled comparison with slean.

## What the alpha checks

We unpacked the Apple Silicon and Intel Mac builds of LeanOx 0.1.0-alpha.1 and pointed each at Lean 4.36.0’s compiled `Lean.olean` module. Following its imports brought in **175,539 declarations**. Both runs finished with zero errors and reported four axioms. An axiom is an assumption the checker carries forward. It is worth knowing which assumptions came along with a proof.

The Apple Silicon package also passed 226 [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena/tree/b26c629ba938b3b664b6efdbd772785ed0fe93b6) exports. Of those, 106 had to pass, 90 had to fail, and 30 permitted either result. The altered addition example is a separate regression test we ship with LeanOx.

There is a considerable stretch of road between checking a compiled library and rebuilding it from source. Our native frontend can already handle a selection of unchanged Lean modules. We want to cover the whole language, build Lean and Mathlib, and check more of our own correctness arguments in both systems. The [kernel](https://github.com/querygraph/leanox/blob/main/proofs/Kernel.lean) and [scheduler](https://github.com/querygraph/leanox/blob/main/proofs/Scheduler.lean) models are early steps. Proving that the running OxCaml code implements those models remains open.

If you try [LeanOx](https://github.com/querygraph/leanox), I’d especially like to hear about a small proof that the two checkers disagree on. Please include the Lean version, the command you ran and what each checker said. A five-line example that makes a checker say yes when it should say no could be the most useful benchmark we get.
