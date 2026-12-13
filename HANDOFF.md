# LeanOx development handoff

## 2026-12-13 · Nested beta reduction

Commit 925242f batches consecutive lambda applications. See [the measurements](BENCHMARKS.md#nested-beta-reduction) and [ladderBeta](proofs/OpenSubstitution.lean). Both kernels checked the model without axioms. Release tests passed, including rejection of a lambda body that would type-check only after substituting a specific input. The optimized checker passed all 226 alpha Arena exports and the Lean.olean closure with 175,539 declarations and four axioms. The published alpha remains unchanged.

All 46 Arena performance exports are built locally. A separate run of `python3 tools/arena.py _ref/arena CHECKER --suite perf -j 4` started at this checkpoint. Inspect its results before repeating. The app-lam fixture exercises alternating applications and lambdas under a constant head, which the beta optimization does not cover.

## 2026-12-13 · Parallel checker alpha

The [GitHub prerelease](https://github.com/querygraph/leanox/releases/tag/v0.1.0-alpha.1) is public. Both Macs downloaded all six assets anonymously and compared them byte for byte with the staged artifacts. Both architectures passed the isolated installation test on the downloaded packages. A clean public clone at the tag reproduced the named source archive exactly and passed the demo check. Preserve the published tag and assets for reproducibility.

The tagged commit is [416378e](https://github.com/querygraph/leanox/commit/416378eb7663a906c92644ca3324fee990d8b7a0). See the [release notes](release/0.1.0-alpha.1.md) for the archive hashes and [the announcement](blog/leanox.md) for the project goals and an executable rejection example.

Both macOS packages passed isolated installation checks. Run `release/check-install.sh _build/preview` on each architecture with the matching source, checksum and binary files present. The Apple Silicon source archive passed `make build test oracle` and the kernel, scheduler and array proof targets. Both kernels accepted the models. Correspondence with the executable remains open.

The distributed source compatibility run at b7881f6 passed 147 selected modules, 1,446 signatures, 714 structural body comparisons and 23 body comparisons by conversion. Subsequent commit 54fc96b added inference for implicit fields in record literals and passed the targeted regressions. Rerun the full selection after further frontend changes.

Next priorities include broader Kernel Arena coverage, Mathlib replay, and native frontend support for well-founded recursion and arithmetic tactics. Keep release measurements tied to their tested commits.
