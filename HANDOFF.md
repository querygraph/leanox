# LeanOx development handoff

## 2026-12-13 · Parallel checker alpha

The tested alpha candidate is [416378e](https://github.com/querygraph/leanox/commit/416378eb7663a906c92644ca3324fee990d8b7a0). See the [release notes](release/0.1.0-alpha.1.md) for the archive hashes and [the announcement](blog/leanox.md) for the project goals and an executable rejection example.

Both macOS packages passed isolated installation checks. Run `release/check-install.sh _build/preview` on each architecture with the matching source, checksum and binary files present. The Apple Silicon source archive passed `make build test oracle` and the kernel, scheduler and array proof targets. Both kernels accepted the models. Correspondence with the executable remains open.

The distributed source compatibility run at b7881f6 passed 147 selected modules, 1,446 signatures, 714 structural body comparisons and 23 body comparisons by conversion. Subsequent commit 54fc96b added inference for implicit fields in record literals and passed the targeted regressions. Rerun the full selection after further frontend changes.

Next priorities include broader Kernel Arena coverage, Mathlib replay, and native frontend support for well-founded recursion and arithmetic tactics. Keep release measurements tied to their tested commits.
