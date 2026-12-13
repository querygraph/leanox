# Leanox handoff for Fable

Keep this log current at each verified checkpoint. Put the newest entry first. Record the code commit, what actually ran, outstanding failures, and any live jobs. Keep machine-specific details in the local .git/LEANOX-RESUME.md history.

## 2026-12-13 · ab3c5a2 · Capitola

Private querygraph/leanox branch `checkpoint/simp-index` pushed and verified. No Leanox jobs left running from this session. The older local resume file starts with a stale commit. Preserve `_ref`, `_build/preview` and `_build/resume` across restarts. Avoid `dune clean`.

The goal remains full Lean compatibility in OxCaml using slean as a reference, parallel execution, and correctness proofs in Lean and Leanox wherever possible. Keep the repo private. No release, merge or rename has been agreed. Read README.md, ARCHITECTURE.md and BENCHMARKS.md for scope and limitations.

### Verified here

- Added named and bare `intros` in lib/parser.ml and lib/native.ml. Bare introduction follows Lean's getIntrosSize without unfolding definitions. Added dependent and named examples in proofs/Destructuring.lean.
- Release-profile dune runtest passed. Standard Lean accepted the fixture and replayed 43 generated declarations. Leanox reported zero errors and zero axioms. Output directories matched byte for byte at 1 and 4 domains.
- Parser reached 481/2419 files (19.9%), 254 with declarations, up from 479 and 252 with no prior parse successes lost. New parses are BVDecide Circuit/Impl/Operations/Eq and Not. Local results in `_build/resume/intro.tsv`. Neither new parse has been verified end to end.
- Last full stock check predates this change. 140/140 selected unchanged modules passed, 1411 signatures, 708 structural body matches and 20 by conversion. See `_build/resume/divisors-4du7dQEE/full{1,2}.log`. This measures selected modules only. Full compatibility and self-verification remain open.

### Next work

1. Reproduce `Init/Data/Option/Function.lean` at line 20. After named intros, `cases a <;> cases b` generates four goals followed by four bullets. Inspect parser subgoals and native CaseGoals. Preserve branch order across nested splits and check that `simp at hab` closes impossible branches. Add a minimal Lean fixture and compare generated proofs with Lean before claiming the source passes.
2. Investigate `Init/Control/Lawful/MonadAttach/Instances.lean` line 21, which still fails near the semicolon in `intros; rfl`. Test bare intros on let bindings and on goals with no visible binders.
3. Check the two new BVDecide parses through elaboration and replay. Rerun stock comparisons after changes. Keep parser counts separate from kernel and source comparisons.

### Reproduce on Capitola

```sh
git status -sb
eval "$(opam env --switch=5.4.0+ox --set-switch)"
export PATH="$(echo ~/.elan/toolchains/*4.36.0/bin):$PATH"
lean --version
dune runtest --profile release -j 6
make source-coverage JOBS=6
lean proofs/Destructuring.lean
out=$(mktemp -d)
for j in 1 4; do
  _build/default/bin/main.exe build --oracle --no-axioms -j "$j" -o "$out/$j" proofs/Destructuring.lean || exit 1
done
diff -qr "$out/1" "$out/4"
```

For a local full selected suite use `make check-stock JOBS=6 STOCK_WORKERS=2 STOCK_BATCH=16`. In test/stock.py JOBS is the total budget split across workers.

### Approved worker arrangement

Keep Capitola as driver with six jobs. Morrobay gives Talmud replay burst priority. Use `taskpolicy -b nice -n 19` for remote work, at most 12 aggregate jobs during activity (3 workers × 4 domains), up to 16 when quiet. Check live load and jobs before starting. Never interrupt Talmud. For distributed checks use identical source and toolchains, equal batch size, complementary STOCK_SHARD values 1/2 and 2/2, and verify both exit codes and combined module coverage. Last run took 274 s on Capitola for 73 modules and 214 s on Morrobay for 67 plus 24 s remote build. A source transfer measured 2.1 s. Dynamic balancing is still a proposal.
