# Leanox handoff for Fable

Keep this log current at each verified checkpoint. Put the newest entry first. Record the code commit, what actually ran, outstanding failures, and any live jobs. Keep machine-specific details in the local .git/LEANOX-RESUME.md history.

## 2026-12-13 · 39d292a · Alpha distribution checks

Keep 416378e as the packaged candidate. The two release/ files are external QA and release notes. Both Macs passed release/check-install.sh _build/preview using the assembled archives with isolated PATH and HOME. A one-byte change to an arm64 package copy failed before unpacking. The release notes command also passed under a clean environment. On arm64, fresh source extraction outside the checkout passed make build test oracle including 34 stock modules. Separate clean extraction passed make prove-kernel prove-scheduler prove-arrays JOBS=3 with Lean replay. Logs in _build/resume/alpha-kQZkkLJN/install. No live jobs.

Keep the repository private. No tag or external release authorized. Developer ID signing, notarization and Gatekeeper behavior on browser downloads are unverified. Continue checker work against the larger Arena suites while awaiting a publication decision.

## 2026-12-13 · 416378e · Alpha priority

The user updated the active goal to prioritize the parallel checker alpha. The private candidate is 416378eb7663a906c92644ca3324fee990d8b7a0. Keep the repo private and do not publish without authorization. Both Macs rebuilt from git archive with identical 263-file source packages. The local _build/preview directory holds the combined checksums, per-platform manifests and three archives. Previous packages saved under _build/resume/alpha-kQZkkLJN/previous. No live jobs.

Both packaged binaries passed isolated positive/negative checks, serial/parallel export identity, roundtrip, domain cap, evaluation, compilation and standard Lean oracle on Loops.lean. The Lean.olean closure had 175539 declarations, 2985 inductives/quotients, 4 axioms and 0 errors on both machines (arm64 6 domains 32.19 s, Intel 12 background domains 38.92 s, single runs). Packaged arm64 passed 226 Arena exports including init-prelude, init and std. Run python3 tools/arena.py _ref/arena CHECKER --suite small --suite core -j 6. Perf generation intentionally interrupted when alpha became priority. No full Arena or Mathlib claim.

Next prioritize independent install and distribution checks. No Developer ID signing or notarization. Source and binary hashes from SHA256SUMS follow.

```
7e340811ddd45a553438c9c39447966a368f682bdc3e041d3630bc6daa2b3618  leanox-0.1.0-alpha.1.tar.gz
9fb3fc323b66b53b2b50b86d4aab22c7db1efb9fcf9414d7d89a37e3daf02f44  leanox-0.1.0-alpha.1-macos-arm64.tar.gz
c393d651960afa502ebd2c43df6a4578c2d1694b71aec302e5805237f750c887  leanox-0.1.0-alpha.1-macos-x86_64.tar.gz
```

## 2026-12-13 · 54fc96b · Capitola

Verified b7881f6 on both hosts with matching source hashes and plan 3f11b6f37e11e57beaecc5a7a65ecdf9f4f1698893a0afdc16e03f829472f78d in _build/resume/append-7jaF768t. All 147 distinct modules passed, 1446 signatures, 714 structural bodies, 23 by conversion. Capitola 76 in 169 s and Morrobay 71 in 206 s after 22 s build.

54fc96b adds implicit field inference for named records with supplied explicit fields. Updates and omitted defaults retain the existing path. SectionUniverses passed standard Lean and native oracle on one and four domains with zero axioms. Both rejected conflicting and unconstrained widths. Release dune runtest passed. Pinned four small Arena suites passed 223/223 including 30 either. Existing preview archives verify but predate these changes. No jobs active.

For a checker milestone, repackage both Macs from the same verified revision and test clean installs. For slean K1 comparison, extend Arena beyond the four small groups, verify the Arena Mathlib export and run all 20 lean-bench exports. No publication authorized.

## 2026-12-13 · 3fa68e7 · Capitola

Append passed on six domains. Lean replayed 17 declarations and checked nine signatures and the blastAppend body. The discrepancy in AppendTarget.rec was specialized Nat.add. Stock.lean now checks the precise closed dictionary application by kernel conversion before rewriting the reference and comparing the full block. A temporary negative test replacing a rule RHS with Nat.zero failed at AppendTarget.rec as expected. ToString.Basic passed again. Current selection totals 147 modules, 1,446 signatures, 714 structural bodies and 23 by conversion. These are cumulative targeted results since the last 144-module run. Rerun the distributed suite next. No jobs active.

## 2026-12-13 · 1712500 · Capitola

**Usage guard for Astra** — Run `python3 .git/leanox-quota.py` at the start of each goal continuation, before expensive work and before finishing. This local helper queries Codex account/rateLimits/read. Exit 99 means weekly remaining is at or below 1%. At that point stop work and pause the goal per user request. Recheck API failures before continuing. No separate Astra bucket was reported. This is polling, with no background daemon. Keep routine quota reports quiet until about 5% remaining per user request.

Section structures now select dependencies from a field telescope probe. Implicit fields and equality transport (▸) supported for the tested cases. Section type reconstruction is partial and transport currently abstracts structurally matching occurrences. Release dune runtest passed, 115 SectionUniverses declarations replayed axiom-free and identical on one/four domains. Parser 485/2419, 258 with declarations. Stock suite now lists 146. GetLsbD passed separately with six signatures and one matching definition body before the transport addition. Last combined run was 144. No live jobs.

Next, Append.lean passes standard Lean replay of all 17 declarations, but the strict shared-family comparison fails at AppendTarget.rec. Do not count it yet. See _build/resume/append-stock.log and saved _build/resume/packed-MKrskoA7/append-candidate.py with Stock.lean. Check recursor universe order, binders and rules before retrying body conversion. Logs and exports for transport tests also in packed-MKrskoA7. Why-LeanOx.md now covers control over native versus delegated code paths.

## 2026-12-13 · d998deb · Capitola

e0ccba6 supports a pending proof premise across successive rw steps. Standard Lean trace in _build/resume/rw-HtLmb2Tx/Trace.lean. Index proofs can be inferred when the rewritten equality closes. The implementation handles one remaining side proof with a continuation. Multiple unresolved premises and arbitrary main-goal scripts still need work. Regression tests passed including rejection of a missing premise. Full distributed stock verification at e0ccba6 includes BVDecide Operations/Eq, checked by kernel conversion for mkEq. Verified 144 distinct passes, 1429 signatures, 713 structural bodies and 21 by conversion in _build/resume/rewrite-cGWHkqtX. Capitola 73 in 213 s and Morrobay 71 in 183 s plus 17 s build.

Latest revision adds quantified local simp facts, including a direct proof path for the axiom-free prelude. Fixed an induction regression by exposing reducible equality heads. Release dune runtest passed (test2.log). Verified Operations/Reverse separately on the final revision, three declarations replayed, two signatures and blastReverse by conversion (_build/resume/reverse-stock.log). Suite now contains 145 modules. No single 145-module run yet. No live jobs.

Next, try Operations/Append, Extract, GetLsbD and Replicate. Their structure declarations use implicit fields such as {lw : Nat}. Preserve field metadata, reconstruct hidden arguments for anonymous constructors and handle dependent transport in Append. Keep running the 1% guard.

## 2026-12-13 · 36d6868 · Capitola

f09e301 preserves nested callback binder kinds through source elaboration and module IO. Both explicit and unconstrained negative controls rejected. Standard Lean and Leanox imported the generated SectionUniverses callback module and checked its consumer. Full suite on this revision passed 143 distinct modules with 1427 signatures, 713 structural and 20 converted bodies, 688 constructor combinations and one Option proof. Verified plans and logs in _build/resume/callbacks-xfXOD4cj. Capitola 73 in 171 s, Morrobay 70 in 187 s plus 20 s build. Parser still 483/2419.

The following revision adds let-local conversion, open beta under dependent binders and zeta during unfolding. Release dune runtest passed, SectionUniverses 82 declarations replayed with zero axioms and identical one/four-domain exports in _build/resume/zeta-jHGGChgI. Rechecked Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Operations/Not, both signatures and blastNot body match. No live jobs.

Next, Eq.lean in the same directory now elaborates mkEq and reaches rw in decl_eq. Inspect Tactic.specialize_rule, discharge and native Rewrite. Determine which of fold_decl_eq or zip_decl_eq fails and verify how Lean schedules side conditions for index bounds. Keep the continuation for the main goal distinct from unresolved proof arguments. This module is still outside the stock pass count.

## 2026-12-13 · cbdefa7 · Capitola

Auto-bound section parameters, independent universe specialization, structure instance fields and named dependent projections now cover Std/Http/Server/Handler. Release dune runtest passed. Lean replayed 60 SectionUniverses declarations without axioms and 1/4 domain output matched byte for byte. The former negative variable test needs autoImplicit false, verified against Lean both ways. Parser coverage 483/2419, 256 with declarations and no lost parses.

Full stock check passed 142 distinct modules. Verified both logs against the shared plan in _build/resume/fields-tAvTMqe7. Totals 1425 signatures, 712 structural bodies, 20 bodies by conversion, 688 constructor combinations and one Option proof. Capitola 73 in 170.89 s and Morrobay 69 in 199.63 s after 20.88 s build. No live jobs.

Next, preserve implicit binder metadata inside higher-order argument types across native parsing and olean import. Local repro files in _build/resume/fields-tAvTMqe7. Dependent.lean passes standard Lean only. consume takes f of type ∀ {n : Nat}, α → (Fin n → α) → α. Passing project should infer n through the dependent argument. Expected.lean (unused n) and Explicit.lean (explicit n) must remain rejected per standard Lean. Arrow.lean isolates the alternative syntax {n : Nat} → … currently parsed as a record. Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Operations/Not now fails on blastNot in the operator instance at line 30. Eq still has a type mismatch at line 25. Neither counts as a stock pass.

## 2026-12-13 · ffa21d2 · Capitola

Omitted strict binder types already worked. Directly annotated local function parameters now retain binder kinds and names independently of the interned Pi type. Release dune runtest passed including an explicit-argument rejection test. SectionUniverses replayed 32 declarations with no axioms, identical on 1 and 4 domains. Logs in _build/resume/direct-ykGrXI9G. Option.map_injective passed its stock signature check again. Full stock suite last ran at 826177c. No active jobs.

Next, check binder annotations on imported higher-order domains and on unannotated introductions from expected types. The current local table records syntax annotations. Init/Data/Function line 35 also needs grind attribute handling, including registration semantics. Keep the pending BVDecide checks in view.

## 2026-12-13 · 94503a7 · Capitola

826177c recovered strict implicit binders from imported definitions. Full stock suite passed 141 distinct unchanged modules including Init/Data/Option/Function, 1412 signatures, 708 structural bodies and 20 by conversion, 688 constructor combinations and one Option cases proof. Both plans and logs verified in _build/resume/binders-UskWuAVk. Capitola 73 in 215 s, Morrobay 68 in 228 s plus 20 s build.

The newer source changes preserve strict quantified binders in native definitions and binary output. Release dune runtest passed on both revisions. Rechecked Option.map_injective on the newer revision. Parser unchanged at 482/2419, 255 with declarations. SectionUniverses replayed 30 declarations without axioms, identical bytes on 1 and 4 domains. Separate Consumer.lean importing the generated olean passed both Lean and Leanox. Stock and consumer runs include standard imported axioms. No active jobs.

Next, test omitted endpoint types in ∀ ⦃a b⦄, f a = f b → a = b and local functions with directly annotated implicit Pi types. Current local application support recovers metadata from a single definition unfolding. Also investigate Init/Data/Function line 35 and the pending BVDecide modules. Why-LeanOx.md records design tradeoffs.

## 2026-12-13 · 0a45424 · Capitola

Callback domains now constrain auto-bound universes through nested applications. Terminal simp at a hypothesis can eliminate incompatible constructors. Explicit rfl following simp at remains a separate tactic. Release dune runtest passed. Standard Lean replayed SectionUniverses (27 declarations) and Simplification (19) with identical one and four domain outputs and no axioms. Lean emits unused-variable warnings in the two new simp fixtures. No new full stock run or live jobs.

Next, rerun the stock command below. Option.map_injective now reaches the final hf hab. The equality proof is supplied where the first implicit endpoint is expected. Function.Injective unfolds to two strict implicit binders. Inspect local_apply and fields in lib/native.ml, lib/application.ml and binder metadata in lib/olean_decode.ml. Preserve binder information through unfolding. A diagnostic @hf _ _ hab also failed with unknown constant hf. No claim of a new stock pass.

## 2026-12-13 · 927d62b · Capitola

Chained case splits now share bullets in constructor order. Release dune runtest passed. Standard Lean replayed all 44 Destructuring declarations and one and four domains produced identical output with zero axioms. Parser coverage is 482/2419 with 255 containing declarations and no losses against intro.tsv. See _build/resume/chain.tsv. No live jobs.

Next, Init/Data/Option/Function parses but native elaboration fails on line 16 with “cannot infer universe u_1 of Option.map”. Reproduce with `_build/default/bin/main.exe native --oracle --no-axioms -I "$(lean --print-prefix)/lib/lean" "$(lean --print-prefix)/src/lean/Init/Data/Option/Function.lean"`. Investigate higher-order universe inference before testing simp at hab. Earlier items 2 and 3 remain open.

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
