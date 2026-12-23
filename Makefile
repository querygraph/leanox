SWITCH ?= 5.4.0+ox
DUNE = opam exec --switch=$(SWITCH) -- dune
JOBS ?= 8
MODULE ?= Init

.PHONY: build test oracle bench
build:
	$(DUNE) build --profile release

# The checker as `leanox` on the path, so `lake env leanox check MODULE` works.
PREFIX ?= $(HOME)/.local
.PHONY: install
install: build
	install -d $(PREFIX)/bin
	install -m 755 _build/default/bin/main.exe $(PREFIX)/bin/leanox

test:
	$(DUNE) runtest --profile release

oracle:
	LEANOX_DEMO=1 $(DUNE) build --profile release @oracle

CHECKED_RUNNER = tools/aot/checked/runner/aot_run.exe
.PHONY: ir-frontend
ir-frontend:
	LEANOX_AOT=1 $(DUNE) build --profile release -j $(JOBS) $(CHECKED_RUNNER)
	@set -eu; tmp=$$(mktemp _build/ir_frontend.XXXXXX); \
	trap 'rm -f "$$tmp"' EXIT; \
	cp -p _build/default/$(CHECKED_RUNNER) "$$tmp"; mv -f "$$tmp" _build/ir_frontend.exe

VERMOD ?= ../vermod
.PHONY: verified-modules verified-scheduler compare-vermod
verified-modules:
	python3 -B vermod/sync.py
	python3 -B -m unittest discover -s vermod
	LEANOX_DEMO=1 $(DUNE) build --profile release @test/verified-modules @examples/verified_access/runtest @examples/verified_access/oracle @examples/verified_scheduler/oracle
	python3 -B test/verified_report.py

compare-vermod: verified-modules
	python3 -B test/vermod_compare.py "$(VERMOD)"

verified-scheduler:
	LEANOX_DEMO=1 $(DUNE) exec --profile release examples/verified_scheduler/demo.exe

SLEAN ?= $(HOME)/src/lean/slean
GRUSZKA ?= $(HOME)/src/lean/gruszka
ROUNDS ?= 6
.PHONY: bench-references
bench-references:
	$(DUNE) build --profile release bin/main.exe
	python3 -B tools/bench_references.py "$(MODULE)" -j $(JOBS) --rounds $(ROUNDS) \
	  --slean "$(SLEAN)" --gruszka "$(GRUSZKA)" $(if $(SLEAN_TARGET),--slean-target "$(SLEAN_TARGET)") \
	  $(if $(filter 1,$(PACKED)),--packed) $(foreach d,$(OLEAN_PATH),--path "$(d)")

# Random declarations, stock Lean's verdict against LeanOx's.
CASES ?= 200
SEED ?= 1
.PHONY: kernel-fuzz
kernel-fuzz: build
	python3 -B tools/kernel_fuzz.py _build/default/bin/main.exe --slean "$(SLEAN)" \
	  --seed $(SEED) --cases $(CASES) $(FAMILY)

.PHONY: slean-kernel
slean-kernel:
	$(DUNE) build --profile release tools/ir_run.exe
	python3 -B test/slean_kernel.py _build/default/tools/ir_run.exe "$(SLEAN)"

STAGE1 ?= _build/bootstrap-lean
.PHONY: bootstrap-shell
bootstrap-shell:
	$(DUNE) build --profile release bin/main.exe tools/ir_run.exe tools/compare_modules.exe tools/check_headers.exe
	python3 -B test/bootstrap_shell.py "$(STAGE1)" $(JOBS)

WITH_LAKE = bootstrap-lake bootstrap-toolchain
WITH_LEAN = bootstrap-lean bootstrap-lean-stage2 $(WITH_LAKE)
WITH_META = bootstrap-meta $(WITH_LEAN)
WITH_ELAB = bootstrap-elab $(WITH_META)
WITH_ALL_TACTICS = bootstrap-all-tactics $(WITH_ELAB)
WITH_GRIND = bootstrap-grind $(WITH_ALL_TACTICS)
WITH_BVDECIDE = bootstrap-bvdecide $(WITH_GRIND)
WITH_TACTICS = bootstrap-tactics $(WITH_BVDECIDE)
WITH_DERIVING = bootstrap-deriving $(WITH_TACTICS)
WITH_DECLARATION = bootstrap-declaration $(WITH_DERIVING)
WITH_OMEGA = bootstrap-omega $(WITH_DECLARATION)
WITH_SIMP = bootstrap-simp $(WITH_OMEGA)
WITH_FRONTEND = bootstrap-frontend $(WITH_SIMP)
WITH_COMMAND = bootstrap-command $(WITH_FRONTEND)
WITH_PARSER = bootstrap-parser $(WITH_COMMAND)
WITH_LEAN_DATA = bootstrap-lean-data $(WITH_PARSER)
WITH_ENVIRONMENT = bootstrap-environment $(WITH_LEAN_DATA)
WITH_STD = bootstrap-std $(WITH_ENVIRONMENT)
WITH_STD_DATA = bootstrap-data $(WITH_STD)
BOOTSTRAPS = bootstrap-sets $(WITH_STD_DATA)
SOURCE_TESTS = std-collections std-lemmas std-sets $(BOOTSTRAPS)
.PHONY: $(SOURCE_TESTS)
SOURCE_ROOTS = $(SOURCE_BASE) Std.Data.HashSet$(SET_SUFFIX) Std.Data.TreeSet$(SET_SUFFIX) $(EXTRA_ROOTS)
std-collections: SET_SUFFIX = .Basic
std-collections: CLIENTS = StdSets
std-lemmas: SET_SUFFIX = .Lemmas
std-lemmas: CLIENTS = StdSetLemmas
std-collections std-lemmas std-sets: SOURCE_EXTERNAL = --installed Init
$(BOOTSTRAPS): SOURCE_BASE = Init
std-sets $(BOOTSTRAPS): CLIENTS = StdSetRoots
$(WITH_STD_DATA): EXTRA_ROOTS += Std.Data
$(WITH_STD_DATA): CLIENTS += StdData
$(WITH_STD): EXTRA_ROOTS += Std
$(WITH_STD): CLIENTS += Std
$(WITH_ENVIRONMENT): EXTRA_ROOTS += Lean.Data.Json Lean.Environment
$(WITH_ENVIRONMENT): CLIENTS += LeanEnvironment
$(WITH_LEAN_DATA): EXTRA_ROOTS += Lean.Data
$(WITH_LEAN_DATA): CLIENTS += LeanData
$(WITH_PARSER): EXTRA_ROOTS += Lean.Parser
$(WITH_PARSER): CLIENTS += LeanParser
$(WITH_COMMAND): EXTRA_ROOTS += Lean.Elab.Command
$(WITH_COMMAND): CLIENTS += LeanCommand
$(WITH_FRONTEND): EXTRA_ROOTS += Lean.Elab.Frontend
$(WITH_FRONTEND): CLIENTS += LeanFrontend
$(WITH_SIMP): EXTRA_ROOTS += Lean.Elab.BuiltinCommand Lean.Elab.Tactic.Simp
$(WITH_SIMP): CLIENTS += LeanSimp
$(WITH_OMEGA): EXTRA_ROOTS += Lean.Elab.Tactic.Omega
$(WITH_OMEGA): SOURCE_EXAMPLES += test/data/front/LeanOmega.lean
$(WITH_DECLARATION): EXTRA_ROOTS += Lean.Elab.Declaration
$(WITH_DECLARATION): SOURCE_EXAMPLES += test/data/front/LeanDeclaration.lean
$(WITH_DERIVING): EXTRA_ROOTS += Lean.Elab.Structure Lean.Elab.Deriving
$(WITH_DERIVING): SOURCE_EXAMPLES += test/data/front/LeanDeriving.lean
$(WITH_TACTICS): EXTRA_ROOTS += Lean.Elab.Parallel Lean.Elab.Tactic.Induction \
  Lean.Elab.Tactic.SimpArith Lean.Elab.Tactic.RCases Lean.Elab.Tactic.Ext \
  Lean.Elab.Tactic.Calc Lean.Elab.Tactic.Decide Lean.Elab.Tactic.Simpa
$(WITH_TACTICS): SOURCE_EXAMPLES += test/data/front/LeanTactics.lean
$(WITH_BVDECIDE): EXTRA_ROOTS += Lean.Elab.Tactic.BVDecide
$(WITH_BVDECIDE): SOURCE_EXAMPLES += test/data/front/Sat.lean
$(WITH_GRIND): EXTRA_ROOTS += Lean.Elab.Tactic.Grind
$(WITH_GRIND): SOURCE_EXAMPLES += test/data/front/LeanGrind.lean
$(WITH_ALL_TACTICS): EXTRA_ROOTS += Lean.Elab.Tactic
$(WITH_ALL_TACTICS): SOURCE_EXAMPLES += test/data/front/LeanAllTactics.lean
$(WITH_ELAB): EXTRA_ROOTS += Lean.Elab
$(WITH_ELAB): SOURCE_EXAMPLES += proofs/Scheduler.lean
$(WITH_META): EXTRA_ROOTS += Lean.Meta
$(WITH_META): SOURCE_EXAMPLES += test/data/front/LeanMeta.lean
bootstrap-lean-stage2: SOURCE_EXTERNAL = --compiler-stage "$(STAGE1)"
$(WITH_LEAN): EXTRA_ROOTS += Lean.Compiler Lean.Server Lean
$(WITH_LEAN): SOURCE_EXAMPLES += test/data/front/LeanRoot.lean
$(WITH_LAKE): EXTRA_ROOTS += Lake LakeMain
$(WITH_LAKE): CLIENTS += LakeProjects
bootstrap-toolchain: EXTRA_ROOTS += Lake.All LeanChecker LeanExport LeanIR Leanc
bootstrap-toolchain: CLIENTS += Toolchain
bootstrap-toolchain: SOURCE_EXTERNAL = --check-inventory
EXAMPLE_NAMES = $(basename $(notdir $(SOURCE_EXAMPLES)))
AOT ?= 0
SOURCE_RUNNER = $(if $(filter 1,$(AOT)),$(CHECKED_RUNNER),tools/ir_run.exe)
IR_LIB ?= $(shell lean --print-libdir)
.PHONY: ir-shell
ir-shell:
	LEANOX_AOT=$(AOT) $(DUNE) build --profile release $(sort tools/ir_run.exe $(SOURCE_RUNNER))
	mkdir -p _build/shell
	lib="$(abspath $(IR_LIB))"; cd tools && LEAN_PATH="$$lib" ../_build/default/$(SOURCE_RUNNER) \
	  -j $(JOBS) -I "$$lib" --fuel 4611686018427387903 \
	  --compile Run.lean ../_build/shell/Run.olean

MATHLIB ?= ../mathlib4
MATHLIB_ROOTS ?= Mathlib.Init
MATHLIB_OUT ?= _build/bootstrap-mathlib
MATHLIB_COMMAND = python3 -B test/mathlib.py "$(MATHLIB)" _build/default/$(SOURCE_RUNNER) \
  _build/default/tools/compare_modules.exe "$(MATHLIB_OUT)" --jobs $(JOBS) \
  $(if $(MATHLIB_PACKAGES),--packages "$(MATHLIB_PACKAGES)")

.PHONY: mathlib-headers bootstrap-mathlib source-runner
mathlib-headers:
	$(DUNE) build --profile release tools/check_headers.exe
	$(MATHLIB_COMMAND) --headers Mathlib

source-runner:
	LEANOX_AOT=$(AOT) $(DUNE) build --profile release bin/main.exe $(SOURCE_RUNNER) tools/compare_modules.exe tools/check_headers.exe

bootstrap-mathlib: source-runner
	$(MATHLIB_COMMAND) $(MATHLIB_ROOTS) --audit-partial _build/default/bin/main.exe \
	  $(if $(EXTEND),--extend "$(EXTEND)")
	$(call check-source-roots,$(MATHLIB_ROOTS),$(MATHLIB_OUT))

$(SOURCE_TESTS): source-runner
	python3 -B test/init_build.py _build/default/$(SOURCE_RUNNER) _build/$@ $(JOBS) \
	  $(SOURCE_ROOTS) $(SOURCE_EXTERNAL) --compare _build/default/tools/compare_modules.exe \
	  $(if $(EXTEND),--extend "$(EXTEND)") \
	  $(foreach c,$(CLIENTS) $(EXAMPLE_NAMES),--client test/data/front/$(c).use.lean) \
	  $(foreach source,$(SOURCE_EXAMPLES),--example $(source))
	$(call check-source-roots,$(SOURCE_ROOTS) $(EXAMPLE_NAMES),_build/$@)

define check-source-roots
for module in $(1); do \
	  path=$$(echo "$$module" | tr . /); \
	  LEANOX_CACHE=off _build/default/bin/main.exe check -j $(JOBS) -I "$(2)/ours" \
	    -I "$$(lean --print-libdir)" "$(2)/ours/$$path.olean" || exit 1; \
	done
endef

bench: build
	mkdir -p _build/bench
	"$$(lean --print-prefix)/bin/leanexport" $(MODULE) > _build/bench/$(MODULE).ndjson
	_build/default/bin/main.exe check -j 1 _build/bench/$(MODULE).ndjson
	_build/default/bin/main.exe check -j $(JOBS) _build/bench/$(MODULE).ndjson

ARENA ?= _ref/arena
.PHONY: arena
arena: build
	python3 tools/arena.py "$(ARENA)" _build/default/bin/main.exe

# The same suites through the flat store, the path .olean files take.
.PHONY: arena-store
arena-store: build
	LEANOX_STORE=1 python3 tools/arena.py "$(ARENA)" _build/default/bin/main.exe

.PHONY: bench-native
bench-native: build
	python3 tools/bench_native.py $(JOBS)

.PHONY: bench-compiled
bench-compiled: build
	python3 tools/bench_compiled.py $(JOBS)

.PHONY: bench-build
bench-build: build
	python3 -B tools/bench_build.py $(JOBS)

.PHONY: library-prelude
library-prelude: build
	sh tools/prelude.sh String.length String.append instAppendString List.mergeSort > _build/library.ndjson.tmp
	_build/default/bin/main.exe check -j $(JOBS) _build/library.ndjson.tmp
	mv _build/library.ndjson.tmp _build/library.ndjson

.PHONY: bench-modules
bench-modules: build
	python3 -B tools/bench_modules.py $(JOBS)

.PHONY: bench-incremental
bench-incremental: build
	python3 -B tools/bench_incremental.py $(JOBS)

.PHONY: compare-olean
compare-olean: build
	mkdir -p _build/bench
	"$$(lean --print-prefix)/bin/leanexport" $(MODULE) > _build/bench/$(MODULE).ndjson
	lean --run bridge/Binders.lean $(MODULE) > _build/bench/$(MODULE).binders
	_build/default/test/compare_olean.exe "$$(lean --print-prefix)/lib/lean/$(subst .,/,$(MODULE)).olean" _build/bench/$(MODULE).ndjson _build/bench/$(MODULE).binders

.PHONY: bench-olean
bench-olean: build
	python3 tools/bench_olean.py $(JOBS) $(MODULE)

.PHONY: compare-extensions mixed
compare-extensions: build
	mkdir -p _build/bench
	lean --run bridge/Extensions.lean $(MODULE) > _build/bench/$(MODULE).extensions
	_build/default/test/compare_extensions.exe "$$(lean --print-prefix)/lib/lean/$(subst .,/,$(MODULE)).olean" _build/bench/$(MODULE).extensions

mixed: build
	mkdir -p _build/mixed-lib
	lean -R examples/Mixed/Library -o _build/mixed-lib/Shapes.olean examples/Mixed/Library/Shapes.lean
	LEAN_PATH=_build/mixed-lib lean -R examples/Mixed/Library -o _build/mixed-lib/Alternate.olean examples/Mixed/Library/Alternate.lean
	_build/default/bin/main.exe compile --native --oracle -j $(JOBS) -I _build/mixed-lib -I "$$(lean --print-prefix)/lib/lean" -o _build/mixed-example examples/Mixed/App/Main.lean result
	_build/mixed-example 5

.PHONY: bench-mixed
bench-mixed: build
	python3 -B tools/bench_mixed.py $(JOBS)

.PHONY: bench-constructors
bench-constructors: build
	python3 -B tools/bench_constructors.py $(JOBS)

.PHONY: bench-writer
bench-writer: build
	python3 -B tools/bench_writer.py $(JOBS)

.PHONY: bench-lake-import
bench-lake-import:
	$(DUNE) build --profile release tools/ir_run.exe
	python3 -B tools/bench_import.py $(JOBS)

.PHONY: bench-ir
bench-ir: build
	python3 -B tools/bench_writer.py $(JOBS) --ir

.PHONY: bench-scheduler prove-scheduler
bench-scheduler: build
	_build/default/tools/bench_scheduler.exe $(JOBS)

prove-scheduler: build
	sh tools/scheduler.sh > _build/scheduler.ndjson.tmp
	mv _build/scheduler.ndjson.tmp _build/scheduler.ndjson
	_build/default/bin/main.exe native --oracle -j $(JOBS) --prelude _build/scheduler.ndjson proofs/Scheduler.lean

# Check each equation with Lean before replaying its declaration closure.
.PHONY: prove-list-lookup prove-function-square prove-ordering prove-finite prove-reductions
prove-reductions: prove-list-lookup prove-function-square prove-ordering prove-finite
prove-list-lookup: PROOF = ListLookup
prove-list-lookup: THEOREM = Leanox.lookup_prefix Leanox.update_prefix Leanox.last_digit
prove-function-square: PROOF = FunctionSquare
prove-function-square: THEOREM = Leanox.square_translation
prove-ordering: PROOF = Ordering
prove-ordering: THEOREM = Leanox.compare_nat Leanox.ordering_then Leanox.conditional
prove-finite: PROOF = FiniteDecision
prove-finite: THEOREM = Leanox.finite_decision Leanox.finite_equality Leanox.indexed_default Leanox.empty_domain Leanox.last_counterexample Leanox.nested_domain Leanox.wrapped_decision
prove-list-lookup prove-function-square prove-ordering prove-finite: build
	mkdir -p _build/$@
	lean -o _build/$@/$(PROOF).olean proofs/$(PROOF).lean
	LEAN_PATH=_build/$@ "$$(lean --print-prefix)/bin/leanexport" $(PROOF) -- $(THEOREM) > _build/$@/proof.ndjson
	_build/default/bin/main.exe check -j $(JOBS) _build/$@/proof.ndjson

# New proof files default to the axiom-free prelude. Keep all special
# environments explicit and run the standard kernel on every result.
SPECIAL_PROOFS = ArrayChunks FiniteDecision FunctionSquare Interpolation Kernel ListLookup Loops Ordering Scheduler
CORE_PROOFS = $(filter-out $(addprefix proofs/,$(addsuffix .lean,$(SPECIAL_PROOFS))),$(wildcard proofs/*.lean))
.PHONY: native-proofs native-core-proofs native-loop-proof native-interpolation-proof
native-proofs: native-core-proofs native-reductions prove-kernel prove-scheduler prove-arrays native-loop-proof native-interpolation-proof

native-core-proofs: build
	@set -e; for file in $(CORE_PROOFS); do \
	  echo "Checking $$file"; \
	  _build/default/bin/main.exe native --oracle --no-axioms -j $(JOBS) "$$file"; \
	done

native-loop-proof: build
	sh tools/loops.sh List.forIn_cons > _build/native-loop.ndjson
	_build/default/bin/main.exe native --oracle -j $(JOBS) --prelude _build/native-loop.ndjson proofs/Loops.lean

native-interpolation-proof: build
	sh tools/prelude.sh instAppendString instToStringString instToStringBool Std.ToFormat.format \
	  Std.instToFormatString instToFormatOfToString String.append_assoc > _build/native-interpolation.ndjson
	_build/default/bin/main.exe native --oracle -j $(JOBS) --prelude _build/native-interpolation.ndjson proofs/Interpolation.lean

LIST_LOOKUP_ROOTS = 'List.get!Internal' 'List.get?Internal' List.get List.getD List.concat \
  List.length List.set List.instAppend HAppend.hAppend instHAppendOfAppend \
  Nat.le_of_succ_le_succ congrArg And.left And.right List.filterMap String.toList \
  Char.isDigit Char.toNat Nat.sub instSubNat instDecidableEqNat of_decide_eq_true

.PHONY: native-list-lookup native-reductions
native-reductions: native-list-lookup native-function-square native-finite native-ordering
native-list-lookup: build
	_build/default/bin/main.exe native --oracle -j $(JOBS) --prelude "$$(lean --print-prefix)/lib/lean/Init.olean" \
	  $(foreach decl,$(LIST_LOOKUP_ROOTS),--prelude-root $(decl)) proofs/ListLookup.lean

FINITE_ROOTS = Nat.decidableForallFin instDecidableEqFin List.all_eq_true List.getD \
  List.instAppend Bool.eq_iff_iff Iff.mpr instDecidableNot Fin.instOfNat Nat.instNeZeroSucc \
  inferInstance of_decide_eq_true List.mem_finRange HAppend.hAppend instHAppendOfAppend \
  eq_true true_implies forall_congr propext

.PHONY: native-finite
native-finite: build
	_build/default/bin/main.exe native --oracle -j $(JOBS) --prelude "$$(lean --print-prefix)/lib/lean/Init.olean" \
	  $(foreach decl,$(FINITE_ROOTS),--prelude-root $(decl)) proofs/FiniteDecision.lean

.PHONY: native-function-square
native-function-square: build
	_build/default/bin/main.exe native --oracle -j $(JOBS) --prelude "$$(lean --print-prefix)/lib/lean/Init.olean" \
	  --prelude-root Nat.pow_zero --prelude-root Nat.mul_one --prelude-root Nat.pow_succ \
	  --prelude-root Nat.mul_assoc --prelude-root Nat.mul_two --prelude-root Nat.add_assoc proofs/FunctionSquare.lean

.PHONY: native-ordering
native-ordering: build
	sh tools/prelude.sh Ord.compare instOrdNat Ordering.then > _build/ordering-prelude.ndjson
	_build/default/bin/main.exe native --oracle -j $(JOBS) --prelude _build/ordering-prelude.ndjson proofs/Ordering.lean

.PHONY: prove-kernel
prove-kernel: build
	sh tools/kernel.sh > _build/kernel.ndjson.tmp
	mv _build/kernel.ndjson.tmp _build/kernel.ndjson
	_build/default/bin/main.exe native --oracle -j $(JOBS) --prelude _build/kernel.ndjson proofs/Kernel.lean

.PHONY: bench-derive
bench-derive: build
	python3 -B tools/bench_derive.py $(JOBS)

.PHONY: check-stock check-facades
STOCK_WORKERS ?= 1
STOCK_BATCH ?= 1
STOCK_SHARD ?= 1/1
check-stock: STOCK_SUITE = --full
check-facades: STOCK_SUITE = --facades
check-stock check-facades: build
	python3 -B test/stock.py _build/default/bin/main.exe $(STOCK_SUITE) --jobs $(JOBS) --workers $(STOCK_WORKERS) --batch-size $(STOCK_BATCH) --shard $(STOCK_SHARD)

.PHONY: check-headers
check-headers: build
	_build/default/tools/check_headers.exe $(JOBS) "$$(lean --print-prefix)"

.PHONY: source-coverage
source-coverage: build
	_build/default/tools/check_headers.exe $(JOBS) "$$(lean --print-prefix)" --coverage > _build/source-coverage.tsv
	python3 -B test/stock.py _build/default/bin/main.exe --coverage _build/source-coverage.tsv > _build/source-coverage.md
	cat _build/source-coverage.md

.PHONY: bench-defaults
bench-defaults: build
	python3 -B tools/bench_defaults.py $(JOBS)

.PHONY: bench-inline
bench-inline: build
	python3 -B tools/bench_inline.py $(JOBS)

.PHONY: bench-arguments
bench-arguments: build
	python3 -B tools/bench_arguments.py $(JOBS)

.PHONY: bench-instances
bench-instances: build
	python3 -B tools/bench_instances.py $(JOBS)

.PHONY: bench-actions
bench-actions: build
	python3 -B tools/bench_actions.py $(JOBS)

.PHONY: bench-beq
bench-beq: build
	python3 -B tools/bench_beq.py $(JOBS)

.PHONY: bench-simp
bench-simp: build
	python3 -B tools/bench_simp.py $(JOBS)

.PHONY: bench-display
bench-display: build
	python3 -B tools/bench_display.py $(JOBS)

.PHONY: array-prelude prove-arrays bench-arrays
array-prelude: build
	sh tools/arrays.sh > _build/arrays.ndjson.tmp
	_build/default/bin/main.exe check -j $(JOBS) _build/arrays.ndjson.tmp
	mv _build/arrays.ndjson.tmp _build/arrays.ndjson

prove-arrays: build
	sh tools/arrays.sh --proof > _build/array-proofs.ndjson.tmp
	mv _build/array-proofs.ndjson.tmp _build/array-proofs.ndjson
	_build/default/bin/main.exe native --oracle -j $(JOBS) --prelude _build/array-proofs.ndjson proofs/ArrayChunks.lean

bench-arrays: array-prelude
	python3 -B tools/bench_arrays.py $(JOBS)

.PHONY: bench-waves
bench-waves: build
	python3 -B tools/bench_waves.py $(JOBS)

.PHONY: bench-names
bench-names: build
	python3 -B tools/bench_names.py $(JOBS)

.PHONY: bench-helpers
bench-helpers: build
	python3 -B tools/bench_helpers.py $(JOBS)

.PHONY: bench-interpolate
bench-interpolate: build
	python3 -B tools/bench_interpolate.py $(JOBS)

.PHONY: bench-loops
bench-loops: build
	python3 -B tools/bench_loops.py $(JOBS) $(BASELINE)

.PHONY: preview
preview:
	opam exec --switch=$(SWITCH) -- python3 -B tools/preview.py $(JOBS)
